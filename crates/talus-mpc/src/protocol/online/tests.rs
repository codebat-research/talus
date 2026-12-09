//! The entry and the online rounds between parties: honest committees reconstruct the shared
//! `w1`; a changed request, reveal or row ends round 1 with the expected outcome; round 2
//! signs, the signature verifies from its FIPS 204 encoding, a missing or wrong response gives
//! no valid signature; the repeat request is refused by the ledger.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use super::*;
use crate::boolean::{bshare, gf_inv, gf_mul};
use crate::keygen::{dealer_free_keygen, MpcSignerState};
use crate::nonce_ledger::{ConsumedLedger, Sid};
use crate::protocol::entry::{commit_entry, EntryInput, EntryRounds};
use crate::protocol::masked_opening::commitment_lanes;
use crate::protocol::test_support::{run_committee_with_timeout, shamir};
use crate::protocol::{Ctx, ProtocolError};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use crate::w1_row_decode::w1_value_bits;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::high_bits;
use talus_core::params::N;
use talus_core::sharing::PartyId;
use talus_core::types::{ThresholdPublicKey, ThresholdSignature};

/// Round timeout of the test committees.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);
/// The message every member signs.
const MESSAGE: &[u8] = b"round 1 test message";

/// The in-memory one-use ledger; with `refuse` set it refuses every entry, as a durable ledger
/// does whose record could not be made durable.
struct Ledger {
    memory: ConsumedLedger,
    refuse: bool,
}

/// The refusal text of a [`Ledger`] with `refuse` set.
const LEDGER_REFUSAL: &str = "test ledger: the record is not durable";

impl EntryLedger for Ledger {
    fn consume(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        quorum: &[PartyId],
        _mu: &[u8; MU_BYTES],
    ) -> Result<(), String> {
        if self.refuse {
            return Err(LEDGER_REFUSAL.to_string());
        }
        self.memory
            .try_consume(sid, bound, quorum)
            .map_err(|e| format!("{e:?}"))
    }
}

type W1 = <MlDsa65 as MlDsaLevel>::S2Vec;

/// A random `w1` (coefficients in `0..W1_MAX`) and every party's GF(2^8) shares of its bits,
/// lane by lane (`[party][lane][bit]`).
fn shared_w1(n: usize, t: usize, lanes: &[usize]) -> (W1, Vec<Vec<Vec<u8>>>) {
    let mut rng = ChaCha20Rng::seed_from_u64(0x1e57);
    let mut w1 = MlDsa65::s2_zero();
    for c in 0..MlDsa65::K * N {
        w1.poly_mut(c / N).coeffs[c % N] = rng.gen_range(0..MlDsa65::W1_MAX as u32);
    }
    let width = w1_value_bits::<MlDsa65>();
    let mut shares = vec![vec![Vec::with_capacity(width); lanes.len()]; n];
    for (j, &c) in lanes.iter().enumerate() {
        let value = w1.poly(c / N).coeffs[c % N];
        for i in 0..width {
            let bit = ((value >> i) & 1) as u8;
            let s = bshare(bit, t, n, &mut rng).expect("sharing");
            for p in 0..n {
                shares[p][j].push(s[p].value);
            }
        }
    }
    (w1, shares)
}

/// The coefficients of `w`, in order.
fn flat(w: &W1) -> Vec<u32> {
    (0..MlDsa65::K)
        .flat_map(|i| w.poly(i).coeffs.to_vec())
        .collect()
}

type PartyResult = Result<Round1Result<W1>, ProtocolError>;

/// Commits the entry and runs round 1 at every party of an (n, t) committee.
fn run(
    n: usize,
    t: usize,
    signing_set: &[PartyId],
    faults: &(dyn FaultInjector + Sync),
) -> (W1, Vec<PartyResult>) {
    run_with_ledgers(n, t, signing_set, faults, None)
}

/// [`run`], with the ledger of party `refusing` (if any) refusing every entry.
fn run_with_ledgers(
    n: usize,
    t: usize,
    signing_set: &[PartyId],
    faults: &(dyn FaultInjector + Sync),
    refusing: Option<PartyId>,
) -> (W1, Vec<PartyResult>) {
    let lanes = commitment_lanes::<MlDsa65>(MlDsa65::K * N).expect("lanes");
    let (w1, shares) = shared_w1(n, t, &lanes);
    let results = run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let (lanes, shares) = (&lanes, &shares);
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let input = EntryInput {
                public_key: b"test public key",
                level_name: "ML-DSA-65",
                entry_index: 2,
                signing_set,
                w1_bits: &shares[(id - 1) as usize],
                lanes,
                salt: [id as u8; 32],
                rounds: EntryRounds::NETWORKED_RUN,
            };
            let entry = commit_entry::<MlDsa65, _>(ctx, &input).await?;
            let round1_input = Round1Input {
                entry: &entry,
                signing_set,
                coordinator: signing_set[0],
                message: MESSAGE,
                public_key: b"test public key",
                rounds: Round1Rounds::NETWORKED_RUN,
            };
            let mut ledger = Ledger {
                memory: ConsumedLedger::new(16),
                refuse: refusing == Some(id),
            };
            round1::run::<MlDsa65, _, _>(ctx, &round1_input, &mut ledger).await
        }
    });
    (w1, results)
}

/// Records which parties offered a Round-1 reveal to the injector, i.e. started to send one.
#[derive(Default)]
struct RevealWatch {
    offered: std::sync::Mutex<Vec<PartyId>>,
}

impl FaultInjector for RevealWatch {
    fn tamper(&self, point: FaultPoint, party: PartyId, _target: FaultTarget<'_>) {
        if point == FaultPoint::Round1Reveal {
            self.offered.lock().expect("reveal watch").push(party);
        }
    }
}

#[test]
fn a_member_whose_ledger_refuses_reveals_nothing() {
    let s = [1, 2, 3];
    let refusing: PartyId = 2;
    let watch = RevealWatch::default();
    let (_, results) = run_with_ledgers(5, 3, &s, &watch, Some(refusing));
    let offered = watch.offered.lock().expect("reveal watch").clone();
    assert!(
        !offered.contains(&refusing),
        "party {refusing} built a reveal after its ledger refused: {offered:?}"
    );
    assert!(
        offered.contains(&1) && offered.contains(&3),
        "the other members reveal: {offered:?}"
    );
    match &results[(refusing - 1) as usize] {
        Err(ProtocolError::CheckFailed(why)) => assert_eq!(why, LEDGER_REFUSAL),
        other => panic!(
            "party {refusing}: {:?}",
            other.as_ref().map(|r| r.outcome.to_string())
        ),
    }
    for id in [1, 3] {
        let decoded = matches!(
            &results[(id - 1) as usize],
            Ok(Round1Result {
                outcome: Round1Outcome::Accepted(_),
                ..
            })
        );
        assert!(
            !decoded,
            "party {id} decoded w1 without party {refusing}'s reveal"
        );
    }
}

#[test]
fn honest_committees_reconstruct_w1() {
    for (n, t, s) in [(5, 3, vec![1, 2, 3]), (7, 4, vec![2, 3, 5, 7])] {
        let (w1, results) = run(n, t, &s, &NoFaults);
        for (p, r) in results.into_iter().enumerate() {
            let r = r.expect("honest");
            let id = p as PartyId + 1;
            if s.contains(&id) {
                assert_eq!(r.rows_sent, s.len() as u64 - 1);
                match r.outcome {
                    Round1Outcome::Accepted(got) => {
                        assert_eq!(flat(&got), flat(&w1), "({n},{t}) party {id}")
                    }
                    other => panic!("({n},{t}) party {id}: {other}"),
                }
            } else {
                assert!(matches!(r.outcome, Round1Outcome::NotInSigningSet));
                assert_eq!(r.rows_sent, 0);
            }
        }
    }
}

/// The networked run's entry, request and Round-1 faults.
enum Fault {
    /// The coordinator's request names another message.
    RequestMessage,
    /// Party 2's reveal carries a wrong `mu`.
    RevealTag,
    /// Party 2's reveal has one row byte changed.
    RevealRow,
    /// Party 3 commits to a row whose reconstruction at position 0 is a non-bit.
    RowNonBit,
}

impl FaultInjector for Fault {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let FaultTarget::Bytes(bytes) = target else {
            return;
        };
        match (self, point, party) {
            (Fault::RequestMessage, FaultPoint::SigningRequest, 1) => {
                *bytes.last_mut().expect("message") ^= 1
            }
            (Fault::RevealTag, FaultPoint::Round1Reveal, 2) => bytes[32] ^= 1,
            (Fault::RevealRow, FaultPoint::Round1Reveal, 2) => bytes[32 + 64 + 8 + 40] ^= 1,
            (Fault::RowNonBit, FaultPoint::Round1Row, 3) => {
                // lambda_3 = (1 * 2) / ((1 + 3) (2 + 3)), party 3's Lagrange coefficient over
                // {1, 2, 3} at 0; adding 2 / lambda_3 turns the reconstruction x into x + 2.
                let lambda = gf_mul(gf_mul(1, 2), gf_inv(gf_mul(1 ^ 3, 2 ^ 3)));
                bytes[0] ^= gf_mul(2, gf_inv(lambda));
            }
            _ => {}
        }
    }
}

fn outcomes(results: Vec<PartyResult>) -> Vec<String> {
    results
        .into_iter()
        .map(|r| r.expect("no run failure").outcome.to_string())
        .collect()
}

#[test]
fn faults_end_round_1_as_in_the_networked_run() {
    let s = [1, 2, 3];
    let request = outcomes(run(5, 3, &s, &Fault::RequestMessage).1);
    assert!(
        request[..3]
            .iter()
            .all(|o| o == "PREFLIGHT-REJECT reason=message"),
        "{request:?}"
    );
    let tag = outcomes(run(5, 3, &s, &Fault::RevealTag).1);
    for o in [&tag[0], &tag[2]] {
        assert_eq!(o, "ROUND1-MISSING-REVEAL missing=[2] rejected=[(2, BadMu)] challenge_computed=false z_sent=false");
    }
    let leaf = outcomes(run(5, 3, &s, &Fault::RevealRow).1);
    for o in [&leaf[0], &leaf[2]] {
        assert!(
            o.starts_with("ROUND1-LEAF-ABORT sender=2 reason=LeafMismatch(2)"),
            "{o}"
        );
    }
    let row = outcomes(run(5, 3, &s, &Fault::RowNonBit).1);
    for o in &row[..3] {
        assert!(
            o.starts_with("ROUND1-REJECT decoder=NonBit { index: 0"),
            "{o}"
        );
    }
    assert!(row[3..].iter().all(|o| o == "not-in-S"));
}

// ---- round 2, aggregation, repeat request ----

/// A signing key of the (n, t) committee, every party's share of a nonce `y` (uniform in
/// `[-(gamma1 - 1), gamma1]`, as in FIPS 204) and `w1 = HighBits(A y)`.
struct Signing {
    public_key: ThresholdPublicKey<MlDsa65>,
    key_shares: Vec<MpcSignerState<MlDsa65>>,
    nonce_shares: Vec<S1>,
    w1: W1,
}

type S1 = <MlDsa65 as MlDsaLevel>::S1Vec;

fn signing(n: usize, t: usize, seed: u64) -> Signing {
    let (coordinator, key_shares) =
        dealer_free_keygen::<MlDsa65>(t, n, &mut ChaCha20Rng::seed_from_u64(0x4b45));
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let gamma1 = i64::from(MlDsa65::GAMMA1);
    let q = i64::from(talus_core::params::Q);
    let mut y = MlDsa65::s1_zero();
    let mut nonce_shares = vec![MlDsa65::s1_zero(); n];
    for c in 0..MlDsa65::L * N {
        let value = (rng.gen_range(-(gamma1 - 1)..=gamma1) + q) % q;
        y.poly_mut(c / N).coeffs[c % N] = value as u32;
        let shares = shamir(value as u64, t, n, &mut rng);
        for p in 0..n {
            nonce_shares[p].poly_mut(c / N).coeffs[c % N] = shares[p] as u32;
        }
    }
    let public_key = coordinator.pk;
    let a = MlDsa65::expand_a(&public_key.rho);
    let w = MlDsa65::mat_vec_mul(&a, &y);
    let mut w1 = MlDsa65::s2_zero();
    for c in 0..MlDsa65::K * N {
        w1.poly_mut(c / N).coeffs[c % N] = high_bits(w.poly(c / N).coeffs[c % N], MlDsa65::GAMMA2);
    }
    Signing {
        public_key,
        key_shares,
        nonce_shares,
        w1,
    }
}

const ROUND2_MESSAGE: &[u8] = b"round 2 test message";

/// Runs round 2 at every party; `round1(id)` is party `id`'s round-1 outcome.
fn run_round2(
    n: usize,
    t: usize,
    s: &[PartyId],
    signing: &Signing,
    round1: impl Fn(PartyId) -> Round1Outcome<W1> + Sync,
    faults: &(dyn FaultInjector + Sync),
) -> Vec<Result<Round2Result<MlDsa65>, ProtocolError>> {
    run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let p = (id - 1) as usize;
        let round1 = round1(id);
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let input = Round2Input {
                signing_set: s,
                coordinator: s[0],
                message: ROUND2_MESSAGE,
                public_key: &signing.public_key,
                key_share: &signing.key_shares[p],
                nonce_share: &signing.nonce_shares[p],
                rounds: Round2Rounds::NETWORKED_RUN,
            };
            round2::run::<MlDsa65, _>(ctx, &input, &round1).await
        }
    })
}

/// Round 1 accepted `w1` at every member of `s`.
fn accepted(s: &[PartyId], w1: &W1) -> impl Fn(PartyId) -> Round1Outcome<W1> + Sync {
    let (s, w1) = (s.to_vec(), w1.clone());
    move |id| {
        if s.contains(&id) {
            Round1Outcome::Accepted(w1.clone())
        } else {
            Round1Outcome::NotInSigningSet
        }
    }
}

/// The first nonce seed from `0` on for which the honest committee signs.
fn signing_seed(n: usize, t: usize, s: &[PartyId]) -> (u64, Signing) {
    for seed in 0..40 {
        let signing = signing(n, t, seed);
        let results = run_round2(n, t, s, &signing, accepted(s, &signing.w1), &NoFaults);
        let coordinator = results
            .into_iter()
            .nth((s[0] - 1) as usize)
            .expect("coordinator");
        if let Round2Outcome::Aggregated(AggregateOutcome::Signed { .. }) =
            coordinator.expect("honest").outcome
        {
            return (seed, signing);
        }
    }
    panic!("no signing nonce among 40 seeds");
}

#[test]
fn honest_committees_sign_and_the_signature_verifies_from_its_encoding() {
    for (n, t, s) in [(5, 3, vec![1, 2, 3]), (7, 4, vec![2, 3, 5, 7])] {
        let (_, signing) = signing_seed(n, t, &s);
        let results = run_round2(n, t, &s, &signing, accepted(&s, &signing.w1), &NoFaults);
        for (p, r) in results.into_iter().enumerate() {
            let id = p as PartyId + 1;
            let r = r.expect("honest");
            match (s.contains(&id), id == s[0], r.outcome) {
                (
                    true,
                    true,
                    Round2Outcome::Aggregated(AggregateOutcome::Signed {
                        signature,
                        verified,
                    }),
                ) => {
                    assert!(verified, "({n},{t})");
                    let pk = ThresholdPublicKey::<MlDsa65>::from_pk_bytes(
                        &signing.public_key.to_bytes(),
                    )
                    .expect("pk");
                    let decoded =
                        ThresholdSignature::<MlDsa65>::from_sig_bytes(&signature.to_bytes())
                            .expect("sig");
                    assert!(
                        decoded.verify(&pk, ROUND2_MESSAGE),
                        "({n},{t}) encoded signature"
                    );
                    assert!(!decoded.verify(&pk, b"another message"));
                }
                (true, false, Round2Outcome::ResponseSent) => assert!(r.challenge.is_some()),
                (false, _, Round2Outcome::NotRun) => assert!(r.challenge.is_none()),
                (_, _, other) => panic!("({n},{t}) party {id}: {:?}", other.report()),
            }
        }
    }
}

#[test]
fn a_member_without_w1_leaves_the_coordinator_without_a_signature() {
    let s = [1, 2, 3];
    let (_, signing) = signing_seed(5, 3, &s);
    let w1 = signing.w1.clone();
    let round1 = move |id: PartyId| match id {
        2 => Round1Outcome::MissingReveal {
            missing: vec![3],
            rejected: vec![],
        },
        1 | 3 => Round1Outcome::Accepted(w1.clone()),
        _ => Round1Outcome::NotInSigningSet,
    };
    let results = run_round2(5, 3, &s, &signing, round1, &NoFaults);
    let reports: Vec<Option<String>> = results
        .into_iter()
        .map(|r| r.expect("no failure").outcome.report())
        .collect();
    assert_eq!(reports[0].as_deref(), Some("ROUND2-MISSING-RESPONSES"));
    assert_eq!(
        reports[1], None,
        "a member without w1 sends None and keeps its round-1 text"
    );
    assert_eq!(reports[2].as_deref(), Some("ROUND2-SENT"));
}

/// Party 2 flips one bit of a coefficient of its response.
struct WrongResponse;

impl FaultInjector for WrongResponse {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        if let (FaultPoint::Round2Response, 2, FaultTarget::Bytes(bytes)) = (point, party, target) {
            // tag byte, length prefix, then the first coefficient
            bytes[1 + 8] ^= 1;
        }
    }
}

#[test]
fn a_wrong_response_gives_no_valid_signature() {
    let s = [1, 2, 3];
    let (_, signing) = signing_seed(5, 3, &s);
    let results = run_round2(
        5,
        3,
        &s,
        &signing,
        accepted(&s, &signing.w1),
        &WrongResponse,
    );
    let coordinator = results
        .into_iter()
        .next()
        .expect("party 1")
        .expect("no failure");
    let report = coordinator.outcome.report().expect("aggregated");
    assert_ne!(report, "SIGNED fips_verify=true");
}

/// The in-memory ledger, already holding `consumed`.
struct RepeatLedgerOf(ConsumedLedger);

impl RepeatLedger for RepeatLedgerOf {
    fn consume_again(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        quorum: &[PartyId],
    ) -> Result<(), crate::nonce_ledger::LedgerReject> {
        self.0.try_consume(sid, bound, quorum)
    }
}

fn run_repeat(consumed: bool) -> Vec<String> {
    let s = [1, 2, 3];
    let sid: Sid = [9; 32];
    let results = run_committee_with_timeout(5, ROUND_TIMEOUT, |_, end| async move {
        let ctx = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65)?;
        let mut ledger = RepeatLedgerOf(ConsumedLedger::new(16));
        if consumed {
            ledger.0.try_consume(&sid, &s, &s).expect("first use");
        }
        let input = RepeatInput {
            sid,
            signing_set: &s,
            coordinator: 1,
            message: b"a second message",
            rounds: RepeatRounds::NETWORKED_RUN,
        };
        repeat::run(ctx, &input, &mut ledger).await
    });
    results
        .into_iter()
        .map(|r: Result<RepeatOutcome, ProtocolError>| r.expect("no failure").to_string())
        .collect()
}

#[test]
fn the_repeat_request_is_refused_as_a_replay() {
    assert_eq!(
        run_repeat(true),
        [
            "REFUSED-REPLAY",
            "REFUSED-REPLAY",
            "REFUSED-REPLAY",
            "n/a",
            "n/a"
        ]
    );
    assert_eq!(
        run_repeat(false)[..3],
        [
            "UNEXPECTED-Ok(())",
            "UNEXPECTED-Ok(())",
            "UNEXPECTED-Ok(())"
        ]
    );
}

#[test]
fn a_signing_set_without_the_coordinator_or_of_another_size_than_the_threshold_is_refused() {
    for s in [vec![1, 2], vec![2, 1, 3], vec![1, 2, 3, 4]] {
        let (_, results) = run(5, 3, &s, &NoFaults);
        assert!(
            results
                .iter()
                .all(|r| matches!(r, Err(ProtocolError::Unsupported(_)))),
            "{s:?}"
        );
    }
}

// ---- the signing set in round 2, aggregation and the repeat request ----

/// Signing sets that every online step refuses in a (5, 3) committee: a zero id, a repeated id,
/// ids out of order, fewer than T members, more than T members, a member outside the committee.
const BAD_SIGNING_SETS: [&[PartyId]; 6] = [
    &[0, 1, 2],
    &[1, 1, 2],
    &[2, 1, 3],
    &[1, 2],
    &[1, 2, 3, 4],
    &[1, 2, 6],
];

fn all_unsupported<R>(results: &[Result<R, ProtocolError>]) -> bool {
    results
        .iter()
        .all(|r| matches!(r, Err(ProtocolError::Unsupported(_))))
}

#[test]
fn round2_refuses_a_bad_signing_set_at_every_party() {
    let signing = signing(5, 3, 0);
    for s in BAD_SIGNING_SETS {
        let results = run_round2(5, 3, s, &signing, accepted(s, &signing.w1), &NoFaults);
        assert!(all_unsupported(&results), "{s:?}");
    }
    let without_coordinator = run_committee_with_timeout(5, ROUND_TIMEOUT, |id, end| {
        let signing = &signing;
        async move {
            let ctx = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65)?;
            let p = (id - 1) as usize;
            let input = Round2Input {
                signing_set: &[1, 2, 3],
                coordinator: 4,
                message: ROUND2_MESSAGE,
                public_key: &signing.public_key,
                key_share: &signing.key_shares[p],
                nonce_share: &signing.nonce_shares[p],
                rounds: Round2Rounds::NETWORKED_RUN,
            };
            round2::run::<MlDsa65, _>(ctx, &input, &Round1Outcome::NotInSigningSet).await
        }
    });
    assert!(
        all_unsupported(&without_coordinator),
        "coordinator outside S"
    );
}

fn run_repeat_with(
    s: &'static [PartyId],
    coordinator: PartyId,
) -> Vec<Result<RepeatOutcome, ProtocolError>> {
    run_committee_with_timeout(5, ROUND_TIMEOUT, |_, end| async move {
        let ctx = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65)?;
        let mut ledger = RepeatLedgerOf(ConsumedLedger::new(16));
        let input = RepeatInput {
            sid: [9; 32],
            signing_set: s,
            coordinator,
            message: b"a second message",
            rounds: RepeatRounds::NETWORKED_RUN,
        };
        repeat::run(ctx, &input, &mut ledger).await
    })
}

#[test]
fn the_repeat_request_refuses_a_bad_signing_set_at_every_party() {
    for s in BAD_SIGNING_SETS {
        let coordinator = s[0];
        assert!(all_unsupported(&run_repeat_with(s, coordinator)), "{s:?}");
    }
    assert!(
        all_unsupported(&run_repeat_with(&[1, 2, 3], 4)),
        "coordinator outside S"
    );
}

/// Every member's response `z_i` for an accepted `w1` over the signing set `s`.
fn responses(
    signing: &Signing,
    s: &[PartyId],
) -> (<MlDsa65 as MlDsaLevel>::CTilde, Vec<(PartyId, Vec<u32>)>) {
    let challenge = round2::challenge::<MlDsa65>(&signing.w1, ROUND2_MESSAGE, &signing.public_key);
    let responses = s
        .iter()
        .map(|&j| {
            let p = (j - 1) as usize;
            (
                j,
                round2::partial_response::<MlDsa65>(
                    &signing.key_shares[p],
                    &signing.nonce_shares[p],
                    &challenge,
                ),
            )
        })
        .collect();
    (challenge, responses)
}

#[test]
fn aggregate_checks_the_signing_set_and_the_responders() {
    let s: &[PartyId] = &[1, 2, 3];
    let committee: Vec<PartyId> = (1..=5).collect();
    let (_, signing) = signing_seed(5, 3, s);
    let (challenge, all) = responses(&signing, s);
    let input = |signing_set: &'static [PartyId]| AggregateInput {
        signing_set,
        committee: &committee,
        threshold: 3,
        public_key: &signing.public_key,
        message: ROUND2_MESSAGE,
        w1: &signing.w1,
        challenge: &challenge,
    };
    let signed = aggregate::aggregate::<MlDsa65>(&input(&[1, 2, 3]), &all).expect("valid set");
    assert!(matches!(
        signed,
        AggregateOutcome::Signed { verified: true, .. }
    ));
    for bad in BAD_SIGNING_SETS {
        let result = aggregate::aggregate::<MlDsa65>(&input(bad), &all);
        assert!(
            matches!(result, Err(ProtocolError::Unsupported(_))),
            "{bad:?}"
        );
    }
    let missing = &all[..2];
    let repeated = [all[0].clone(), all[0].clone(), all[1].clone()];
    let outsider = [all[0].clone(), all[1].clone(), (4, all[2].1.clone())];
    for responders in [missing, &repeated[..], &outsider[..]] {
        let result = aggregate::aggregate::<MlDsa65>(&input(&[1, 2, 3]), responders);
        assert!(
            matches!(result, Err(ProtocolError::Shape(_))),
            "{:?}",
            responders.iter().map(|r| r.0).collect::<Vec<_>>()
        );
    }
}

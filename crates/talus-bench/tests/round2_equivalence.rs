//! Equivalence of `talus_mpc::protocol::{bridge, online::{round2, aggregate, repeat}}` with the
//! frozen harness's GF(2^8) bridge of `w1`, online round 2 with aggregation, and the repeat
//! request.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_round2/mod.rs`, seven
//!   blocks) occurs verbatim in `src/bin/e2e_v651_tags.rs`.
//! * `the_drift_check_catches_a_mutation`: the check above fails when one character of the
//!   frozen source or of the copy is changed in memory (so a drifted copy cannot pass).
//! * `library_reproduces_the_frozen_bridge`: at (n, T) = (5, 3) and the measured 1536
//!   coordinates, the frozen bridge (`main` step 6 after the accept bit) and the library's
//!   `bridge::to_binary`, run between five in-process parties with the same F_q bit shares, the
//!   same trusted-dealer daBits and triples: per party every payload (round, recipient, bytes),
//!   the GF(2^8) shares and the stage byte count; the shares open to the shared bits.
//! * `library_reproduces_the_frozen_round2_and_repeat`: at (5, 3) with the signing set
//!   {1, 2, 3} and the binary's test key, the frozen steps 9 and 10 and the library's
//!   `round2::run` and `repeat::run` (with the binary's check between them), after a round 1
//!   that accepted `w1 = HighBits(A y)` at every member, for twelve nonces `y` (signed attempts
//!   and attempts rejected by the bound on `z`); after a round 1 that did not accept at one
//!   member; and after a preflight rejection. Per party: every payload, the outcome text, the
//!   challenge prefix, the entry check, the repeat text and the stage byte counts. Every
//!   signature of the library verifies from its FIPS 204 encoding.
//! * `a_changed_round_layout_is_caught`: the round-2 comparison fails when the library sends
//!   the responses one round later (the comparison is sensitive to the library side too).
//! * `another_committee_is_valid`: at (7, 4) with the signing set {1, 2, 3, 4}, where the frozen
//!   code was never run (validity only): the bridge's shares open to the shared bits, round 2
//!   signs for some nonce and the signature, decoded from its FIPS 204 encoding, verifies under
//!   the `talus-core` FIPS 204 verifier (the one checked against the NIST ACVP sigVer vectors),
//!   and the repeat request is refused at every member of the signing set.
//! * With the `fault-injection` feature, `faults::q_dbad_is_detected_as_in_the_frozen_code`:
//!   the frozen switch `--qcheat q_dbad` and a library injector with the binary's edit give the
//!   same error at every party.
//!
//! The final signature of the measured run is compared byte for byte by the harness golden
//! (`harness_golden.rs`), which reads it from the result line of both binaries.
//!
//! To check the drift detection by hand: change one character inside a `BEGIN`/`END` block of
//! `tests/frozen_round2/mod.rs` and run this test; `frozen_copy_is_verbatim` fails, and reverting
//! the change makes it pass again.

#![allow(dead_code)]

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_round2;

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::high_bits;
use talus_core::params::N;
use talus_core::sharing::PartyId;
use talus_core::types::{ThresholdPublicKey, ThresholdSignature};
use talus_mpc::boolean::{bopen, bshare, BitShare};
use talus_mpc::keygen::{dealer_free_keygen, MpcSignerState};
use talus_mpc::nonce_ledger::{ConsumedLedger, LedgerReject, Sid};
use talus_mpc::protocol::bridge::{self, BridgeRounds, DaBits};
use talus_mpc::protocol::decompose::HIGH_BITS;
use talus_mpc::protocol::lanes::{Wire, Word};
use talus_mpc::protocol::online::repeat::{self, RepeatInput, RepeatLedger, RepeatRounds};
use talus_mpc::protocol::online::round2::{self, Round2Input, Round2Outcome, Round2Rounds};
use talus_mpc::protocol::online::{AggregateOutcome, Round1Outcome};
use talus_mpc::protocol::{Ctx, ProtocolError};
use talus_mpc::transport::{
    InProcessNetwork, InProcessTransport, Round, Transport, TransportError,
};

use frozen_round2::shim::Sent;
use frozen_round2::{Party, Round2Inputs};

/// Round timeout of the in-process network.
const ROUND_TIMEOUT: Duration = Duration::from_secs(60);
/// The modulus.
const Q: u64 = talus_core::params::Q as u64;
/// The measured number of coordinates (`--k 1536`).
const FULL: usize = MlDsa65::K * N;
/// Seed of the trusted dealer of the test daBits and triples.
const DEALER_SEED: u64 = 0x7e57_d1a2;
/// Seed of the binary's test key fixture.
const KEY_SEED: u64 = 0x535_4B45;
/// The message every member signs.
const MESSAGE: &[u8] = b"hello TALUS";
/// The message of the repeat request (the binary's).
const REPEAT_MESSAGE: &[u8] = b"a second message";
/// The session id of the test entry.
const SID: Sid = [0x51; 32];
/// Nonces compared at (5, 3).
const NONCE_SEEDS: u64 = 12;

type W1 = <MlDsa65 as MlDsaLevel>::S2Vec;
type S1 = <MlDsa65 as MlDsaLevel>::S1Vec;
type Pk = ThresholdPublicKey<MlDsa65>;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_round2/mod.rs");
/// The blocks of the copy and the fewest lines each must have.
const BLOCKS: [(usize, usize); 7] = [(1, 40), (2, 20), (3, 12), (4, 5), (5, 12), (6, 110), (7, 6)];

fn lf(s: &str) -> String {
    s.replace("\r\n", "\n")
}

/// The text between `// BEGIN FROZEN BLOCK i` and `// END FROZEN BLOCK i`.
fn frozen_block(copy: &str, i: usize) -> String {
    let begin = format!("// BEGIN FROZEN BLOCK {i}\n");
    let end = format!("// END FROZEN BLOCK {i}\n");
    let from = copy.find(&begin).expect("begin marker") + begin.len();
    let to = copy.find(&end).expect("end marker");
    copy[from..to].to_string()
}

/// The blocks of `copy` that do not occur verbatim in `source` (or are too short).
fn drifted_blocks(source: &str, copy: &str) -> Vec<usize> {
    BLOCKS
        .iter()
        .filter(|&&(i, min_lines)| {
            let block = frozen_block(copy, i);
            block.lines().count() < min_lines || !source.contains(&block)
        })
        .map(|&(i, _)| i)
        .collect()
}

#[test]
fn frozen_copy_is_verbatim() {
    let drifted = drifted_blocks(&lf(FROZEN_SOURCE), &lf(FROZEN_COPY));
    assert!(
        drifted.is_empty(),
        "frozen blocks {drifted:?} differ from e2e_v651_tags.rs"
    );
}

#[test]
fn the_drift_check_catches_a_mutation() {
    let source = lf(FROZEN_SOURCE);
    let copy = lf(FROZEN_COPY);
    let in_round2 = "party.send_to(5_000_000_020, 1, &z_msg)";
    assert_eq!(source.matches(in_round2).count(), 1, "mutation target");
    let mutated_source = source.replace(in_round2, "party.send_to(5_000_000_021, 1, &z_msg)");
    assert_eq!(drifted_blocks(&mutated_source, &copy), vec![6]);
    let in_bridge = "stage=qbridge_delta_open reason=[{e}]";
    assert_eq!(copy.matches(in_bridge).count(), 1, "mutation target");
    let mutated_copy = copy.replace(in_bridge, "stage=qbridge_delta_opened reason=[{e}]");
    assert_eq!(drifted_blocks(&source, &mutated_copy), vec![5]);
}

// ---- running a committee ----

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(f: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut f = std::pin::pin!(f);
    loop {
        if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
        std::thread::park();
    }
}

/// Run `party(id, endpoint)` for parties `1..=n`, each on its own thread; results in party order.
fn run_committee<R: Send, F, Fut>(n: usize, party: F) -> Vec<R>
where
    F: Fn(PartyId, InProcessTransport) -> Fut + Sync,
    Fut: Future<Output = R>,
{
    let net = InProcessNetwork::new(n).with_round_timeout(ROUND_TIMEOUT);
    std::thread::scope(|s| {
        let handles: Vec<_> = (1..=n as PartyId)
            .map(|id| {
                let end = net.endpoint(id);
                let party = &party;
                s.spawn(move || block_on(party(id, end)))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("party thread"))
            .collect()
    })
}

/// A transport that records every payload sent.
struct Recorder {
    end: InProcessTransport,
    sent: Mutex<Vec<Sent>>,
}

impl Recorder {
    fn new(end: InProcessTransport) -> Self {
        Self {
            end,
            sent: Mutex::new(Vec::new()),
        }
    }

    fn into_record(self) -> Vec<Sent> {
        self.sent.into_inner().unwrap()
    }
}

impl Transport for Recorder {
    fn my_id(&self) -> PartyId {
        self.end.my_id()
    }

    fn peers(&self) -> &[PartyId] {
        self.end.peers()
    }

    async fn send_to(
        &self,
        round: Round,
        to: PartyId,
        payload: Vec<u8>,
    ) -> Result<(), TransportError> {
        self.sent.lock().unwrap().push((round, to, payload.clone()));
        self.end.send_to(round, to, payload).await
    }

    async fn broadcast(&self, round: Round, payload: Vec<u8>) -> Result<(), TransportError> {
        for &to in self.end.peers() {
            self.sent.lock().unwrap().push((round, to, payload.clone()));
        }
        self.end.broadcast(round, payload).await
    }

    fn recv_round(
        &self,
        round: Round,
        from: &[PartyId],
    ) -> impl Future<Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>> + Send {
        self.end.recv_round(round, from)
    }

    fn bytes_sent(&self) -> u64 {
        self.end.bytes_sent()
    }
}

/// The stage marks without their timings.
fn bytes_only(stages: &[String]) -> Vec<String> {
    stages
        .iter()
        .flat_map(|s| {
            s.split(' ')
                .filter(|tok| !tok.contains("_ms=") && !tok.is_empty())
                .map(str::to_string)
        })
        .collect()
}

/// Shares of `value` for parties `1..=n` from a random polynomial of degree `t - 1`.
fn shamir(value: u64, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let poly: Vec<u64> = std::iter::once(value % Q)
        .chain((1..t).map(|_| rng.gen_range(0..Q)))
        .collect();
    (1..=n as u64)
        .map(|x| poly.iter().rev().fold(0, |acc, &c| (acc * x + c) % Q))
        .collect()
}

// ---- fault injection on the library side ----

#[cfg(not(feature = "fault-injection"))]
type Faults = ();
#[cfg(feature = "fault-injection")]
type Faults = dyn talus_mpc::testing::FaultInjector + Sync;
#[cfg(not(feature = "fault-injection"))]
const NO_FAULTS: &Faults = &();
#[cfg(feature = "fault-injection")]
const NO_FAULTS: &Faults = &talus_mpc::testing::NoFaults;

#[cfg(not(feature = "fault-injection"))]
fn with_faults<'a>(ctx: Ctx<'a, Recorder>, _faults: &'a Faults) -> Ctx<'a, Recorder> {
    ctx
}
#[cfg(feature = "fault-injection")]
fn with_faults<'a>(ctx: Ctx<'a, Recorder>, faults: &'a Faults) -> Ctx<'a, Recorder> {
    ctx.with_faults(faults)
}

// ---- the bridge ----

/// The bridge's inputs at every party, and the bits in the clear.
struct BridgeInputs {
    /// `[party][bit][lane]`: F_q shares of the bits.
    field_bits: Vec<Vec<Vec<u64>>>,
    /// `[party][daBit]`: GF(2^8) shares of the daBits.
    binary: Vec<Vec<u8>>,
    /// `[party][daBit]`: F_q shares of the same daBits.
    field: Vec<Vec<u32>>,
    /// `[party][triple]`.
    triples: Vec<Vec<(u32, u32, u32)>>,
    /// `[lane][bit]`.
    bits: Vec<Vec<u8>>,
}

fn bridge_inputs(n: usize, t: usize, k: usize) -> BridgeInputs {
    let mut rng = ChaCha20Rng::seed_from_u64(DEALER_SEED);
    let bits: Vec<Vec<u8>> = (0..k)
        .map(|_| (0..HIGH_BITS).map(|_| rng.gen_range(0..2)).collect())
        .collect();
    let mut field_bits = vec![vec![vec![0u64; k]; HIGH_BITS]; n];
    for (j, lane) in bits.iter().enumerate() {
        for (i, &bit) in lane.iter().enumerate() {
            let shares = shamir(u64::from(bit), t, n, &mut rng);
            for p in 0..n {
                field_bits[p][i][j] = shares[p];
            }
        }
    }
    let (mut binary, mut field, mut triples) = (
        vec![Vec::new(); n],
        vec![Vec::new(); n],
        vec![Vec::new(); n],
    );
    for _ in 0..k * HIGH_BITS {
        let r: u8 = rng.gen_range(0..2);
        let gf = bshare(r, t, n, &mut rng).expect("sharing");
        let fq = shamir(u64::from(r), t, n, &mut rng);
        let (a, b) = (rng.gen_range(0..Q), rng.gen_range(0..Q));
        let (sa, sb, sc) = (
            shamir(a, t, n, &mut rng),
            shamir(b, t, n, &mut rng),
            shamir(a * b % Q, t, n, &mut rng),
        );
        for p in 0..n {
            binary[p].push(gf[p].value);
            field[p].push(fq[p] as u32);
            triples[p].push((sa[p] as u32, sb[p] as u32, sc[p] as u32));
        }
    }
    BridgeInputs {
        field_bits,
        binary,
        field,
        triples,
        bits,
    }
}

/// GF(2^8) shares as `(x, value)` pairs, for the comparison.
fn comparable(shares: Vec<Vec<BitShare>>) -> Vec<Vec<(u8, u8)>> {
    shares
        .into_iter()
        .map(|lane| lane.into_iter().map(|s| (s.x, s.value)).collect())
        .collect()
}

/// One party's bridge result as the test compares it.
type BridgeResult = Result<BridgeRun, String>;

fn run_frozen_bridge(n: usize, t: usize, k: usize, qcheat: &'static str) -> Vec<BridgeResult> {
    let inputs = bridge_inputs(n, t, k);
    run_committee(n, |id, end| {
        let p = (id - 1) as usize;
        let inputs = &inputs;
        async move {
            let party = Party::new(end);
            frozen_round2::set_bridge_material(
                inputs.binary[p].clone(),
                inputs.field[p].clone(),
                inputs.triples[p].clone(),
            );
            let (ws, stage) =
                frozen_round2::frozen_bridge(&party, t, k, inputs.field_bits[p].clone(), qcheat)
                    .await
                    .map_err(|e| format!("{e:#}"))?;
            Ok((party.into_record(), comparable(ws), bytes_only(&stage)))
        }
    })
}

async fn library_bridge_party(
    end: InProcessTransport,
    t: usize,
    inputs: &BridgeInputs,
    faults: &Faults,
) -> Result<BridgeRun, ProtocolError> {
    let rec = Recorder::new(end);
    let ctx = with_faults(Ctx::unvalidated(&rec, t)?, faults);
    let p = (ctx.my_id() - 1) as usize;
    let word: Word = inputs.field_bits[p]
        .iter()
        .map(|lanes| Wire::Shared(lanes.clone()))
        .collect();
    let dabits = DaBits {
        binary: &inputs.binary[p],
        field: &inputs.field[p],
    };
    let ws = bridge::to_binary(
        ctx,
        &word,
        dabits,
        &inputs.triples[p],
        BridgeRounds::NETWORKED_RUN,
    )
    .await?;
    let stages = vec![format!("qbridge_bytes={}", rec.bytes_sent())];
    Ok((rec.into_record(), comparable(ws), stages))
}

fn run_library_bridge(
    n: usize,
    t: usize,
    k: usize,
    faults: &Faults,
) -> (BridgeInputs, Vec<BridgeResult>) {
    let inputs = bridge_inputs(n, t, k);
    let results = run_committee(n, |_, end| {
        let inputs = &inputs;
        async move {
            library_bridge_party(end, t, inputs, faults)
                .await
                .map_err(|e| e.to_string())
        }
    });
    (inputs, results)
}

/// One party's bridge run: payloads, GF(2^8) shares `(x, value)` lane by lane, stages.
type BridgeRun = (Vec<Sent>, Vec<Vec<(u8, u8)>>, Vec<String>);

/// The bits opened from every party's GF(2^8) shares: `[lane][bit]`.
fn open_binary(results: &[BridgeRun], k: usize) -> Vec<Vec<u8>> {
    (0..k)
        .map(|j| {
            (0..HIGH_BITS)
                .map(|i| {
                    let column: Vec<BitShare> = results
                        .iter()
                        .map(|r| BitShare {
                            x: r.1[j][i].0,
                            value: r.1[j][i].1,
                        })
                        .collect();
                    bopen(&column)
                })
                .collect()
        })
        .collect()
}

#[test]
fn library_reproduces_the_frozen_bridge() {
    let frozen = run_frozen_bridge(5, 3, FULL, "none");
    let (inputs, library) = run_library_bridge(5, 3, FULL, NO_FAULTS);
    let library: Vec<_> = library
        .into_iter()
        .map(|r| r.expect("library run"))
        .collect();
    for (p, (f, l)) in frozen.into_iter().zip(&library).enumerate() {
        let f = f.expect("frozen run");
        let rounds: Vec<Round> = f.0.iter().map(|m| m.0).collect();
        for round in [
            BridgeRounds::NETWORKED_RUN.products,
            BridgeRounds::NETWORKED_RUN.deltas,
        ] {
            assert!(
                rounds.contains(&round),
                "party {} sent nothing in round {round}",
                p + 1
            );
        }
        assert_eq!(f.2, l.2, "party {} stages", p + 1);
        assert_eq!(&f, l, "party {}", p + 1);
    }
    assert_eq!(open_binary(&library, FULL), inputs.bits);
}

// ---- round 2 and the repeat request ----

/// The binary's test key: the public key and every member's key share.
fn test_key(n: usize, t: usize) -> (Pk, Vec<MpcSignerState<MlDsa65>>) {
    let (coordinator, signers) =
        dealer_free_keygen::<MlDsa65>(t, n, &mut ChaCha20Rng::seed_from_u64(KEY_SEED));
    (coordinator.pk, signers)
}

/// Every party's share of a nonce `y` (uniform in `[-(gamma1 - 1), gamma1]`, as in FIPS 204) and
/// `w1 = HighBits(A y)`.
fn nonce(n: usize, t: usize, pk: &Pk, seed: u64) -> (Vec<S1>, W1) {
    let mut rng = ChaCha20Rng::seed_from_u64(0x9e17_0000 + seed);
    let gamma1 = i64::from(MlDsa65::GAMMA1);
    let q = Q as i64;
    let mut y = MlDsa65::s1_zero();
    let mut shares = vec![MlDsa65::s1_zero(); n];
    for c in 0..MlDsa65::L * N {
        let value = (rng.gen_range(-(gamma1 - 1)..=gamma1) + q) % q;
        y.poly_mut(c / N).coeffs[c % N] = value as u32;
        let s = shamir(value as u64, t, n, &mut rng);
        for p in 0..n {
            shares[p].poly_mut(c / N).coeffs[c % N] = s[p] as u32;
        }
    }
    let a = MlDsa65::expand_a(&pk.rho);
    let w = MlDsa65::mat_vec_mul(&a, &y);
    let mut w1 = MlDsa65::s2_zero();
    for c in 0..MlDsa65::K * N {
        w1.poly_mut(c / N).coeffs[c % N] = high_bits(w.poly(c / N).coeffs[c % N], MlDsa65::GAMMA2);
    }
    (shares, w1)
}

/// How round 1 ended before round 2.
#[derive(Clone, Copy, Debug)]
enum Round1End {
    /// Every member of the signing set accepted `w1`.
    Accepted,
    /// This member's round 1 did not accept (a missing reveal); the others accepted.
    MissingAt(PartyId),
    /// Every member's preflight refused the request.
    PreflightRejected,
}

/// Party `id`'s round-1 outcome in `end`.
fn round1_outcome(id: PartyId, s: &[PartyId], end: Round1End, w1: &W1) -> Round1Outcome<W1> {
    if !s.contains(&id) {
        return Round1Outcome::NotInSigningSet;
    }
    match end {
        Round1End::PreflightRejected => Round1Outcome::PreflightRejected("sid"),
        Round1End::MissingAt(p) if p == id => Round1Outcome::MissingReveal {
            missing: vec![s[s.len() - 1]],
            rejected: vec![],
        },
        _ => Round1Outcome::Accepted(w1.clone()),
    }
}

/// What one party produced in round 2 and the repeat request, in the same terms on both sides.
#[derive(Debug, PartialEq)]
struct Round2Run {
    sent: Vec<Sent>,
    outcome: String,
    c_hex: String,
    fresh_after_reject: String,
    repeat: String,
    stages: Vec<String>,
}

/// The shared inputs of one round-2 comparison.
struct Round2Case<'a> {
    n: usize,
    t: usize,
    s: &'a [PartyId],
    pk: &'a Pk,
    signers: &'a [MpcSignerState<MlDsa65>],
    pooled: &'a [S1],
    w1: &'a W1,
    end: Round1End,
}

fn run_frozen_round2(case: &Round2Case<'_>) -> Vec<Result<Round2Run, String>> {
    run_committee(case.n, |id, end| {
        let p = (id - 1) as usize;
        let round1 = round1_outcome(id, case.s, case.end, case.w1);
        async move {
            let party = Party::new(end);
            let inputs = Round2Inputs {
                t: case.t,
                s_set: case.s.to_vec(),
                pk: case.pk,
                signer: &case.signers[p],
                pooled: &case.pooled[p],
                round1_w1: match &round1 {
                    Round1Outcome::Accepted(w1) => Some(w1.clone()),
                    _ => None,
                },
                round1_outcome: round1.to_string(),
                preflight_ok: !matches!(round1, Round1Outcome::PreflightRejected(_)),
                sid: SID,
                msg: MESSAGE,
            };
            let out = frozen_round2::frozen_round2(&party, inputs)
                .await
                .map_err(|e| format!("{e:#}"))?;
            Ok(Round2Run {
                sent: party.into_record(),
                outcome: out.outcome,
                c_hex: out.c_hex,
                fresh_after_reject: out.fresh_after_reject,
                repeat: out.repeat,
                stages: bytes_only(&out.stage),
            })
        }
    })
}

/// The in-memory one-use ledger of the tests.
struct Ledger(ConsumedLedger);

impl RepeatLedger for Ledger {
    fn consume_again(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        quorum: &[PartyId],
    ) -> Result<(), LedgerReject> {
        self.0.try_consume(sid, bound, quorum)
    }
}

/// One party's library round 2 and repeat request, called as `networked_party` calls them; the
/// library's signature (if any) on the side.
async fn library_round2_party(
    end: InProcessTransport,
    case: &Round2Case<'_>,
    rounds: Round2Rounds,
) -> Result<(Round2Run, Option<Vec<u8>>), ProtocolError> {
    let rec = Recorder::new(end);
    let ctx = Ctx::unvalidated(&rec, case.t)?;
    let id = ctx.my_id();
    let p = (id - 1) as usize;
    let s = case.s;
    let round1 = round1_outcome(id, s, case.end, case.w1);
    let in_s = s.contains(&id);
    let preflight_ok = !matches!(round1, Round1Outcome::PreflightRejected(_));
    let mut ledger = Ledger(ConsumedLedger::new(1 << 14));
    if in_s && preflight_ok {
        ledger
            .0
            .try_consume(&SID, s, s)
            .expect("round 1 consumption");
    }
    let input = Round2Input {
        signing_set: s,
        coordinator: s[0],
        message: MESSAGE,
        public_key: case.pk,
        key_share: &case.signers[p],
        nonce_share: &case.pooled[p],
        rounds,
    };
    let result = round2::run::<MlDsa65, _>(ctx, &input, &round1).await?;
    let mut stages = vec![format!("round2_bytes={}", rec.bytes_sent())];
    let outcome = result
        .outcome
        .report()
        .unwrap_or_else(|| round1.to_string());
    let c_hex = match &result.challenge {
        Some(c) => c.as_ref()[..8].iter().map(|x| format!("{x:02x}")).collect(),
        None => "none".to_string(),
    };
    let signature = match &result.outcome {
        Round2Outcome::Aggregated(AggregateOutcome::Signed { signature, .. }) => {
            Some(signature.to_bytes())
        }
        _ => None,
    };
    let mut fresh_after_reject = "n/a".to_string();
    if in_s && !preflight_ok {
        fresh_after_reject = format!("{}", ledger.0.try_consume(&SID, s, s).is_ok());
    }
    let before = rec.bytes_sent();
    let repeat_input = RepeatInput {
        sid: SID,
        signing_set: s,
        coordinator: s[0],
        message: REPEAT_MESSAGE,
        rounds: RepeatRounds::NETWORKED_RUN,
    };
    let repeat = repeat::run(ctx, &repeat_input, &mut ledger)
        .await?
        .to_string();
    stages.push(format!("repeat_bytes={}", rec.bytes_sent() - before));
    let run = Round2Run {
        sent: rec.into_record(),
        outcome,
        c_hex,
        fresh_after_reject,
        repeat,
        stages,
    };
    Ok((run, signature))
}

/// One party's library round 2 and repeat request, with its encoded signature if it signed.
type LibraryRound2 = Result<(Round2Run, Option<Vec<u8>>), String>;

fn run_library_round2(case: &Round2Case<'_>, rounds: Round2Rounds) -> Vec<LibraryRound2> {
    run_committee(case.n, |_, end| async move {
        library_round2_party(end, case, rounds)
            .await
            .map_err(|e| e.to_string())
    })
}

/// Whether `signature` (FIPS 204 encoding) verifies for `MESSAGE` under the encoded `pk`, both
/// decoded first, with the `talus-core` verifier.
fn verifies_from_encoding(pk: &Pk, signature: &[u8]) -> bool {
    let pk = ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&pk.to_bytes()).expect("pk decodes");
    let sig = ThresholdSignature::<MlDsa65>::from_sig_bytes(signature).expect("signature decodes");
    sig.verify(&pk, MESSAGE) && !sig.verify(&pk, b"another message")
}

/// Compares the frozen and the library run of `case`; returns party 1's outcome.
fn compare_round2(case: &Round2Case<'_>) -> String {
    let frozen = run_frozen_round2(case);
    let library = run_library_round2(case, Round2Rounds::NETWORKED_RUN);
    let mut first = String::new();
    for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
        let f = f.expect("frozen run");
        let (l, signature) = l.expect("library run");
        assert_eq!(f.stages, l.stages, "{:?} party {}", case.end, p + 1);
        assert_eq!(f, l, "{:?} party {}", case.end, p + 1);
        if let Some(signature) = signature {
            assert!(
                verifies_from_encoding(case.pk, &signature),
                "the library's signature verifies"
            );
        }
        if p == 0 {
            first = l.outcome;
        }
    }
    first
}

#[test]
fn library_reproduces_the_frozen_round2_and_repeat() {
    let (n, t, s) = (5, 3, [1, 2, 3]);
    let (pk, signers) = test_key(n, t);
    let mut outcomes = Vec::new();
    let mut signing_seed = None;
    for seed in 0..NONCE_SEEDS {
        let (pooled, w1) = nonce(n, t, &pk, seed);
        let case = Round2Case {
            n,
            t,
            s: &s,
            pk: &pk,
            signers: &signers,
            pooled: &pooled,
            w1: &w1,
            end: Round1End::Accepted,
        };
        let outcome = compare_round2(&case);
        if outcome == "SIGNED fips_verify=true" && signing_seed.is_none() {
            signing_seed = Some(seed);
        }
        outcomes.push(outcome);
    }
    assert!(
        outcomes.iter().any(|o| o == "SIGNED fips_verify=true"),
        "{outcomes:?}"
    );
    assert!(
        outcomes.iter().any(|o| o == "ROUND2-REJECT zbound"),
        "{outcomes:?}"
    );
    let (pooled, w1) = nonce(n, t, &pk, signing_seed.expect("a signing nonce"));
    for end in [Round1End::MissingAt(2), Round1End::PreflightRejected] {
        let case = Round2Case {
            n,
            t,
            s: &s,
            pk: &pk,
            signers: &signers,
            pooled: &pooled,
            w1: &w1,
            end,
        };
        let outcome = compare_round2(&case);
        match end {
            Round1End::MissingAt(_) => assert_eq!(outcome, "ROUND2-MISSING-RESPONSES"),
            _ => assert_eq!(outcome, "PREFLIGHT-REJECT reason=sid"),
        }
    }
}

#[test]
fn a_changed_round_layout_is_caught() {
    let (n, t, s) = (5, 3, [1, 2, 3]);
    let (pk, signers) = test_key(n, t);
    let (pooled, w1) = nonce(n, t, &pk, 0);
    let case = Round2Case {
        n,
        t,
        s: &s,
        pk: &pk,
        signers: &signers,
        pooled: &pooled,
        w1: &w1,
        end: Round1End::Accepted,
    };
    let frozen = run_frozen_round2(&case);
    let moved = Round2Rounds {
        responses: Round2Rounds::NETWORKED_RUN.responses + 1,
    };
    let library = run_library_round2(&case, moved);
    let f = frozen[1].as_ref().expect("frozen run");
    let (l, _) = library[1].as_ref().expect("library run");
    assert_eq!(
        f.outcome, l.outcome,
        "the response does not depend on the round number"
    );
    assert_ne!(
        f.sent, l.sent,
        "a moved round must show in the payload comparison"
    );
}

// ---- another committee (validity only) ----

#[test]
fn another_committee_is_valid() {
    let (n, t, k, s) = (7, 4, 64, [1, 2, 3, 4]);
    let (inputs, bridge) = run_library_bridge(n, t, k, NO_FAULTS);
    let bridge: Vec<_> = bridge.into_iter().map(|r| r.expect("bridge")).collect();
    assert_eq!(
        open_binary(&bridge, k),
        inputs.bits,
        "the GF(2^8) shares open to the shared bits"
    );
    let (pk, signers) = test_key(n, t);
    let mut signed = false;
    for seed in 0..NONCE_SEEDS {
        let (pooled, w1) = nonce(n, t, &pk, seed);
        let case = Round2Case {
            n,
            t,
            s: &s,
            pk: &pk,
            signers: &signers,
            pooled: &pooled,
            w1: &w1,
            end: Round1End::Accepted,
        };
        let runs: Vec<_> = run_library_round2(&case, Round2Rounds::NETWORKED_RUN)
            .into_iter()
            .map(|r| r.expect("round 2"))
            .collect();
        for (p, (run, _)) in runs.iter().enumerate() {
            let in_s = s.contains(&(p as PartyId + 1));
            assert_eq!(
                run.repeat,
                if in_s { "REFUSED-REPLAY" } else { "n/a" },
                "party {}",
                p + 1
            );
            if (2..=s.len()).contains(&(p + 1)) {
                assert_eq!(run.outcome, "ROUND2-SENT");
            }
        }
        if let Some(signature) = &runs[0].1 {
            assert_eq!(runs[0].0.outcome, "SIGNED fips_verify=true");
            assert!(
                verifies_from_encoding(&pk, signature),
                "(7, 4) signature verifies from its encoding"
            );
            signed = true;
            break;
        }
        assert_eq!(
            runs[0].0.outcome, "ROUND2-REJECT zbound",
            "an unsigned attempt is a rejected one"
        );
    }
    assert!(
        signed,
        "no signing nonce among {NONCE_SEEDS} seeds at (7, 4)"
    );
}

#[cfg(feature = "fault-injection")]
mod faults {
    //! The frozen switch `--qcheat q_dbad` against a library injector with the binary's edit
    //! (`networked_party.rs: fault_switches::BridgeFaults`).

    use super::*;
    use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};

    /// The round of the bridge's opening of `d`.
    const DELTA_OPENING: u64 = BridgeRounds::NETWORKED_RUN.deltas;

    struct BadDelta;

    impl FaultInjector for BadDelta {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            if let (
                FaultPoint::BitGeneration,
                5,
                FaultTarget::FieldAt {
                    round: DELTA_OPENING,
                    values,
                },
            ) = (point, party, target)
            {
                values[0] = (values[0] + 1) % Q;
            }
        }
    }

    #[test]
    fn q_dbad_is_detected_as_in_the_frozen_code() {
        let k = 64;
        let frozen = run_frozen_bridge(5, 3, k, "q_dbad");
        let (_, library) = run_library_bridge(5, 3, k, &BadDelta);
        for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
            let (f, l) = (
                f.expect_err("frozen detects"),
                l.expect_err("library detects"),
            );
            assert_eq!(
                f,
                "stage=qbridge_delta_open reason=[InconsistentShares(5)]",
                "party {}",
                p + 1
            );
            assert_eq!(f, l, "party {}", p + 1);
        }
    }
}

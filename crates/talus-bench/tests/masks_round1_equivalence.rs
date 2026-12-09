//! Equivalence of `talus_mpc::protocol::{masks, masked_opening, entry, online::round1}` with the
//! frozen harness's masks, opening of `B'`, entry and online round 1.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_round1/mod.rs`, thirteen
//!   blocks) occurs verbatim in `src/bin/e2e_v651_tags.rs`.
//! * `the_drift_check_catches_a_mutation`: the check above fails when one character of the
//!   frozen source or of the copy is changed in memory (so a drifted copy cannot pass).
//! * `library_reproduces_the_frozen_masks_and_opening`: at (n, T) = (5, 3) and the measured
//!   1536 coordinates, the frozen `q_masks` (step 3, `--qmask`), `[W] = A[Y]` (step 2) and the
//!   opening of `B'` (step 5), and the library's `full_field_masks`, `commitment_share` and
//!   `open_masked_commitment`, run between five in-process parties with the same trusted-dealer
//!   F_q triples and the same nonce shares. Per party, the test compares every payload sent
//!   (round, recipient, bytes), the mask bits and values, `W`, `B'`, the triple phases asked
//!   for, and the stage names with their byte counts.
//! * `library_reproduces_the_frozen_entry_and_round1`: at (5, 3), the frozen steps 7 and 8 and
//!   the library's `commit_entry` and `round1::run`, on the same bit shares of a random `w1`,
//!   the same salts and the same message: every payload, the outcome text, the reveals sent,
//!   the session id, the decoded `w1`, the retained state size and the stage byte counts.
//! * `a_changed_round_layout_is_caught`: the masks comparison fails when the library runs with
//!   the flag round moved by one (the comparison is sensitive to the library side too).
//! * `another_committee_is_valid`: at (7, 4) with the signing set {1, 2, 3, 4}, where the frozen
//!   code was never run: the masks are bits that recompose to a value in `[0, q)`, `B' = W + R`,
//!   and round 1 decodes the shared `w1` at every member of the signing set (validity only).
//! * With the `fault-injection` feature, `faults::switches_are_detected_as_in_the_frozen_code`:
//!   the frozen switches `--qcheat q_sqbad, q_nonsq, q_s0, q_mref`, `--entry-cheat cor_nonbit`,
//!   `--req-cheat msg, sid, quorum` and `--r1-cheat tag, leaf`, and library injectors with the
//!   same edits (the binary's), give the same payloads and the same outcome at every party.
//!
//! To check the drift detection by hand: change one character inside a `BEGIN`/`END` block of
//! `tests/frozen_round1/mod.rs` and run this test; `frozen_copy_is_verbatim` fails, and reverting
//! the change makes it pass again.

#![allow(dead_code)]

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_round1;

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_bench::net_add::ShareInt;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::params::N;
use talus_core::sharing::PartyId;
use talus_core::types::ThresholdPublicKey;
use talus_mpc::boolean::{bshare, BitShare};
use talus_mpc::keygen::dealer_free_keygen;
use talus_mpc::nonce_ledger::{ConsumedLedger, Sid};
use talus_mpc::protocol::entry::{commit_entry, EntryInput, EntryRounds};
use talus_mpc::protocol::masked_opening::{
    commitment_lanes, commitment_share, open_masked_commitment, MASKED_OPENING_ROUND,
};
use talus_mpc::protocol::masks::{
    full_field_masks, MaskRounds, MaskTripleSource, Masks, TakenTriples, TripleRequest,
};
use talus_mpc::protocol::online::round1::{
    self, EntryLedger, Round1Input, Round1Outcome, Round1Rounds,
};
use talus_mpc::protocol::online::MU_BYTES;
use talus_mpc::protocol::{Ctx, ProtocolError};
use talus_mpc::transport::{
    InProcessNetwork, InProcessTransport, Round, Transport, TransportError,
};
use talus_mpc::w1_row_decode::w1_value_bits;

use frozen_round1::shim::Sent;
use frozen_round1::{Cli, Party};

/// Round timeout of the in-process network.
const ROUND_TIMEOUT: Duration = Duration::from_secs(60);
/// The modulus.
const Q: u64 = talus_core::params::Q as u64;
/// The measured number of coordinates (`--k 1536`).
const FULL: usize = MlDsa65::K * N;
/// Seed of the trusted dealer of the test triples.
const DEALER_SEED: u64 = 0x7e57_d1a2;
/// Seed of the binary's test key fixture.
const KEY_SEED: u64 = 0x535_4B45;
/// The message every member signs.
const MESSAGE: &[u8] = b"hello TALUS";

type W1 = <MlDsa65 as MlDsaLevel>::S2Vec;
type S1 = <MlDsa65 as MlDsaLevel>::S1Vec;
type Pk = ThresholdPublicKey<MlDsa65>;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_round1/mod.rs");
/// The blocks of the copy and the fewest lines each must have.
const BLOCKS: [(usize, usize); 13] = [
    (1, 40),
    (2, 20),
    (3, 12),
    (4, 190),
    (5, 120),
    (6, 10),
    (7, 1),
    (8, 6),
    (9, 15),
    (10, 190),
    (11, 320),
    (12, 20),
    (13, 1),
];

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
    let in_masks = "1_600_000_000 + round * 1_000_000 + 500_000";
    assert_eq!(source.matches(in_masks).count(), 1, "mutation target");
    let mutated_source = source.replace(in_masks, "1_600_000_000 + round * 1_000_000 + 500_001");
    assert_eq!(drifted_blocks(&mutated_source, &copy), vec![5]);
    let in_round1 = "party.send_to(5_000_000_010, j, &req)";
    assert_eq!(copy.matches(in_round1).count(), 1, "mutation target");
    let mutated_copy = copy.replace(in_round1, "party.send_to(5_000_000_012, j, &req)");
    assert_eq!(drifted_blocks(&source, &mutated_copy), vec![10]);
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

// ---- inputs ----

/// Shares of `value` for parties `1..=n` from a random polynomial of degree `t - 1`.
fn shamir(value: u64, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let poly: Vec<u64> = std::iter::once(value % Q)
        .chain((1..t).map(|_| rng.gen_range(0..Q)))
        .collect();
    (1..=n as u64)
        .map(|x| poly.iter().rev().fold(0, |acc, &c| (acc * x + c) % Q))
        .collect()
}

/// Trusted-dealer F_q Beaver triples for every party of an (n, t) committee.
fn deal_triples(count: usize, n: usize, t: usize) -> Vec<Vec<(u32, u32, u32)>> {
    let mut rng = ChaCha20Rng::seed_from_u64(DEALER_SEED);
    let mut out = vec![Vec::with_capacity(count); n];
    for _ in 0..count {
        let a = rng.gen_range(0..Q);
        let b = rng.gen_range(0..Q);
        let (sa, sb, sc) = (
            shamir(a, t, n, &mut rng),
            shamir(b, t, n, &mut rng),
            shamir(a * b % Q, t, n, &mut rng),
        );
        for p in 0..n {
            out[p].push((sa[p] as u32, sb[p] as u32, sc[p] as u32));
        }
    }
    out
}

/// Triples for the masks of `k` coordinates: two selection rounds' worth and a margin.
fn mask_triples(k: usize) -> usize {
    3 * k * (2 * 23 + 22) + 4096
}

/// The binary's test key and every party's share of a random nonce `y`.
fn key_and_nonce(n: usize, t: usize) -> (Pk, Vec<S1>) {
    let (coord, _) = dealer_free_keygen::<MlDsa65>(t, n, &mut ChaCha20Rng::seed_from_u64(KEY_SEED));
    let mut rng = ChaCha20Rng::seed_from_u64(0x9e_17);
    let mut pooled = vec![MlDsa65::s1_zero(); n];
    for c in 0..MlDsa65::L * N {
        let shares = shamir(rng.gen_range(0..Q), t, n, &mut rng);
        for p in 0..n {
            pooled[p].poly_mut(c / N).coeffs[c % N] = shares[p] as u32;
        }
    }
    (coord.pk, pooled)
}

/// A random `w1` and every party's GF(2^8) shares of its bits: `[party][lane][bit]`, lanes in
/// the order of the lane rule.
fn shared_w1(n: usize, t: usize) -> (W1, Vec<Vec<Vec<u8>>>) {
    let lanes = commitment_lanes::<MlDsa65>(FULL).expect("lanes");
    let mut rng = ChaCha20Rng::seed_from_u64(0x1e57);
    let mut w1 = MlDsa65::s2_zero();
    for c in 0..FULL {
        w1.poly_mut(c / N).coeffs[c % N] = rng.gen_range(0..MlDsa65::W1_MAX as u32);
    }
    let width = w1_value_bits::<MlDsa65>();
    let mut shares = vec![vec![Vec::new(); FULL]; n];
    for (j, &c) in lanes.iter().enumerate() {
        let value = w1.poly(c / N).coeffs[c % N];
        for i in 0..width {
            let s = bshare(((value >> i) & 1) as u8, t, n, &mut rng).expect("sharing");
            for p in 0..n {
                shares[p][j].push(s[p].value);
            }
        }
    }
    (w1, shares)
}

/// `a^-1 mod q` (Fermat).
fn inverse(a: u64) -> u64 {
    let (mut result, mut base, mut e) = (1u64, a % Q, Q - 2);
    while e > 0 {
        if e & 1 == 1 {
            result = result * base % Q;
        }
        base = base * base % Q;
        e >>= 1;
    }
    result
}

/// The value with shares `shares[p - 1]` at parties `p = 1..=t` (Lagrange at 0).
fn reconstruct(shares: &[u64], t: usize) -> u64 {
    let mut acc = 0;
    for i in 1..=t as u64 {
        let (mut num, mut den) = (1, 1);
        for j in (1..=t as u64).filter(|&j| j != i) {
            num = num * j % Q;
            den = den * ((j + Q - i) % Q) % Q;
        }
        acc = (acc + shares[i as usize - 1] % Q * (num * inverse(den) % Q)) % Q;
    }
    acc
}

/// The coefficients of `w`, in order.
fn flat(w: &W1) -> Vec<u32> {
    (0..MlDsa65::K)
        .flat_map(|i| w.poly(i).coeffs.to_vec())
        .collect()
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

// ---- masks and the opening of B' ----

/// What one party produced in the masks and the opening, in the same terms on both sides.
#[derive(Debug, PartialEq)]
struct MaskRun {
    sent: Vec<Sent>,
    bits: Vec<Vec<u64>>,
    values: Vec<u64>,
    w: Vec<u64>,
    opened: Vec<u64>,
    phases: Vec<(String, usize)>,
    stages: Vec<String>,
}

fn run_frozen_masks(
    n: usize,
    t: usize,
    k: usize,
    qcheat: &'static str,
) -> Vec<Result<MaskRun, String>> {
    let triples = deal_triples(mask_triples(k), n, t);
    let (pk, pooled) = key_and_nonce(n, t);
    run_committee(n, |id, end| {
        let own = triples[(id - 1) as usize].clone();
        let (pk, pooled) = (&pk, &pooled[(id - 1) as usize]);
        async move {
            let party = Party::new(end);
            frozen_round1::set_triples(own);
            let (bits, values, mut stage) = frozen_round1::frozen_masks(&party, t, k, qcheat)
                .await
                .map_err(|e| format!("{e:#}"))?;
            let (w, opened, opening_stage) =
                frozen_round1::frozen_open_bprime(&party, t, k, pk, pooled, &values)
                    .await
                    .map_err(|e| format!("{e:#}"))?;
            stage.extend(opening_stage);
            let phases = frozen_round1::phases();
            Ok(MaskRun {
                sent: party.into_record(),
                bits,
                values,
                w,
                opened,
                phases,
                stages: bytes_only(&stage),
            })
        }
    })
}

/// The library's source of triples: a trusted dealer's pool, with the requests seen.
struct Pool {
    triples: Vec<(u32, u32, u32)>,
    phases: Vec<(String, usize)>,
    reserve: Vec<bool>,
}

impl MaskTripleSource for Pool {
    async fn take(&mut self, request: TripleRequest<'_>) -> Result<TakenTriples, String> {
        if request.count > self.triples.len() {
            return Err(format!(
                "allocator: F_q triple shortage in bank 0 ({} requested, {} left)",
                request.count,
                self.triples.len()
            ));
        }
        self.phases.push((request.phase.to_string(), request.count));
        self.reserve.push(request.from_reserve);
        Ok(TakenTriples {
            triples: self.triples.drain(..request.count).collect(),
            note: None,
        })
    }
}

/// One party's library masks and opening.
async fn library_masks_party(
    end: InProcessTransport,
    t: usize,
    k: usize,
    rounds: MaskRounds,
    triples: Vec<(u32, u32, u32)>,
    inputs: (&Pk, &S1),
    faults: &Faults,
) -> Result<(MaskRun, Vec<bool>), ProtocolError> {
    let rec = Recorder::new(end);
    let ctx = with_faults(Ctx::unvalidated(&rec, t)?, faults);
    let mut pool = Pool {
        triples,
        phases: Vec::new(),
        reserve: Vec::new(),
    };
    let mut stages: Vec<String> = Vec::new();
    let mut before = rec.bytes_sent();
    let mut mark = |name: &str| {
        stages.push(format!("{name}_bytes={}", rec.bytes_sent() - before));
        before = rec.bytes_sent();
    };
    let masks: Masks = full_field_masks(ctx, k, &rounds, &mut pool, &mut mark).await?;
    stages.extend(
        masks
            .report
            .to_string()
            .split(' ')
            .filter(|s| !s.is_empty())
            .map(str::to_string),
    );
    let (pk, pooled) = inputs;
    let lanes = commitment_lanes::<MlDsa65>(k)?;
    let a = MlDsa65::expand_a(&pk.rho);
    let w = commitment_share::<MlDsa65>(&a, pooled, &lanes);
    stages.push("aw_bytes=0".to_string());
    let plain = Ctx::unvalidated(&rec, t)?;
    let start = rec.bytes_sent();
    let opened = open_masked_commitment(plain, &w, &masks.values, MASKED_OPENING_ROUND).await?;
    stages.push(format!("open_bprime_bytes={}", rec.bytes_sent() - start));
    let run = MaskRun {
        sent: rec.into_record(),
        bits: masks.bits,
        values: masks.values,
        w,
        opened,
        phases: pool.phases,
        stages,
    };
    Ok((run, pool.reserve))
}

fn run_library_masks(
    n: usize,
    t: usize,
    k: usize,
    rounds: MaskRounds,
    faults: &Faults,
) -> Vec<Result<(MaskRun, Vec<bool>), String>> {
    let triples = deal_triples(mask_triples(k), n, t);
    let (pk, pooled) = key_and_nonce(n, t);
    run_committee(n, |id, end| {
        let own = triples[(id - 1) as usize].clone();
        let inputs = (&pk, &pooled[(id - 1) as usize]);
        async move {
            library_masks_party(end, t, k, rounds, own, inputs, faults)
                .await
                .map_err(|e| e.to_string())
        }
    })
}

#[test]
fn library_reproduces_the_frozen_masks_and_opening() {
    let frozen = run_frozen_masks(5, 3, FULL, "none");
    let library = run_library_masks(5, 3, FULL, MaskRounds::NETWORKED_RUN, NO_FAULTS);
    for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
        let f = f.expect("frozen run");
        let (l, reserve) = l.expect("library run");
        let rounds: Vec<Round> = f.sent.iter().map(|m| m.0).collect();
        for round in [
            1_500_000_000,
            1_500_000_001,
            1_600_000_000,
            1_600_500_000,
            MASKED_OPENING_ROUND,
        ] {
            assert!(
                rounds.contains(&round),
                "party {} sent nothing in round {round}",
                p + 1
            );
        }
        assert_eq!(f.stages, l.stages, "party {}", p + 1);
        assert_eq!(f.phases, l.phases, "party {}", p + 1);
        assert_eq!(f, l, "party {}", p + 1);
        assert_eq!(
            reserve,
            vec![false; reserve.len()],
            "a selection in one round draws only planned slices"
        );
    }
}

#[test]
fn a_changed_round_layout_is_caught() {
    let k = 16;
    let moved = MaskRounds {
        flag_offset: MaskRounds::NETWORKED_RUN.flag_offset + 1,
        ..MaskRounds::NETWORKED_RUN
    };
    let frozen = run_frozen_masks(5, 3, k, "none");
    let library = run_library_masks(5, 3, k, moved, NO_FAULTS);
    let f = frozen[0].as_ref().expect("frozen run");
    let (l, _) = library[0].as_ref().expect("library run");
    assert_eq!(
        f.values, l.values,
        "the masks themselves do not depend on the round numbers"
    );
    assert_ne!(
        f.sent, l.sent,
        "a moved round must show in the payload comparison"
    );
}

// ---- entry and online round 1 ----

/// What one party produced in the entry and round 1, in the same terms on both sides.
#[derive(Debug, PartialEq)]
struct Round1Run {
    sent: Vec<Sent>,
    outcome: String,
    rows_sent: u64,
    preflight_ok: bool,
    w1: Option<Vec<u32>>,
    sid: Sid,
    stages: Vec<String>,
    state_bytes: usize,
}

/// The frozen command-line switches of steps 7 and 8.
#[derive(Clone, Copy)]
struct Round1Switches {
    entry: &'static str,
    request: &'static str,
    reveal: &'static str,
}

const HONEST: Round1Switches = Round1Switches {
    entry: "none",
    request: "none",
    reveal: "none",
};

/// The salt party `id` draws for its leaf in these tests.
fn salt(id: PartyId) -> [u8; 32] {
    [id as u8 ^ 0x5a; 32]
}

fn run_frozen_round1(
    n: usize,
    t: usize,
    switches: Round1Switches,
) -> Vec<Result<Round1Run, String>> {
    let (pk, _) = key_and_nonce(n, t);
    let (_, shares) = shared_w1(n, t);
    run_committee(n, |id, end| {
        let ws: Vec<ShareInt> = shares[(id - 1) as usize]
            .iter()
            .map(|lane| {
                lane.iter()
                    .map(|&value| BitShare { x: id as u8, value })
                    .collect()
            })
            .collect();
        let pk = &pk;
        async move {
            let party = Party::new(end);
            frozen_round1::set_salt(salt(id));
            let cli = Cli {
                kn: MlDsa65::L * N,
                seed: 0,
                attempt: 0,
                entry_cheat: switches.entry.into(),
                req_cheat: switches.request.into(),
                r1_cheat: switches.reveal.into(),
                ledger_dir: None,
            };
            let out =
                frozen_round1::frozen_entry_round1(&party, &cli, t, pk, ws, Some(MESSAGE.to_vec()))
                    .await
                    .map_err(|e| format!("{e:#}"))?;
            Ok(Round1Run {
                sent: party.into_record(),
                outcome: out.outcome,
                rows_sent: out.rows_sent,
                preflight_ok: out.preflight_ok,
                w1: out.w1.as_ref().map(flat),
                sid: out.sid,
                stages: bytes_only(&out.stage),
                state_bytes: out.state_bytes,
            })
        }
    })
}

/// The in-memory one-use ledger of the tests.
struct Ledger(ConsumedLedger);

impl EntryLedger for Ledger {
    fn consume(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        quorum: &[PartyId],
        _mu: &[u8; MU_BYTES],
    ) -> Result<(), String> {
        self.0
            .try_consume(sid, bound, quorum)
            .map_err(|e| format!("a fresh entry was refused: {e:?}"))
    }
}

/// One party's library entry and round 1.
async fn library_round1_party(
    end: InProcessTransport,
    t: usize,
    signing_set: &[PartyId],
    pk: &Pk,
    w1_bits: &[Vec<u8>],
    faults: &Faults,
) -> Result<Round1Run, ProtocolError> {
    let rec = Recorder::new(end);
    let ctx = with_faults(Ctx::unvalidated(&rec, t)?, faults);
    let id = ctx.my_id();
    let lanes = commitment_lanes::<MlDsa65>(FULL)?;
    let pk_bytes = pk.to_bytes();
    let input = EntryInput {
        public_key: &pk_bytes,
        level_name: "ML-DSA-65",
        entry_index: 0,
        signing_set,
        w1_bits,
        lanes: &lanes,
        salt: salt(id),
        rounds: EntryRounds::NETWORKED_RUN,
    };
    let entry = commit_entry::<MlDsa65, _>(ctx, &input).await?;
    let mut stages = vec![format!("commit_gather_echo_bytes={}", rec.bytes_sent())];
    let state_bytes = 32 * entry.roster.len() + 32 * 3 + entry.row.len() + 32 + 4 * MlDsa65::L * N;
    let round1_input = Round1Input {
        entry: &entry,
        signing_set,
        coordinator: signing_set[0],
        message: MESSAGE,
        public_key: &pk_bytes,
        rounds: Round1Rounds::NETWORKED_RUN,
    };
    let before = rec.bytes_sent();
    let mut ledger = Ledger(ConsumedLedger::new(1 << 14));
    let result = round1::run::<MlDsa65, _, _>(ctx, &round1_input, &mut ledger).await?;
    stages.push(format!("round1_bytes={}", rec.bytes_sent() - before));
    let preflight_ok = !matches!(result.outcome, Round1Outcome::PreflightRejected(_));
    let outcome = result.outcome.to_string();
    let w1 = match &result.outcome {
        Round1Outcome::Accepted(w1) => Some(flat(w1)),
        _ => None,
    };
    Ok(Round1Run {
        sent: rec.into_record(),
        outcome,
        rows_sent: result.rows_sent,
        preflight_ok,
        w1,
        sid: entry.sid,
        stages,
        state_bytes,
    })
}

fn run_library_round1(
    n: usize,
    t: usize,
    signing_set: &[PartyId],
    faults: &Faults,
) -> (W1, Vec<Result<Round1Run, String>>) {
    let (pk, _) = key_and_nonce(n, t);
    let (w1, shares) = shared_w1(n, t);
    let runs = run_committee(n, |id, end| {
        let (pk, bits) = (&pk, &shares[(id - 1) as usize]);
        async move {
            library_round1_party(end, t, signing_set, pk, bits, faults)
                .await
                .map_err(|e| e.to_string())
        }
    });
    (w1, runs)
}

#[test]
fn library_reproduces_the_frozen_entry_and_round1() {
    let frozen = run_frozen_round1(5, 3, HONEST);
    let (w1, library) = run_library_round1(5, 3, &[1, 2, 3], NO_FAULTS);
    for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
        let (f, l) = (f.expect("frozen run"), l.expect("library run"));
        let id = p + 1;
        assert_eq!(f.stages, l.stages, "party {id}");
        assert_eq!(f, l, "party {id}");
        let rounds: Vec<Round> = f.sent.iter().map(|m| m.0).collect();
        let expected: &[Round] = match id {
            1 => &[5_000_000_000, 5_000_000_001, 5_000_000_010, 5_000_000_011],
            2 | 3 => &[5_000_000_000, 5_000_000_001, 5_000_000_011],
            _ => &[5_000_000_000, 5_000_000_001],
        };
        for round in expected {
            assert!(
                rounds.contains(round),
                "party {id} sent nothing in round {round}"
            );
        }
        if id <= 3 {
            assert_eq!(f.outcome, "ROUND1-ACCEPT");
            assert_eq!(
                f.w1.as_deref(),
                Some(flat(&w1).as_slice()),
                "party {id} decodes the shared w1"
            );
        } else {
            assert_eq!(f.outcome, "not-in-S");
        }
    }
}

// ---- another committee (validity only) ----

#[test]
fn another_committee_is_valid() {
    let (n, t, k) = (7, 4, 64);
    let runs = run_library_masks(n, t, k, MaskRounds::NETWORKED_RUN, NO_FAULTS);
    let runs: Vec<MaskRun> = runs
        .into_iter()
        .map(|r| r.expect("masks and opening").0)
        .collect();
    let open = |shares: Vec<u64>| reconstruct(&shares, t);
    for j in 0..k {
        let value = open(runs.iter().map(|r| r.values[j]).collect());
        let mut recomposed = 0;
        for i in 0..23 {
            let bit = open(runs.iter().map(|r| r.bits[j][i]).collect());
            assert!(bit <= 1, "coordinate {j} bit {i}");
            recomposed += bit << i;
        }
        assert_eq!(recomposed, value, "coordinate {j}");
        assert!(value < Q);
        let w = open(runs.iter().map(|r| r.w[j]).collect());
        assert!(
            runs.iter().all(|r| r.opened[j] == (w + value) % Q),
            "B' = W + R at coordinate {j}"
        );
    }
    let signing_set = [1, 2, 3, 4];
    let (w1, round1) = run_library_round1(n, t, &signing_set, NO_FAULTS);
    for (p, r) in round1.into_iter().enumerate() {
        let r = r.expect("entry and round 1");
        if p < signing_set.len() {
            assert_eq!(r.outcome, "ROUND1-ACCEPT", "party {}", p + 1);
            assert_eq!(r.w1, Some(flat(&w1)));
            assert_eq!(r.rows_sent, 3);
        } else {
            assert_eq!(r.outcome, "not-in-S");
        }
    }
}

#[cfg(feature = "fault-injection")]
mod faults {
    //! The frozen switches against library injectors with the binary's edits
    //! (`networked_party.rs: fault_switches::{MaskFaults, Round1Faults}`).

    use super::*;
    use talus_mpc::boolean::{gf_inv, gf_mul};
    use talus_mpc::protocol::masks::smallest_non_square;
    use talus_mpc::protocol::online::SigningRequest;
    use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};

    /// The round of the first square opening.
    const FIRST_SQUARE_OPENING: u64 = MaskRounds::NETWORKED_RUN.squares + 1;

    struct MaskCheat(&'static str);

    impl FaultInjector for MaskCheat {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let FaultTarget::FieldAt {
                round: FIRST_SQUARE_OPENING,
                values,
            } = target
            else {
                return;
            };
            match (point, party, self.0) {
                (FaultPoint::BitGeneration, 5, "q_sqbad") => values[0] = (values[0] + 1) % Q,
                (FaultPoint::OpenedSquares, _, "q_s0") => values[0] = 0,
                (FaultPoint::OpenedSquares, _, "q_nonsq") => {
                    values[1] = values[1] * smallest_non_square() % Q
                }
                _ => {}
            }
        }

        fn force_branch(&self, point: FaultPoint, _party: PartyId) -> bool {
            point == FaultPoint::MaskRefill && self.0 == "q_mref"
        }
    }

    struct Round1Cheat(Round1Switches);

    impl FaultInjector for Round1Cheat {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let FaultTarget::Bytes(bytes) = target else {
                return;
            };
            let s = self.0;
            match (point, party) {
                (FaultPoint::Round1Row, 3) if s.entry == "cor_nonbit" => {
                    let lambda3 = gf_mul(gf_mul(1, 2), gf_inv(gf_mul(1 ^ 3, 2 ^ 3)));
                    bytes[0] ^= gf_mul(2, gf_inv(lambda3));
                }
                (FaultPoint::SigningRequest, 1) if s.request != "none" => {
                    let mut request = SigningRequest::decode(bytes).expect("own request");
                    match s.request {
                        "msg" => {
                            request.message = b"TALUS v535 isolated entry test messagE".to_vec()
                        }
                        "sid" => request.sid[0] ^= 1,
                        _ => request.quorum = vec![1, 2, 4],
                    }
                    *bytes = request.encode();
                }
                (FaultPoint::Round1Reveal, 2) => match s.reveal {
                    "tag" => bytes[32] ^= 1,
                    "leaf" => bytes[32 + 64 + 8 + 40] ^= 1,
                    _ => {}
                },
                _ => {}
            }
        }
    }

    #[test]
    fn switches_are_detected_as_in_the_frozen_code() {
        let k = 16;
        for cheat in ["q_sqbad", "q_nonsq", "q_s0", "q_mref"] {
            let frozen = run_frozen_masks(5, 3, k, cheat);
            let injector = MaskCheat(cheat);
            let library = run_library_masks(5, 3, k, MaskRounds::NETWORKED_RUN, &injector);
            for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
                let l = l.map(|(run, _)| run);
                match (&f, &l) {
                    (Ok(f), Ok(l)) => assert_eq!(f, l, "{cheat} party {}", p + 1),
                    (Err(f), Err(l)) => assert_eq!(f, l, "{cheat} party {}", p + 1),
                    _ => panic!(
                        "{cheat} party {}: frozen {:?} library {:?}",
                        p + 1,
                        f.as_ref().map(|_| ()),
                        l.as_ref().map(|_| ())
                    ),
                }
                if cheat == "q_sqbad" || cheat == "q_nonsq" {
                    assert!(l.is_err(), "{cheat} must abort");
                }
            }
        }
        let cases = [
            Round1Switches {
                entry: "cor_nonbit",
                ..HONEST
            },
            Round1Switches {
                request: "msg",
                ..HONEST
            },
            Round1Switches {
                request: "sid",
                ..HONEST
            },
            Round1Switches {
                request: "quorum",
                ..HONEST
            },
            Round1Switches {
                reveal: "tag",
                ..HONEST
            },
            Round1Switches {
                reveal: "leaf",
                ..HONEST
            },
        ];
        for switches in cases {
            let frozen = run_frozen_round1(5, 3, switches);
            let injector = Round1Cheat(switches);
            let (_, library) = run_library_round1(5, 3, &[1, 2, 3], &injector);
            for (p, (f, l)) in frozen.into_iter().zip(library).enumerate() {
                let (f, l) = (f.expect("frozen run"), l.expect("library run"));
                assert_eq!(f, l, "party {}", p + 1);
                let cheating_revealer = switches.reveal != "none" && p + 1 == 2;
                if p < 3 && !cheating_revealer {
                    assert_ne!(f.outcome, "ROUND1-ACCEPT", "party {}", p + 1);
                }
            }
        }
    }
}

//! Equivalence of `talus_mpc::protocol::nonce` with the frozen harness's nonce step.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_nonce/mod.rs`, five
//!   blocks) occurs verbatim in `src/bin/e2e_v651_tags.rs`.
//! * `the_drift_check_catches_a_mutation`: the check above fails when one character of the
//!   frozen source or of the copy is changed in memory (so a drifted copy cannot pass).
//! * `library_reproduces_the_frozen_nonce_step`: at (n, T) = (5, 3), the frozen steps 1 and 1b
//!   of `main` with `nonce_check_nq`, and the library's `sample_contribution`,
//!   `deal_contribution` and `range_check` (with the binary's test-profile fixture), run between
//!   five in-process parties with the same per-party seeds and the same trusted-dealer F_q
//!   triples, for all 1280 lanes (the measured configuration) and for two lanes. Per party, the
//!   test compares every payload sent (round, recipient, bytes), the pooled share, the dealt
//!   contribution, the stage names with their byte counts, the triple phases asked for and the
//!   verdict.
//! * `a_changed_round_layout_is_caught`: the same comparison fails when the library runs with
//!   one round number changed (the comparison is sensitive to the library side too).
//! * `another_committee_accepts_and_pools_the_sum`: at (7, 4), where the frozen code was never
//!   measured, every party accepts, the pooled shares reconstruct to the sum of the
//!   contributions, and every contribution is in range (validity only).
//! * With the `fault-injection` feature, `faults::cheats_are_detected_as_in_the_frozen_code`:
//!   the frozen switches `n_lo`, `n_hi`, `n_wrap`, `n_badshare`, `n_cancel`, `n_cancelpoly`,
//!   `n_maskmis`, `n_qbit2`, `n_qbitm1` and the library injectors for them give the same
//!   payloads and the same detection at every party.
//!
//! To check the drift detection by hand: change one character inside a `BEGIN`/`END` block of
//! `tests/frozen_nonce/mod.rs` (for example `800_001` to `800_002` in `nonce_check_nq`) and run
//! this test; `frozen_copy_is_verbatim` fails, and reverting the change makes it pass again.

#![allow(dead_code)]

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_nonce;

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa65, MlDsaLevel};
use talus_core::sharing::PartyId;
use talus_mpc::protocol::nonce::{
    check_lanes, deal_contribution, range_check, range_check_partial, range_check_triples,
    sample_contribution, DealtNonce, NonceParams, NonceRounds, RangeCheckInput, Verdict,
};
use talus_mpc::protocol::{Ctx, ProtocolError};
use talus_mpc::transport::{
    InProcessNetwork, InProcessTransport, Round, Transport, TransportError,
};

use frozen_nonce::shim::Sent;
use frozen_nonce::{Cli, Party};

/// Round timeout of the in-process network.
const ROUND_TIMEOUT: Duration = Duration::from_secs(20);
/// The modulus.
const Q: u64 = talus_core::params::Q as u64;
/// The binary's seed rules of the nonce stream and of the bit-sharing stream.
const NONCE_SEED: u64 = 0x505_0000;
const NONCE_BITS_SEED: u64 = 0x616_B170;
/// Seed of the trusted dealer of the test triples.
const DEALER_SEED: u64 = 0x7e57_d1a1;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_nonce/mod.rs");
/// The blocks of the copy and the fewest lines each must have.
const BLOCKS: [(usize, usize); 5] = [(1, 15), (2, 20), (3, 12), (4, 100), (5, 50)];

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
    let in_check = "open_packed(party, id, t, &res, 800_001)";
    assert_eq!(source.matches(in_check).count(), 1, "mutation target");
    let mutated_source = source.replace(in_check, "open_packed(party, id, t, &res, 800_002)");
    assert_eq!(drifted_blocks(&mutated_source, &copy), vec![4]);
    let in_deal = "let bnd = (MlDsa65::GAMMA1 / n as u32) as u64;";
    assert_eq!(copy.matches(in_deal).count(), 1, "mutation target");
    let mutated_copy = copy.replace(
        in_deal,
        "let bnd = (MlDsa65::GAMMA1 / n as u32) as u64 + 1;",
    );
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

// ---- the two sides ----

/// One configuration: checked lanes, the run's seed, and the cheat (frozen switch name).
#[derive(Clone, Copy)]
struct Scenario {
    lanes: usize,
    seed: u64,
    cheat: &'static str,
}

/// What one party produced, in the same terms on both sides.
#[derive(Debug, PartialEq)]
struct Outcome {
    sent: Vec<Sent>,
    pooled: Vec<u32>,
    contribution: Vec<u32>,
    stages: Vec<String>,
    phases: Vec<(String, usize)>,
    detection: Option<(String, String)>,
}

/// Trusted-dealer F_q Beaver triples for every party of an (n, t) committee.
fn deal_triples(count: usize, n: usize, t: usize) -> Vec<Vec<(u32, u32, u32)>> {
    let mut rng = ChaCha20Rng::seed_from_u64(DEALER_SEED);
    let share = |v: u64, rng: &mut ChaCha20Rng| -> Vec<u32> {
        let poly: Vec<u64> = std::iter::once(v)
            .chain((1..t).map(|_| rng.gen_range(0..Q)))
            .collect();
        (1..=n as u64)
            .map(|x| poly.iter().rev().fold(0, |acc, &c| (acc * x + c) % Q) as u32)
            .collect()
    };
    let mut out = vec![Vec::with_capacity(count); n];
    for _ in 0..count {
        let a = rng.gen_range(0..Q);
        let b = rng.gen_range(0..Q);
        let (sa, sb, sc) = (
            share(a, &mut rng),
            share(b, &mut rng),
            share(a * b % Q, &mut rng),
        );
        for p in 0..n {
            out[p].push((sa[p], sb[p], sc[p]));
        }
    }
    out
}

/// The stage marks without their timings.
fn bytes_only(stages: &[String]) -> Vec<String> {
    stages
        .iter()
        .flat_map(|s| {
            s.split(' ')
                .filter(|tok| !tok.contains("_ms="))
                .map(str::to_string)
        })
        .collect()
}

fn run_frozen(s: Scenario, n: usize, t: usize) -> Vec<Outcome> {
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let triples = deal_triples(range_check_triples(&params, s.lanes * n), n, t);
    run_committee(n, |id, end| {
        let own = triples[(id - 1) as usize].clone();
        async move {
            let party = Party::new(end);
            frozen_nonce::set_triples(own);
            let cli = Cli {
                ncheck: "nq".into(),
                cheat: s.cheat.into(),
                kn: s.lanes,
                seed: s.seed,
            };
            let out = frozen_nonce::frozen_nonce(&party, &cli, n, t)
                .await
                .expect("frozen run");
            Outcome {
                sent: party.into_record(),
                pooled: out.pooled,
                contribution: out.contribution,
                stages: bytes_only(&out.stage),
                phases: frozen_nonce::phases(),
                detection: out.outcome,
            }
        }
    })
}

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

/// The binary's contribution: the library's sample with the test-profile boundary fixture on
/// the first two lanes of parties 4 and 5 (`networked_party`, step 1).
fn contribution(
    params: &NonceParams,
    lanes: &[usize],
    id: PartyId,
    rng: &mut ChaCha20Rng,
) -> Vec<u64> {
    let cen = |v: i64| -> u64 { ((v % Q as i64 + Q as i64) % Q as i64) as u64 };
    let bi = params.bound as i64;
    let mut values = sample_contribution(params, rng);
    if id == 5 {
        values[lanes[0]] = cen(-bi + 1);
        values[lanes[1]] = cen(bi);
    }
    if id == 4 {
        values[lanes[0]] = cen(bi);
        values[lanes[1]] = cen(-bi + 1);
    }
    values
}

/// One party's library run; also returns the dealing for validity checks.
async fn library_party(
    s: Scenario,
    t: usize,
    rounds: NonceRounds,
    end: InProcessTransport,
    mut triples: Vec<(u32, u32, u32)>,
    faults: &Faults,
) -> Result<(Outcome, DealtNonce), ProtocolError> {
    let rec = Recorder::new(end);
    let ctx = with_faults(Ctx::unvalidated(&rec, t)?, faults);
    let id = ctx.my_id();
    let params = NonceParams::for_level::<MlDsa65>(ctx.committee_size())?;
    let lanes = check_lanes(s.lanes, params.coefficients)?;
    let mut rng = ChaCha20Rng::seed_from_u64(NONCE_SEED ^ (s.seed << 20) ^ u64::from(id));
    let values = contribution(&params, &lanes, id, &mut rng);
    let dealt = deal_contribution(ctx, &mut rng, &values, rounds.contribution).await?;
    let mut stages = vec![format!("nonce_deal_bytes={}", rec.bytes_sent())];
    let mut phases = Vec::new();
    let mut source = |phase: &str, count: usize| -> Result<Vec<(u32, u32, u32)>, String> {
        phases.push((phase.to_string(), count));
        Ok(triples.drain(..count).collect())
    };
    let mut bit_rng =
        ChaCha20Rng::seed_from_u64(NONCE_BITS_SEED ^ (s.seed << 24) ^ (u64::from(id) << 8));
    let input = RangeCheckInput {
        params: &params,
        lanes: &lanes,
        dealt: &dealt,
        rounds: &rounds,
    };
    let mut b0 = rec.bytes_sent();
    let mut mark = |name: &str| {
        stages.push(format!("{name}_bytes={}", rec.bytes_sent() - b0));
        b0 = rec.bytes_sent();
    };
    // the library's range check takes only full coverage; the frozen harness's small lane
    // counts run through the test-only partial check
    let verdict = if lanes.len() == params.coefficients {
        range_check(ctx, &mut bit_rng, &input, &mut source, &mut mark).await?
    } else {
        range_check_partial(ctx, &mut bit_rng, &input, &mut source, &mut mark).await?
    };
    let detection = match verdict {
        Verdict::Accept(_) => None,
        Verdict::Reject(r) => Some((r.kind().to_string(), r.to_string())),
    };
    let outcome = Outcome {
        sent: rec.sent.into_inner().unwrap(),
        pooled: dealt.pooled.clone(),
        contribution: dealt.contribution.iter().map(|&v| v as u32).collect(),
        stages,
        phases,
        detection,
    };
    Ok((outcome, dealt))
}

fn run_library(
    s: Scenario,
    n: usize,
    t: usize,
    rounds: NonceRounds,
    faults: &Faults,
) -> Vec<(Outcome, DealtNonce)> {
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let triples = deal_triples(range_check_triples(&params, s.lanes * n), n, t);
    run_committee(n, |id, end| {
        let own = triples[(id - 1) as usize].clone();
        async move {
            library_party(s, t, rounds, end, own, faults)
                .await
                .expect("library run")
        }
    })
}

/// Asserts that both sides produced the same outcome at every party.
fn assert_same(frozen: &[Outcome], library: &[(Outcome, DealtNonce)], what: &str) {
    for (i, (f, (l, _))) in frozen.iter().zip(library).enumerate() {
        let party = i + 1;
        assert_eq!(
            f.sent.len(),
            l.sent.len(),
            "{what}: party {party}: number of payloads"
        );
        for (k, (fs, ls)) in f.sent.iter().zip(&l.sent).enumerate() {
            assert!(
                fs == ls,
                "{what}: party {party}: payload {k} differs (round {} -> {} vs round {} -> {})",
                fs.0,
                fs.1,
                ls.0,
                ls.1
            );
        }
        assert_eq!(f.pooled, l.pooled, "{what}: party {party}: pooled share");
        assert_eq!(
            f.contribution, l.contribution,
            "{what}: party {party}: contribution"
        );
        assert_eq!(f.stages, l.stages, "{what}: party {party}: stages");
        assert_eq!(f.phases, l.phases, "{what}: party {party}: triple phases");
        assert_eq!(f.detection, l.detection, "{what}: party {party}: verdict");
    }
}

#[test]
fn library_reproduces_the_frozen_nonce_step() {
    let coefficients = MlDsa65::L * talus_core::params::N;
    for s in [
        Scenario {
            lanes: coefficients,
            seed: 2,
            cheat: "none",
        },
        Scenario {
            lanes: 2,
            seed: 7,
            cheat: "none",
        },
    ] {
        let frozen = run_frozen(s, 5, 3);
        let library = run_library(s, 5, 3, NonceRounds::NETWORKED_RUN, NO_FAULTS);
        assert!(
            frozen.iter().all(|o| o.detection.is_none()),
            "frozen honest run accepts"
        );
        assert_same(&frozen, &library, &format!("{} lanes", s.lanes));
        if s.lanes == coefficients {
            // The golden's nq_bits_deal_bytes=368768 is these payload bytes plus 24 bytes of
            // mesh framing per message (4 messages): 4 * (8 + 1280 * 18 * 4) + 4 * 24.
            assert!(
                frozen[0]
                    .stages
                    .contains(&"nq_bits_deal_bytes=368672".to_string()),
                "{:?}",
                frozen[0].stages
            );
        }
    }
}

#[test]
fn a_changed_round_layout_is_caught() {
    let s = Scenario {
        lanes: 2,
        seed: 7,
        cheat: "none",
    };
    let frozen = run_frozen(s, 5, 3);
    let mut rounds = NonceRounds::NETWORKED_RUN;
    rounds.residues += 1;
    let library = run_library(s, 5, 3, rounds, NO_FAULTS);
    let caught = std::panic::catch_unwind(|| assert_same(&frozen, &library, "mutated rounds"));
    assert!(
        caught.is_err(),
        "a changed round number must make the comparison fail"
    );
}

#[test]
fn another_committee_accepts_and_pools_the_sum() {
    let (n, t) = (7, 4);
    let s = Scenario {
        lanes: 16,
        seed: 3,
        cheat: "none",
    };
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let runs = run_library(s, n, t, NonceRounds::NETWORKED_RUN, NO_FAULTS);
    for (outcome, _) in &runs {
        assert_eq!(outcome.detection, None, "({n},{t}) honest run accepts");
    }
    let dealt: Vec<&DealtNonce> = runs.iter().map(|(_, d)| d).collect();
    for c in [0, 1, 700, params.coefficients - 1] {
        let points: Vec<(u64, u64)> = (1..=t as u64)
            .map(|x| (x, u64::from(dealt[x as usize - 1].pooled[c])))
            .collect();
        let sum = dealt.iter().map(|d| d.contribution[c]).sum::<u64>() % Q;
        assert_eq!(interpolate_at_zero(&points), sum, "coefficient {c}");
        for d in &dealt {
            let g = d.contribution[c];
            let centred = if g > Q / 2 {
                g as i64 - Q as i64
            } else {
                g as i64
            };
            assert!(centred > -(params.bound as i64) && centred <= params.bound as i64);
        }
    }
}

/// Lagrange interpolation at 0 over F_q.
fn interpolate_at_zero(points: &[(u64, u64)]) -> u64 {
    let pow = |mut b: u64, mut e: u64| {
        let mut r = 1;
        while e > 0 {
            if e & 1 == 1 {
                r = r * b % Q;
            }
            b = b * b % Q;
            e >>= 1;
        }
        r
    };
    let mut acc = 0;
    for (i, &(xi, yi)) in points.iter().enumerate() {
        let (mut num, mut den) = (1, 1);
        for (j, &(xj, _)) in points.iter().enumerate() {
            if i != j {
                num = num * xj % Q;
                den = den * ((xj + Q - xi) % Q) % Q;
            }
        }
        acc = (acc + yi * num % Q * pow(den, Q - 2)) % Q;
    }
    acc
}

// ---- faults ----

#[cfg(feature = "fault-injection")]
mod faults {
    use super::*;
    use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};

    /// The library injector for the frozen switch `cheat` (the same edits as
    /// `networked_party`'s `NonceFaults`), for the committee (5, 3).
    struct Cheat {
        name: &'static str,
        lanes: Vec<usize>,
        bound: u64,
        width: usize,
    }

    impl Cheat {
        fn new(name: &'static str, lanes: usize) -> Self {
            let params = NonceParams::for_level::<MlDsa65>(5).expect("params");
            let lanes = check_lanes(lanes, params.coefficients).expect("lanes");
            Self {
                name,
                lanes,
                bound: params.bound,
                width: params.sigma_width(),
            }
        }
    }

    impl FaultInjector for Cheat {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let cen = |v: i64| -> u64 { ((v % Q as i64 + Q as i64) % Q as i64) as u64 };
            let (l0, l1, b, w) = (self.lanes[0], self.lanes[1], self.bound as i64, self.width);
            match (point, party, self.name, target) {
                (FaultPoint::NonceContribution, 5, "n_lo", FaultTarget::Field(v)) => {
                    v[l0] = cen(-b)
                }
                (FaultPoint::NonceContribution, 5, "n_hi", FaultTarget::Field(v)) => {
                    v[l0] = cen(b + 1)
                }
                (FaultPoint::NonceContribution, 5, "n_wrap", FaultTarget::Field(v)) => {
                    v[l0] = Q.div_ceil(2);
                    v[l1] = Q - 1;
                }
                (FaultPoint::NonceContribution, 4, "n_cancel", FaultTarget::Field(v)) => {
                    v[l0] = cen(b + 1000)
                }
                (FaultPoint::NonceContribution, 5, "n_cancel", FaultTarget::Field(v)) => {
                    v[l0] = cen(-b - 999)
                }
                (FaultPoint::NonceShares, 5, "n_badshare", FaultTarget::Field(s)) => {
                    s[l0 * 5] = (s[l0 * 5] + 1) % Q
                }
                (FaultPoint::NonceShares, 4 | 5, "n_cancelpoly", FaultTarget::Field(s)) => {
                    for p in 0..5 {
                        let x = (p + 1) as u64;
                        let e = 777 * x % Q * x % Q * x % Q;
                        let i = l0 * 5 + p;
                        s[i] = if party == 4 {
                            (s[i] + e) % Q
                        } else {
                            (s[i] + Q - e) % Q
                        };
                    }
                }
                (FaultPoint::NonceBits, 5, "n_maskmis", FaultTarget::Field(bits)) => bits[0] ^= 1,
                (FaultPoint::NonceBits, 5, "n_qbit2", FaultTarget::Field(bits)) => {
                    bits[w + 3] = 2;
                    bits[w + 4] = 0;
                }
                (FaultPoint::NonceBits, 5, "n_qbitm1", FaultTarget::Field(bits)) => {
                    bits[w] = Q - 1;
                    bits[w + 1] = 1;
                }
                _ => {}
            }
        }
    }

    #[test]
    fn cheats_are_detected_as_in_the_frozen_code() {
        let names = [
            "n_lo",
            "n_hi",
            "n_wrap",
            "n_badshare",
            "n_cancel",
            "n_cancelpoly",
            "n_maskmis",
            "n_qbit2",
            "n_qbitm1",
        ];
        for name in names {
            let s = Scenario {
                lanes: 4,
                seed: 2,
                cheat: name,
            };
            let frozen = run_frozen(s, 5, 3);
            let injector = Cheat::new(name, s.lanes);
            let library = run_library(s, 5, 3, NonceRounds::NETWORKED_RUN, &injector);
            assert!(
                frozen.iter().all(|o| o.detection.is_some()),
                "{name}: the frozen check detects it"
            );
            assert_same(&frozen, &library, name);
        }
    }
}

//! Equivalence of `talus_mpc::protocol::allocator` with the frozen harness's allocator, its
//! refill rule, its fresh F_q fallback and the sizing of the main bank.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_allocator/mod.rs`, seven
//!   blocks) occurs verbatim in `src/bin/e2e_v651_tags.rs`.
//! * `the_drift_check_catches_a_mutation`: the check above fails when one character of the
//!   frozen source or of the copy is changed in memory (so a drifted copy cannot pass).
//! * `library_sizing_matches_the_frozen_sizing`: over the nonce checks (`nq`, `masked`, `dp`),
//!   with and without full-field masks and reserve bits, at the measured shape and at small
//!   ones, the library's `MainBank::plan` gives the frozen counts of GF(2^8) triples, daBits and
//!   F_q triples, the frozen reserve, bucket parameters and circuit sizes.
//! * `library_allocator_matches_the_frozen_allocator`: for every `--alloc-cheat` value, with and
//!   without full-field masks, the same banks in both: the twelve local controls, then a script
//!   of allocations (planned slices, replays, shortages, another point, the previous attempt, an
//!   absent bank, the reserve bank, a refill bank, the seal and an allocation after it) give the
//!   same material or the same refusal text, the same summary and the same log.
//! * `library_refill_matches_the_frozen_refill`: the refill bank of a mask round asks for the
//!   same batches (sizes, bucket parameters, first rounds, context strings) and returns their
//!   material in the same order.
//! * `library_fallback_matches_the_frozen_fallback`: the masks' F_q requests (planned, from the
//!   reserve, past the reserve twice, after the fallback) give the same counts and the same
//!   fresh-bank arguments (size, first round, context), and leave the same summary and log. The
//!   library side runs between five in-process parties, since its fallback generates a real
//!   bank; the frozen side, whose allocator is a process global, runs once for party 1.
//!
//! The material itself and the run's output are compared byte for byte by the harness golden
//! (`harness_golden.rs`), whose result line carries the allocator's summary, controls and sizes.
//!
//! To check the drift detection by hand: change one character inside a `BEGIN`/`END` block of
//! `tests/frozen_allocator/mod.rs` and run this test; `frozen_copy_is_verbatim` fails, and
//! reverting the change makes it pass again.

#![allow(dead_code)]

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_allocator;

use std::future::Future;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa65, MlDsaLevel};
use talus_core::params::N;
use talus_core::sharing::PartyId;
use talus_mpc::protocol::allocator::fixtures::{self, Fixture};
use talus_mpc::protocol::allocator::refill::{self, FqRequest, RefillRequest, REFILL_GF_TRIPLES};
use talus_mpc::protocol::allocator::sizing::{MainBank, NonceCheck, SizingInput};
use talus_mpc::protocol::allocator::{controls, AllocError, Allocator, Bank, Caller};
use talus_mpc::protocol::bank::params::{BucketParams, REFILL_DABITS};
use talus_mpc::protocol::bank::{BitCheck, Encoding};
use talus_mpc::protocol::nonce::NonceParams;
use talus_mpc::protocol::Ctx;
use talus_mpc::transport::{InProcessNetwork, InProcessTransport};

use frozen_allocator::{Cli, GenOut};

/// Round timeout of the in-process network.
const ROUND_TIMEOUT: Duration = Duration::from_secs(120);
/// The committee of the networked run.
const N_PARTIES: usize = 5;
const THRESHOLD: usize = 3;
/// The entry and attempt of the scripts.
const ENTRY: u64 = 2;
const ATTEMPT: u64 = 1;
const CURRENT: Caller = Caller {
    entry: ENTRY,
    attempt: ATTEMPT,
};
/// The party whose view the scripts compare.
const ME: u8 = 3;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_allocator/mod.rs");
/// The blocks of the copy and the fewest lines each must have.
const BLOCKS: [(usize, usize); 7] = [(1, 70), (2, 15), (3, 20), (4, 2), (5, 10), (6, 24), (7, 2)];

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
    let in_allocator = "\"allocator: point {point} != own point {}\"";
    assert_eq!(source.matches(in_allocator).count(), 1, "mutation target");
    let mutated_source = source.replace(
        in_allocator,
        "\"allocator: point {point} != own point {} \"",
    );
    assert_eq!(drifted_blocks(&mutated_source, &copy), vec![1]);
    let in_cheats = "al.me = (me % 5) + 1;";
    assert_eq!(copy.matches(in_cheats).count(), 1, "mutation target");
    let mutated_copy = copy.replace(in_cheats, "al.me = (me % 5) + 2;");
    assert_eq!(drifted_blocks(&source, &mutated_copy), vec![6]);
}

// ---- running futures and committees ----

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

// ---- sizing ----

struct SizingCase {
    k: usize,
    kn: usize,
    ncheck: &'static str,
    qmask: bool,
    qres: usize,
}

fn sizing_cases() -> Vec<SizingCase> {
    let full = (MlDsa65::K * N, MlDsa65::L * N);
    let mut cases = Vec::new();
    for (k, kn) in [full, (16, 32), (1, 2), (2, 7)] {
        for ncheck in ["nq", "masked", "dp"] {
            for (qmask, qres) in [(false, 0), (true, 0), (true, 64), (true, 3)] {
                if qmask && ncheck != "nq" {
                    continue; // the run refuses --qmask without --ncheck nq
                }
                cases.push(SizingCase {
                    k,
                    kn,
                    ncheck,
                    qmask,
                    qres,
                });
            }
        }
    }
    cases
}

/// What the frozen sizing gives: (qsz, q_res_n, n_da, n_gf, n_qx, bitp).
type FrozenSizing = (
    (usize, usize),
    usize,
    usize,
    usize,
    usize,
    Option<(usize, usize)>,
);

fn frozen_sizing(case: &SizingCase) -> FrozenSizing {
    let cli = Cli {
        qmask: case.qmask,
        qres: case.qres,
        kn: case.kn,
        ncheck: case.ncheck.into(),
        alloc_cheat: "none".into(),
    };
    let (gamma2, beta) = (u64::from(MlDsa65::GAMMA2), u64::from(MlDsa65::BETA));
    block_on(frozen_allocator::sizing(
        &cli, N_PARTIES, case.k, gamma2, beta,
    ))
    .expect("frozen sizing")
}

fn library_sizing(case: &SizingCase) -> MainBank {
    let nonce = NonceParams::for_level::<MlDsa65>(N_PARTIES).expect("nonce params");
    let nonce_check = if case.ncheck == "nq" {
        NonceCheck::FieldRange
    } else {
        NonceCheck::TestVariant
    };
    let input = SizingInput {
        coordinates: case.k,
        checked_lanes: case.kn,
        committee_size: N_PARTIES,
        threshold: THRESHOLD,
        nonce: &nonce,
        nonce_check,
        full_field_masks: case.qmask,
        reserve_bits: case.qres,
        gamma2: u64::from(MlDsa65::GAMMA2),
        beta: u64::from(MlDsa65::BETA),
    };
    MainBank::plan(&input).expect("library sizing")
}

/// The frozen bucket parameters `(bucket size, audited)`, or `None` for the default rule.
fn frozen_buckets(bitp: Option<(usize, usize)>, dabits: usize) -> BucketParams {
    match bitp {
        Some((bucket_size, audited)) => BucketParams {
            bucket_size,
            audited,
        },
        None => BucketParams::default_for(dabits),
    }
}

#[test]
fn library_sizing_matches_the_frozen_sizing() {
    for case in sizing_cases() {
        let (qsz, q_res_n, n_da, n_gf, n_qx, bitp) = frozen_sizing(&case);
        let plan = library_sizing(&case);
        let label = format!(
            "k={} kn={} ncheck={} qmask={} qres={}",
            case.k, case.kn, case.ncheck, case.qmask, case.qres
        );
        assert_eq!(
            (plan.gf_triples, plan.dabits, plan.fq_triples),
            (n_gf, n_da, n_qx),
            "{label}"
        );
        assert_eq!(plan.reserve_fq_triples, q_res_n, "{label}");
        assert_eq!(
            (plan.range_products_per_word, plan.products_per_lane),
            qsz,
            "{label}"
        );
        assert_eq!(plan.buckets, frozen_buckets(bitp, n_da), "{label}");
    }
}

// ---- allocation ----

/// The material of the main bank for a sizing (the frozen `GenOut` and the library banks).
fn material(n_gf: usize, n_da: usize, n_qx: usize) -> GenOut {
    let gf = (0..n_gf).map(|i| (i as u8, (i >> 8) as u8, 7)).collect();
    let da = (0..n_da).map(|i| ((i % 2) as u8, i as u32)).collect();
    let q = (0..n_qx).map(|i| (i as u32, 3, 4)).collect();
    GenOut {
        gf,
        da,
        q,
        note: String::new(),
    }
}

/// The library allocator as `networked_party` builds it.
fn library_setup(
    cheat: &str,
    go: GenOut,
    qmask: bool,
    reserve: usize,
    n_gf: usize,
    n_qx: usize,
) -> (Allocator, controls::Controls) {
    let mut planned = go.q;
    let reserve_triples = planned.split_off(planned.len() - reserve);
    let mut banks = vec![Bank::new(go.gf, go.da).with_fq(planned)];
    if qmask {
        banks.push(Bank::new(vec![], vec![]).with_fq(reserve_triples));
    }
    let mut al = Allocator::new(ME, CURRENT, banks);
    if qmask {
        al = al.with_reserve_bank(1);
    }
    let result = controls::run(&mut al, n_gf, n_qx);
    if let Some(fixture) = Fixture::from_switch(cheat, n_gf, ME, ATTEMPT, N_PARTIES) {
        fixtures::apply(&mut al, &fixture);
    }
    (al, result)
}

fn control_flags(c: &controls::Controls) -> [bool; 12] {
    [
        c.phase_replay,
        c.shortage,
        c.wrong_point,
        c.reuse,
        c.late_write,
        c.stale_attempt,
        c.wrong_entry,
        c.absent_bank,
        c.q_replay,
        c.q_shortage,
        c.q_ctx,
        c.q_point,
    ]
}

/// One step of the allocation script: (kind, caller, bank, phase, point, count).
type Step = (Kind, Caller, usize, &'static str, u8, usize);

#[derive(Clone, Copy, Debug)]
enum Kind {
    Gf,
    Dabits,
    Fq,
}

fn script() -> Vec<Step> {
    let previous = Caller {
        entry: ENTRY,
        attempt: ATTEMPT - 1,
    };
    let other_entry = Caller {
        entry: ENTRY ^ 1,
        attempt: ATTEMPT,
    };
    vec![
        (Kind::Gf, CURRENT, 0, "dp_range_w0", ME, 54),
        (Kind::Gf, CURRENT, 0, "dp_range_w0", ME, 1),
        (Kind::Dabits, CURRENT, 0, "nlink_link", ME, 90),
        (Kind::Fq, CURRENT, 0, "nq_bitness", ME, 40),
        (Kind::Fq, CURRENT, 0, "nq_range", ME, 1 << 30),
        (Kind::Gf, CURRENT, 0, "dmask_range_r0_c0", ME, 69),
        (Kind::Dabits, CURRENT, 0, "qbridge", ME % 5 + 1, 4),
        (Kind::Gf, previous, 0, "late", ME, 1),
        (Kind::Fq, other_entry, 0, "other", ME, 1),
        (Kind::Gf, CURRENT, 7, "absent", ME, 1),
        (Kind::Fq, CURRENT, 1, "mbit_src_r1", ME, 5),
        (Kind::Fq, CURRENT, 1, "mbit_sq_r1", ME, 1 << 20),
        (Kind::Dabits, CURRENT, 0, "qbridge2", ME, 3),
        (Kind::Fq, CURRENT, 0, "qconv", ME, 7),
        (Kind::Gf, CURRENT, 0, "", ME, 0),
    ]
}

/// What a step gave: the material (as text) or the refusal text.
fn frozen_step(al: &mut frozen_allocator::Frozen, (kind, c, b, p, pt, n): Step) -> String {
    let result = match kind {
        Kind::Gf => al
            .gf(c.entry, c.attempt, b, p, pt, n)
            .map(|v| format!("{v:?}")),
        Kind::Dabits => al
            .dabits(c.entry, c.attempt, b, p, pt, n)
            .map(|v| format!("{v:?}")),
        Kind::Fq => al
            .fq(c.entry, c.attempt, b, p, pt, n)
            .map(|v| format!("{v:?}")),
    };
    result.unwrap_or_else(|e| format!("Err({e})"))
}

fn library_step(al: &mut Allocator, (kind, c, b, p, pt, n): Step) -> String {
    let result = match kind {
        Kind::Gf => al.gf_triples(c, b, p, pt, n).map(|v| format!("{v:?}")),
        Kind::Dabits => al.dabits(c, b, p, pt, n).map(|v| format!("{v:?}")),
        Kind::Fq => al.fq_triples(c, b, p, pt, n).map(|v| format!("{v:?}")),
    };
    result.unwrap_or_else(|e: AllocError| format!("Err({e})"))
}

#[test]
fn library_allocator_matches_the_frozen_allocator() {
    for qmask in [false, true] {
        let case = SizingCase {
            k: 4,
            kn: 2,
            ncheck: "nq",
            qmask,
            qres: if qmask { 3 } else { 0 },
        };
        let (_, q_res_n, n_da, n_gf, n_qx, _) = frozen_sizing(&case);
        // give the measured configuration (no GF(2^8) triples) some GF material for the script
        let n_gf = if qmask { 200 } else { n_gf };
        for cheat in Fixture::SWITCHES {
            let label = format!("qmask={qmask} cheat={cheat}");
            let cli = Cli {
                qmask,
                qres: case.qres,
                kn: case.kn,
                ncheck: "nq".into(),
                alloc_cheat: cheat.into(),
            };
            let go = material(n_gf, n_da, n_qx);
            let (mut frozen, frozen_controls) =
                frozen_allocator::setup(&cli, go, q_res_n, ME, ENTRY, ATTEMPT, n_gf, n_qx)
                    .expect("frozen setup");
            let (mut library, library_controls) = library_setup(
                cheat,
                material(n_gf, n_da, n_qx),
                qmask,
                q_res_n,
                n_gf,
                n_qx,
            );
            assert_eq!(control_flags(&library_controls), frozen_controls, "{label}");
            for (i, step) in script().into_iter().enumerate() {
                assert_eq!(
                    library_step(&mut library, step),
                    frozen_step(&mut frozen, step),
                    "{label} step {i}"
                );
            }
            assert_eq!(library.summary(), frozen.summary(), "{label}");
            assert_eq!(library.log(), frozen.log().as_slice(), "{label}");
        }
    }
}

// ---- refill ----

#[test]
fn library_refill_matches_the_frozen_refill() {
    let chunk = 4 << 20;
    let refill_buckets = BucketParams::refill(THRESHOLD).expect("refill buckets");
    for (round, pending) in [(1u64, 1usize), (2, 3), (7, 2)] {
        frozen_allocator::GEN_CALLS.lock().unwrap().clear();
        let (gf, da, _) = block_on(frozen_allocator::refill(
            ENTRY, ATTEMPT, round, pending, chunk,
        ))
        .expect("frozen refill");
        let calls = frozen_allocator::GEN_CALLS.lock().unwrap().clone();
        assert_eq!(calls.len(), pending);
        for (slot, call) in calls.iter().enumerate() {
            let expected = (
                REFILL_GF_TRIPLES,
                REFILL_DABITS,
                refill::refill_first_round(round, slot),
                chunk,
                "none".to_string(),
                refill::refill_context(CURRENT, round, slot),
                Some((refill_buckets.bucket_size, refill_buckets.audited)),
                0,
            );
            assert_eq!(call, &expected, "round {round} slot {slot}");
        }
        assert_eq!(
            (gf.len(), da.len()),
            (pending * REFILL_GF_TRIPLES, pending * REFILL_DABITS)
        );
    }
}

/// The library's refill bank of round 1 with two pending coordinates, between five parties:
/// each batch's sizes, first round and context, and the bank's sizes.
#[test]
fn library_refill_asks_for_the_frozen_batches() {
    let results = run_committee(N_PARTIES, |id, end| async move {
        let ctx = Ctx::new(
            &end,
            THRESHOLD,
            talus_mpc::protocol::committee::Level::MlDsa65,
        )
        .expect("ctx");
        let request = RefillRequest {
            caller: CURRENT,
            round: 1,
            pending: 2,
            check: BitCheck::PerWitness,
            encoding: Encoding::Test,
            chunk_bytes: 4 << 20,
        };
        let rng_for = |first_round: u64| ChaCha20Rng::seed_from_u64(first_round ^ u64::from(id));
        let mut batches = Vec::new();
        let on_batch = |_: &_, r: &talus_mpc::protocol::bank::BankRequest<'_>| {
            batches.push((
                r.gf_triples,
                r.dabits,
                r.fq_triples,
                r.first_round,
                r.context.to_string(),
                r.buckets,
            ));
        };
        let (gf, da) = refill::refill_bank(ctx, &request, rng_for, on_batch)
            .await
            .expect("refill");
        (gf.len(), da.len(), batches)
    });
    for (gf, da, batches) in results {
        assert_eq!((gf, da), (2 * REFILL_GF_TRIPLES, 2 * REFILL_DABITS));
        for (slot, batch) in batches.iter().enumerate() {
            let expected = (
                REFILL_GF_TRIPLES,
                REFILL_DABITS,
                0,
                refill::refill_first_round(1, slot),
                refill::refill_context(CURRENT, 1, slot),
                BucketParams::refill(THRESHOLD).expect("refill buckets"),
            );
            assert_eq!(batch, &expected);
        }
    }
}

// ---- the fresh F_q fallback, refill banks and the seal ----

/// The masks' requests: (phase, count, from the reserve). The fourth and fifth run past the
/// reserve and generate fresh banks.
const FQ_REQUESTS: [(&str, usize, bool); 6] = [
    ("mbit_src_r0", 10, false),
    ("mbit_src_r1", 4, true),
    ("mbit_sq_r1", 3, true),
    ("qmask_range_r1", 500, true),
    ("mbit_src_r2", 2000, true),
    ("mbit_sq_r2", 0, true),
];
/// The main bank's planned F_q triples and the reserve of the scenario.
const PLANNED_FQ: usize = 12;
const RESERVE_FQ: usize = 8;

fn planned_fq() -> Vec<(u32, u32, u32)> {
    (0..PLANNED_FQ).map(|i| (i as u32, 1, 1)).collect()
}

fn reserve_fq() -> Vec<(u32, u32, u32)> {
    (0..RESERVE_FQ).map(|i| (100 + i as u32, 1, 1)).collect()
}

/// What the scenario reports: per request the count taken (or the refusal), then the results
/// of adding refill banks 4 and 6, of the seal with the previous attempt and with the current
/// one, of an allocation, a refill bank and a reserve request after the seal.
#[derive(Debug, PartialEq, Eq)]
struct Scenario {
    taken: Vec<Result<usize, String>>,
    after: Vec<Result<String, String>>,
    summary: String,
    log: Vec<String>,
}

fn frozen_scenario() -> (Scenario, Vec<frozen_allocator::QBankCall>) {
    let me = 1u8;
    frozen_allocator::install(me, ENTRY, ATTEMPT, planned_fq(), reserve_fq());
    let mut taken = Vec::new();
    for (phase, count, reserve) in FQ_REQUESTS {
        let (r, _) = block_on(frozen_allocator::take(me, phase, count, reserve));
        taken.push(r.map(|v| v.len()));
    }
    let ok = |r: Result<(), String>| r.map(|()| String::from("Ok"));
    let after = vec![
        ok(frozen_allocator::add_bank(4, vec![(1, 1, 1)], vec![(1, 1)])),
        ok(frozen_allocator::add_bank(6, vec![], vec![])),
        frozen_allocator::seal(ENTRY, ATTEMPT - 1),
        frozen_allocator::seal(ENTRY, ATTEMPT),
        frozen_allocator::gf("post_seal_probe", me, 1).map(|v| format!("{v:?}")),
        ok(frozen_allocator::add_bank(5, vec![], vec![])),
        block_on(frozen_allocator::take(me, "late_reserve", 1, true))
            .0
            .map(|v| format!("{v:?}")),
    ];
    let (summary, log) = frozen_allocator::installed();
    let calls = frozen_allocator::QBANK_CALLS.lock().unwrap().clone();
    (
        Scenario {
            taken,
            after,
            summary,
            log,
        },
        calls,
    )
}

/// The library's scenario at party `id` of a five-party committee; the fresh banks' (size,
/// first round, context).
async fn library_scenario(
    id: PartyId,
    end: InProcessTransport,
) -> (Scenario, Vec<(usize, u64, String)>) {
    let ctx = Ctx::new(
        &end,
        THRESHOLD,
        talus_mpc::protocol::committee::Level::MlDsa65,
    )
    .expect("ctx");
    let point = id as u8;
    let banks = vec![
        Bank::new(vec![], vec![]).with_fq(planned_fq()),
        Bank::new(vec![], vec![]).with_fq(reserve_fq()),
    ];
    let allocator = Mutex::new(Allocator::new(point, CURRENT, banks).with_reserve_bank(1));
    let mut taken = Vec::new();
    let mut fresh = Vec::new();
    for (phase, count, from_reserve) in FQ_REQUESTS {
        let request = FqRequest {
            caller: CURRENT,
            phase,
            point,
            count,
            from_reserve,
        };
        let rng_for = |first_round: u64| ChaCha20Rng::seed_from_u64(first_round ^ u64::from(id));
        let result =
            refill::take_fq_triples(&allocator, ctx, Encoding::Test, &request, rng_for).await;
        let result = result.map(|(triples, bank)| {
            if let Some(b) = bank {
                fresh.push((
                    b.count,
                    refill::fresh_first_round(b.index),
                    refill::fresh_context(CURRENT, b.index),
                ));
            }
            triples.len()
        });
        taken.push(result.map_err(|e| e.to_string()));
    }
    let late = FqRequest {
        caller: CURRENT,
        phase: "late_reserve",
        point,
        count: 1,
        from_reserve: true,
    };
    let mut al = allocator.lock().unwrap().clone();
    let text = |r: Result<String, AllocError>| r.map_err(|e| e.to_string());
    let mut after = vec![
        text(
            al.add_refill_bank(4, vec![(1, 1, 1)], vec![(1, 1)])
                .map(|()| "Ok".into()),
        ),
        text(al.add_refill_bank(6, vec![], vec![]).map(|()| "Ok".into())),
        text(al.seal(Caller {
            entry: ENTRY,
            attempt: ATTEMPT - 1,
        })),
        text(al.seal(CURRENT)),
        text(
            al.gf_triples(CURRENT, 0, "post_seal_probe", point, 1)
                .map(|v| format!("{v:?}")),
        ),
        text(al.add_refill_bank(5, vec![], vec![]).map(|()| "Ok".into())),
    ];
    let sealed = Mutex::new(al);
    let rng_for = |first_round: u64| ChaCha20Rng::seed_from_u64(first_round);
    let late_result = refill::take_fq_triples(&sealed, ctx, Encoding::Test, &late, rng_for).await;
    after.push(
        late_result
            .map(|(v, _)| format!("{v:?}"))
            .map_err(|e| e.to_string()),
    );
    let al = sealed.into_inner().unwrap();
    (
        Scenario {
            taken,
            after,
            summary: al.summary(),
            log: al.log().to_vec(),
        },
        fresh,
    )
}

#[test]
fn library_fallback_matches_the_frozen_fallback() {
    let (frozen, frozen_calls) = frozen_scenario();
    let results = run_committee(N_PARTIES, library_scenario);
    let (library, fresh) = results.into_iter().next().expect("party 1");
    assert_eq!(frozen_calls.len(), 2, "two fresh banks");
    assert_eq!(library, frozen);
    assert_eq!(fresh, frozen_calls);
}

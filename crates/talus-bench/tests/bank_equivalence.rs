//! Equivalence of `talus_mpc::protocol::bank` with the frozen harness's bank generation.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_bank/mod.rs`) occurs
//!   verbatim in `src/bin/e2e_v651_tags.rs`, and the library's GF(2^240) tables equal the
//!   frozen tables (`v584/consts.rs`) line by line.
//! * `library_reproduces_the_frozen_generator`: at (n, T) = (5, 3), the frozen `gen_bank` and
//!   `q_bank` and the library's `generate` and `fresh_fq_triples` run between five in-process
//!   parties with the same per-party seeds, in several configurations (each bit-check mode,
//!   both hash encodings, GF(2^8) triples on and off, default and explicit bucket parameters,
//!   several frames per chunked flight). Per party, the test compares every payload sent (round,
//!   recipient, bytes), the declared send groups, the output shares (GF(2^8) triples, daBits,
//!   F_q triples), the result-line text without its timings, and the hash-evaluation counts.
//! * `other_committees_generate_valid_material`: at (7, 4) and (3, 2), where the frozen code
//!   does not run, the library's outputs are valid triples and daBits (internal consistency
//!   only; the parameters are not re-derived for these committees).
//! * With the `fault-injection` feature, `faults_are_detected_as_in_the_frozen_generator`: the
//!   frozen fault switches (`dup`, `trunc`, `badd`, `zsplit`) and the library's injectors for
//!   the same faults end the run at the same parties with the same detection text.

// The frozen helpers include one the generator does not call (`e4_counts`).
#![allow(dead_code)]
// The included frozen copy (frozen_bank/helpers.rs) is never linted.
#![allow(clippy::manual_div_ceil)]

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_bank;

use std::collections::BTreeMap;
use std::future::Future;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

// `rand::SeedableRng` and `rand_chacha::ChaCha20Rng` come with the frozen helpers below.
use talus_bench::bank_note::{bank_note, fresh_note};
use talus_core::sharing::PartyId;
use talus_mpc::protocol::bank::{
    fresh_fq_triples, generate, Bank, BankRequest, BitCheck, BucketParams, Encoding, FreshTriples,
    HashCounts,
};
use talus_mpc::protocol::{Ctx, ProtocolError};
use talus_mpc::transport::{
    InProcessNetwork, InProcessTransport, Round, Transport, TransportError,
};

// The frozen generator calls the profile helpers as `crate::...`: they live at this root.
include!("frozen_bank/helpers.rs");
use frozen_bank::shim::{Party, Sent};

/// Committee of the frozen code.
const N: usize = 5;
const T: usize = 3;
/// Round timeout of the in-process network (a party whose peers aborted stops waiting).
const ROUND_TIMEOUT: Duration = Duration::from_secs(10);
/// The frozen generator's seed rule: `0x590 ^ ((index + 1) << 24) ^ round0` (`gen_bank`) and
/// `0x618 ^ ...` (`q_bank`).
const GEN_SEED: u64 = 0x590;
const FRESH_SEED: u64 = 0x618;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_bank/mod.rs");
const FROZEN_HELPERS: &str = include_str!("frozen_bank/helpers.rs");
const FROZEN_TABLES: &str = include_str!("../src/bin/v584/consts.rs");
const LIBRARY_TABLES: &str = include_str!("../../talus-mpc/src/protocol/bank/tower.rs");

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

#[test]
fn frozen_copy_is_verbatim() {
    let source = lf(FROZEN_SOURCE);
    let copy = lf(FROZEN_COPY) + &lf(FROZEN_HELPERS);
    for i in 1..=3 {
        let block = frozen_block(&copy, i);
        assert!(
            block.lines().count() > 50,
            "block {i} is too short to be the code"
        );
        assert!(
            source.contains(&block),
            "frozen block {i} differs from e2e_v651_tags.rs"
        );
    }
    let frozen_tables = lf(FROZEN_TABLES);
    let library_tables = lf(LIBRARY_TABLES);
    for name in ["F_LOW", "MU", "TP", "PT"] {
        let prefix = format!("pub const {name}:");
        let frozen = frozen_tables
            .lines()
            .find(|l| l.starts_with(&prefix))
            .expect("frozen table");
        let library = library_tables
            .lines()
            .find(|l| l.starts_with(&prefix))
            .expect("library table");
        assert_eq!(frozen, library, "table {name}");
    }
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

/// A transport that records every payload sent and every declared flight.
struct Recorder {
    end: InProcessTransport,
    sent: Mutex<Vec<Sent>>,
    groups: Mutex<Vec<(u64, u64)>>,
}

impl Recorder {
    fn new(end: InProcessTransport) -> Self {
        Self {
            end,
            sent: Mutex::new(Vec::new()),
            groups: Mutex::new(Vec::new()),
        }
    }

    fn into_record(self) -> (Vec<Sent>, Vec<(u64, u64)>) {
        (
            self.sent.into_inner().unwrap(),
            self.groups.into_inner().unwrap(),
        )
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

    async fn declare_flight(&self, first: Round, last: Round) {
        self.groups.lock().unwrap().push((first, last));
    }
}

// ---- scenarios ----

/// One configuration of the generator, in the frozen generator's terms.
#[derive(Clone)]
struct Scenario {
    name: &'static str,
    gf_triples: usize,
    dabits: usize,
    fq_triples: usize,
    /// `None`: the frozen default (g = 15, O = 3M/2).
    buckets: Option<(usize, usize)>,
    check: BitCheck,
    paper: bool,
    chunk_bytes: usize,
    context: &'static str,
    first_round: u64,
}

impl Scenario {
    fn request(&self) -> BankRequest<'static> {
        let buckets = match self.buckets {
            Some((bucket_size, audited)) => BucketParams {
                bucket_size,
                audited,
            },
            None => BucketParams::default_for(self.dabits),
        };
        BankRequest {
            gf_triples: self.gf_triples,
            dabits: self.dabits,
            fq_triples: self.fq_triples,
            buckets,
            check: self.check,
            encoding: if self.paper {
                Encoding::Paper
            } else {
                Encoding::Test
            },
            context: self.context,
            first_round: self.first_round,
            chunk_bytes: self.chunk_bytes,
        }
    }

    fn seed(&self, id: PartyId) -> u64 {
        GEN_SEED ^ (u64::from(id) << 24) ^ self.first_round
    }
}

fn scenarios() -> Vec<Scenario> {
    let base = Scenario {
        name: "aggregate, test encoding, GF triples",
        gf_triples: 11,
        dabits: 12,
        fq_triples: 9,
        buckets: Some((5, 18)),
        check: BitCheck::Aggregate,
        paper: false,
        chunk_bytes: 128,
        context: "entry=2|attempt=0|bank=b0|role=main",
        first_round: 8_000_000_000_000,
    };
    vec![
        base.clone(),
        Scenario {
            name: "per-witness, default buckets, no GF triples",
            gf_triples: 0,
            buckets: None,
            check: BitCheck::PerWitness,
            ..base.clone()
        },
        Scenario {
            name: "both checks",
            check: BitCheck::Both,
            chunk_bytes: 4 << 20,
            ..base.clone()
        },
        Scenario {
            name: "aggregate, paper encoding",
            paper: true,
            ..base.clone()
        },
        Scenario {
            name: "per-witness, paper encoding",
            paper: true,
            check: BitCheck::PerWitness,
            gf_triples: 3,
            ..base
        },
    ]
}

/// What one party's run produced, in comparable form.
#[derive(Debug, PartialEq)]
#[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
struct Outcome {
    result: Result<
        (
            Vec<(u8, u8, u8)>,
            Vec<(u8, u32)>,
            Vec<(u32, u32, u32)>,
            String,
        ),
        String,
    >,
    sent: Vec<Sent>,
    groups: Vec<(u64, u64)>,
    hash_counts: HashCounts,
}

/// The note without its timings (`/<ms>ms/` of each stage and `aggregate_ms=<ms>,`).
fn without_timings(note: &str) -> String {
    note.split(' ')
        .map(|field| {
            let field = match (field.find("B/"), field.find("ms/")) {
                (Some(b), Some(m)) if b < m => format!("{}B/{}", &field[..b], &field[m + 3..]),
                _ => field.to_string(),
            };
            match (field.find("aggregate_ms="), field.find(",q_ok")) {
                (Some(a), Some(q)) => format!("{}{}", &field[..a], &field[q + 1..]),
                _ => field,
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn sorted(mut sent: Vec<Sent>) -> Vec<Sent> {
    sent.sort_by_key(|(round, to, _)| (*round, *to));
    sent
}

/// The frozen counters, read.
fn frozen_counts() -> HashCounts {
    HashCounts {
        context: E4Q_CTX.load(Ordering::SeqCst),
        commitments: E4Q_COM.load(Ordering::SeqCst),
        expansions: E4Q_EXP.load(Ordering::SeqCst),
        permutation_reevaluations: E4Q_PERM_REEVAL.load(Ordering::SeqCst),
        valid_digests: E4Q_VALID.load(Ordering::SeqCst),
    }
}

fn counts_delta(after: HashCounts, before: HashCounts) -> HashCounts {
    HashCounts {
        context: after.context - before.context,
        commitments: after.commitments - before.commitments,
        expansions: after.expansions - before.expansions,
        permutation_reevaluations: after.permutation_reevaluations
            - before.permutation_reevaluations,
        valid_digests: after.valid_digests - before.valid_digests,
    }
}

/// Serialises the tests that set the frozen code's process-wide switches.
static SWITCHES: Mutex<()> = Mutex::new(());

fn switches() -> MutexGuard<'static, ()> {
    SWITCHES.lock().unwrap_or_else(|p| p.into_inner())
}

/// Run the frozen `gen_bank` at every party; the hash counts are the total over all parties.
fn run_frozen(s: &Scenario, chunk_cheat: &str, bit_fault: &str) -> (Vec<Outcome>, HashCounts) {
    frozen_bank::gen::init();
    E4_OS.store(s.paper, Ordering::SeqCst);
    *frozen_bank::BITCHECK_MODE.lock().unwrap() =
        (s.check.name().to_string(), bit_fault.to_string());
    let before = frozen_counts();
    let outcomes = run_committee(N, |id, end| async move {
        let party = Party::new(end);
        let bitp = s.buckets;
        let result = frozen_bank::gen::gen_bank(
            &party,
            id as usize - 1,
            s.gf_triples,
            s.dabits,
            s.first_round,
            s.chunk_bytes,
            chunk_cheat,
            s.context,
            bitp,
            s.fq_triples,
        )
        .await
        .map(|g| (g.gf, g.da, g.q, without_timings(&g.note)))
        .map_err(|e| e.to_string());
        let (sent, groups) = party.into_record();
        Outcome {
            result,
            sent: sorted(sent),
            groups,
            hash_counts: HashCounts::default(),
        }
    });
    let total = counts_delta(frozen_counts(), before);
    (outcomes, total)
}

/// Run the library's `generate` at every party of an (n, t) committee.
fn run_library(s: &Scenario, n: usize, t: usize, faults: &Faults) -> Vec<(Outcome, Option<Bank>)> {
    let request = s.request();
    run_committee(n, |id, end| {
        let request = request.clone();
        async move {
            let rec = Recorder::new(end);
            let mut rng = ChaCha20Rng::seed_from_u64(s.seed(id));
            let result = match Ctx::unvalidated(&rec, t) {
                Ok(ctx) => generate(with_faults(ctx, faults), &mut rng, &request).await,
                Err(e) => Err(e),
            };
            let (sent, groups) = rec.into_record();
            let (comparable, bank, counts) = match result {
                Ok(bank) => {
                    let note = without_timings(&bank_note(&bank.report, &request));
                    let shares = (
                        bank.gf_triples.clone(),
                        bank.dabits.clone(),
                        bank.fq_triples.clone(),
                        note,
                    );
                    let counts = bank.report.hash_counts;
                    (Ok(shares), Some(bank), counts)
                }
                Err(e) => (Err(e.to_string()), None, HashCounts::default()),
            };
            (
                Outcome {
                    result: comparable,
                    sent: sorted(sent),
                    groups,
                    hash_counts: counts,
                },
                bank,
            )
        }
    })
}

/// The sum of the hash counts of all parties.
fn total_counts(outcomes: &[Outcome]) -> HashCounts {
    outcomes
        .iter()
        .fold(HashCounts::default(), |acc, o| HashCounts {
            context: acc.context + o.hash_counts.context,
            commitments: acc.commitments + o.hash_counts.commitments,
            expansions: acc.expansions + o.hash_counts.expansions,
            permutation_reevaluations: acc.permutation_reevaluations
                + o.hash_counts.permutation_reevaluations,
            valid_digests: acc.valid_digests + o.hash_counts.valid_digests,
        })
}

#[cfg(not(feature = "fault-injection"))]
type Faults = ();
#[cfg(not(feature = "fault-injection"))]
fn with_faults<'a>(ctx: Ctx<'a, Recorder>, _faults: &'a Faults) -> Ctx<'a, Recorder> {
    ctx
}
#[cfg(feature = "fault-injection")]
type Faults = dyn talus_mpc::testing::FaultInjector + Sync;
#[cfg(feature = "fault-injection")]
fn with_faults<'a>(ctx: Ctx<'a, Recorder>, faults: &'a Faults) -> Ctx<'a, Recorder> {
    ctx.with_faults(faults)
}

#[cfg(not(feature = "fault-injection"))]
const NO_FAULTS: &Faults = &();
#[cfg(feature = "fault-injection")]
const NO_FAULTS: &Faults = &talus_mpc::testing::NoFaults;

#[test]
fn library_reproduces_the_frozen_generator() {
    let _guard = switches();
    for s in scenarios() {
        let (frozen, frozen_total) = run_frozen(&s, "none", "none");
        let library: Vec<Outcome> = run_library(&s, N, T, NO_FAULTS)
            .into_iter()
            .map(|(o, _)| o)
            .collect();
        for (i, (f, l)) in frozen.iter().zip(&library).enumerate() {
            let party = i + 1;
            assert!(
                f.result.is_ok(),
                "[{}] frozen party {party}: {:?}",
                s.name,
                f.result.as_ref().err()
            );
            assert_eq!(
                f.sent.len(),
                l.sent.len(),
                "[{}] party {party}: number of payloads",
                s.name
            );
            for (a, b) in f.sent.iter().zip(&l.sent) {
                assert_eq!(
                    a, b,
                    "[{}] party {party}: payload of round {} to {}",
                    s.name, a.0, a.1
                );
            }
            assert_eq!(
                f.groups, l.groups,
                "[{}] party {party}: send groups",
                s.name
            );
            assert_eq!(
                f.result, l.result,
                "[{}] party {party}: shares and note",
                s.name
            );
        }
        assert_eq!(
            frozen_total,
            total_counts(&library),
            "[{}] hash counts",
            s.name
        );
        assert_eq!(
            frozen_total.valid_digests > 0,
            s.paper,
            "[{}] the encoding ran",
            s.name
        );
        assert!(
            frozen
                .iter()
                .all(|f| f.sent.len() > 20 && !f.groups.is_empty()),
            "[{}] too few messages",
            s.name
        );
    }
}

#[test]
fn library_reproduces_the_frozen_fresh_triples() {
    let _guard = switches();
    for paper in [false, true] {
        frozen_bank::gen::init();
        E4_OS.store(paper, Ordering::SeqCst);
        let (count, round0, context) = (
            23usize,
            8_300_000_000_000u64,
            "entry=2|attempt=0|bank=qfresh0|role=fallback",
        );
        let frozen = run_committee(N, |id, end| async move {
            let party = Party::new(end);
            let r = frozen_bank::gen::q_bank(&party, id as usize - 1, count, round0, context)
                .await
                .map_err(|e| e.to_string());
            (r, sorted(party.into_record().0))
        });
        let encoding = if paper {
            Encoding::Paper
        } else {
            Encoding::Test
        };
        let library = run_committee(N, |id, end| async move {
            let rec = Recorder::new(end);
            let mut rng = ChaCha20Rng::seed_from_u64(FRESH_SEED ^ (u64::from(id) << 24) ^ round0);
            let ctx =
                Ctx::new(&rec, T, talus_mpc::protocol::committee::Level::MlDsa65).expect("context");
            let r: Result<FreshTriples, ProtocolError> =
                fresh_fq_triples(ctx, &mut rng, count, context, encoding, round0).await;
            let r = r
                .map(|f| (f.triples.clone(), fresh_note(count, f.instances, f.flights)))
                .map_err(|e| e.to_string());
            (r, sorted(rec.into_record().0))
        });
        for (i, ((fr, fs), (lr, ls))) in frozen.iter().zip(&library).enumerate() {
            assert_eq!(
                fs,
                ls,
                "fresh triples (paper={paper}), party {}: payloads",
                i + 1
            );
            assert_eq!(
                fr,
                lr,
                "fresh triples (paper={paper}), party {}: triples and note",
                i + 1
            );
        }
    }
}

// ---- other committees: internal consistency only ----

/// Lagrange reconstruction at 0 over F_q from all `shares` (party i + 1 at index i), checking
/// that every share lies on the polynomial through the first `t`.
fn open_fq(shares: &[u32], t: usize) -> u32 {
    let q = u64::from(talus_core::params::Q);
    let pow = |mut b: u64, mut e: u64| {
        let mut r = 1u64;
        while e > 0 {
            if e & 1 == 1 {
                r = r * b % q;
            }
            b = b * b % q;
            e >>= 1;
        }
        r
    };
    let at = |x: u64| -> u64 {
        let mut acc = 0u64;
        for i in 1..=t as u64 {
            let (mut num, mut den) = (1u64, 1u64);
            for j in 1..=t as u64 {
                if i != j {
                    num = num * ((x + q - j) % q) % q;
                    den = den * ((i + q - j) % q) % q;
                }
            }
            acc = (acc + u64::from(shares[i as usize - 1]) * (num * pow(den, q - 2) % q)) % q;
        }
        acc
    };
    for x in t + 1..=shares.len() {
        assert_eq!(
            at(x as u64),
            u64::from(shares[x - 1]),
            "share {x} off the polynomial"
        );
    }
    at(0) as u32
}

/// GF(2^8) (AES polynomial) product.
fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    while b != 0 {
        if b & 1 == 1 {
            p ^= a;
        }
        let carry = a & 0x80 != 0;
        a <<= 1;
        if carry {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

/// Lagrange reconstruction at 0 over GF(2^8), with the same consistency check.
fn open_gf(shares: &[u8], t: usize) -> u8 {
    let inv = |a: u8| (1..=255u8).find(|&b| gf_mul(a, b) == 1).expect("non-zero");
    let at = |x: u8| -> u8 {
        let mut acc = 0u8;
        for i in 1..=t as u8 {
            let (mut num, mut den) = (1u8, 1u8);
            for j in 1..=t as u8 {
                if i != j {
                    num = gf_mul(num, x ^ j);
                    den = gf_mul(den, i ^ j);
                }
            }
            acc ^= gf_mul(shares[i as usize - 1], gf_mul(num, inv(den)));
        }
        acc
    };
    for x in t + 1..=shares.len() {
        assert_eq!(at(x as u8), shares[x - 1], "share {x} off the polynomial");
    }
    at(0)
}

fn check_valid(banks: &[Bank], t: usize, what: &str) {
    let q = u64::from(talus_core::params::Q);
    for j in 0..banks[0].fq_triples.len() {
        let part = |f: fn(&(u32, u32, u32)) -> u32| {
            open_fq(
                &banks
                    .iter()
                    .map(|b| f(&b.fq_triples[j]))
                    .collect::<Vec<_>>(),
                t,
            )
        };
        let (a, b, c) = (part(|x| x.0), part(|x| x.1), part(|x| x.2));
        assert_eq!(
            u64::from(a) * u64::from(b) % q,
            u64::from(c),
            "{what}: F_q triple {j}"
        );
    }
    for j in 0..banks[0].gf_triples.len() {
        let part = |f: fn(&(u8, u8, u8)) -> u8| {
            open_gf(
                &banks
                    .iter()
                    .map(|b| f(&b.gf_triples[j]))
                    .collect::<Vec<_>>(),
                t,
            )
        };
        assert_eq!(
            gf_mul(part(|x| x.0), part(|x| x.1)),
            part(|x| x.2),
            "{what}: GF triple {j}"
        );
    }
    let mut ones = 0;
    for j in 0..banks[0].dabits.len() {
        let g = open_gf(&banks.iter().map(|b| b.dabits[j].0).collect::<Vec<_>>(), t);
        let a = open_fq(&banks.iter().map(|b| b.dabits[j].1).collect::<Vec<_>>(), t);
        assert!(
            a <= 1 && u32::from(g) == a,
            "{what}: daBit {j} is F_q {a}, GF {g}"
        );
        ones += a;
    }
    assert!(
        ones > 0 && (ones as usize) < banks[0].dabits.len(),
        "{what}: the daBits are not constant"
    );
}

#[test]
fn other_committees_generate_valid_material() {
    for (n, t) in [(7, 4), (3, 2)] {
        for s in &scenarios()[..4] {
            let what = format!("({n},{t}) {}", s.name);
            let runs = run_library(s, n, t, NO_FAULTS);
            let banks: Vec<Bank> = runs
                .into_iter()
                .map(|(o, b)| b.unwrap_or_else(|| panic!("{what}: {:?}", o.result.err())))
                .collect();
            for b in &banks {
                assert_eq!(b.gf_triples.len(), s.gf_triples, "{what}");
                assert_eq!(b.dabits.len(), s.dabits, "{what}");
                assert_eq!(b.fq_triples.len(), s.fq_triples, "{what}");
                assert_eq!(
                    b.report.xor_triples_used,
                    (t - 1) * s.dabits,
                    "{what}: one XOR batch per extra supplier"
                );
            }
            check_valid(&banks, t, &what);
        }
    }
}

// ---- faults ----

#[cfg(feature = "fault-injection")]
mod faults {
    use super::*;
    use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};

    /// The library injectors for the frozen switches.
    pub enum Switch {
        Dup,
        Trunc,
        Badd,
        Zsplit,
    }

    impl FaultInjector for Switch {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            match (self, point, party, target) {
                (
                    Switch::Dup,
                    FaultPoint::Chunk,
                    1,
                    FaultTarget::Chunks {
                        flight: "dabit|claims",
                        frames,
                        ..
                    },
                ) => {
                    if frames.len() > 1 {
                        frames[1].offset = 0;
                        frames[1].data = frames[0].data.clone();
                    }
                }
                (
                    Switch::Trunc,
                    FaultPoint::Chunk,
                    1,
                    FaultTarget::Chunks {
                        flight: "dabit|claims",
                        frames,
                        ..
                    },
                ) => {
                    if let Some(last) = frames.last_mut() {
                        last.data.pop();
                    }
                }
                (Switch::Badd, FaultPoint::AggregateCheck, 1, FaultTarget::Bytes(d)) => d[0] ^= 1,
                (
                    Switch::Zsplit,
                    FaultPoint::AggregateCheck,
                    5,
                    FaultTarget::Message { to: 1, payload },
                ) => {
                    let q = talus_core::params::Q;
                    let v = u32::from_le_bytes(payload[..4].try_into().unwrap());
                    payload[..4].copy_from_slice(&((v + 1) % q).to_le_bytes());
                }
                _ => {}
            }
        }
    }

    /// The detection text both generators must show, per party (`None`: the party fails
    /// without a fixed text, e.g. on a closed or silent link).
    fn expectations(switch: &Switch) -> [Option<&'static str>; 5] {
        let trunc = Some("assembled");
        match switch {
            Switch::Dup => [
                None,
                Some("offset 0 != expected 128 (duplicate or gap)"),
                Some("offset 0 != expected 128"),
                Some("offset 0 != expected 128"),
                Some("offset 0 != expected 128"),
            ],
            Switch::Trunc => [None, trunc, trunc, trunc, trunc],
            Switch::Badd => [Some("aggregate residual check failed (q false, gf false)"); 5],
            Switch::Zsplit => [
                Some("aggregate residual check failed (q false, gf true)"),
                Some("bit bank not usable: None"),
                Some("bit bank not usable: None"),
                Some("bit bank not usable: None"),
                Some("bit bank not usable: None"),
            ],
        }
    }

    #[test]
    fn faults_are_detected_as_in_the_frozen_generator() {
        let _guard = switches();
        let s = &scenarios()[0];
        let cases = [
            (Switch::Dup, "dup", "none"),
            (Switch::Trunc, "trunc", "none"),
            (Switch::Badd, "none", "badd"),
            (Switch::Zsplit, "none", "zsplit"),
        ];
        for (switch, chunk_cheat, bit_fault) in cases {
            let (frozen, _) = run_frozen(s, chunk_cheat, bit_fault);
            let library = run_library(s, N, T, &switch);
            for (i, expect) in expectations(&switch).iter().enumerate() {
                let f = frozen[i].result.as_ref().err().unwrap_or_else(|| {
                    panic!(
                        "frozen party {} accepted under {chunk_cheat}/{bit_fault}",
                        i + 1
                    )
                });
                let l = library[i].0.result.as_ref().err().unwrap_or_else(|| {
                    panic!(
                        "library party {} accepted under {chunk_cheat}/{bit_fault}",
                        i + 1
                    )
                });
                if let Some(text) = expect {
                    assert!(f.contains(text), "frozen party {}: {f}", i + 1);
                    assert!(l.contains(text), "library party {}: {l}", i + 1);
                }
            }
        }
    }
}

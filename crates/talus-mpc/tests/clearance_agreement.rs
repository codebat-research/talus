//! Diagnostic: the opened clearance accept bit against the FIPS 204 check in the clear.
//!
//! For every attempt this runs every member's preprocessing on the library path
//! (`preprocessing::MemberSteps`, as `local::sign` does, without the online rounds) at a
//! T-of-(2T-1) committee under a TEST seed, and records through `TestHooks` each member's nonce
//! contribution and its shares of the decomposition and of the per-lane pass bits. It then
//! computes in the clear:
//!
//! - the nonce `y` (the sum of the contributions) and `W = A y`;
//! - FIPS 204 `Decompose(W)`, and the check `|r0| < gamma2 - beta` per coefficient
//!   (`talus_core::bcc`), whose AND is the expected accept bit;
//!
//! and compares, lane by lane, the reconstructed shares of `W mod alpha`, `w1` and the pass bit
//! with the plain values, and the opened accept bit of every member with the plain AND. Any
//! difference fails the test.
//!
//! A second test, `the_plaintext_acceptance_of_the_protocol_nonce`, runs no MPC: it draws the
//! nonce as the protocol does (`protocol::nonce::sample_contribution`, `n` members) and counts how
//! often the plain check accepts, either from one generator or, with
//! `TALUS_CLEARANCE_STREAMS=1`, from the very streams the preprocessing of attempts
//! `TALUS_CLEARANCE_FIRST..` draws its contributions from (so it gives the clearance outcome of
//! those attempts without running them; `TALUS_CLEARANCE_TRIALS` of them).
//!
//! Slow (one full preprocessing per attempt; about 9 s at (9, 5)), so ignored by default:
//!
//! ```text
//! TALUS_CLEARANCE_T=5 TALUS_CLEARANCE_FIRST=0 TALUS_CLEARANCE_ATTEMPTS=40 \
//!   cargo test --release -p talus-mpc --test clearance_agreement -- --ignored --nocapture
//! ```
//!
//! `TALUS_CLEARANCE_SEED` (default 1) is the TEST seed of the key and of the attempts.
//!
//! `TALUS_CLEARANCE_LEVEL` (44, 65 or 87; default 65) is the parameter set. ML-DSA-44 and
//! ML-DSA-87 are not validated (`protocol::committee`), so they run only with the TEST-ONLY
//! feature `unvalidated-params` (`--features unvalidated-params`), through
//! `local::unvalidated::keygen` and `Ctx::unvalidated`: a functional check of the code there.

use std::future::Future;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::Duration;

use talus_core::bcc::{bcc_holds, decompose_vec};
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::sharing::PartyId;
use talus_mpc::attempt::AttemptSteps;
use talus_mpc::local::{self, Committee};
use talus_mpc::preprocessing::{MemberSteps, Randomness, TestHooks};
use talus_mpc::protocol::allocator::Caller;
use talus_mpc::protocol::committee::Level;
use talus_mpc::protocol::decompose::Decomposition;
use talus_mpc::protocol::lanes::Wire;
use talus_mpc::protocol::nonce::DealtNonce;
use talus_mpc::protocol::Ctx;
use talus_mpc::transport::{InProcessNetwork, InProcessTransport};

/// Stack of each member's thread, as in `local`.
const MEMBER_STACK_BYTES: usize = 64 << 20;
/// Round timeout of the in-process network, as in `local`.
const ROUND_TIMEOUT: Duration = Duration::from_secs(600);

/// What one member's test hooks saw.
#[derive(Default)]
struct Capture {
    contribution: Mutex<Option<Vec<u64>>>,
    /// Per wire, this member's share per lane: the low bits, then the high bits.
    low: Mutex<Vec<Vec<u64>>>,
    high: Mutex<Vec<Vec<u64>>>,
    pass: Mutex<Vec<u64>>,
}

impl TestHooks for Capture {
    fn nonce_dealt(&self, dealt: &DealtNonce) {
        *self.contribution.lock().unwrap() = Some(dealt.contribution.clone());
    }

    fn cleared(&self, decomposition: &Decomposition, pass: &Wire) {
        let shares = |word: &[Wire]| word.iter().map(|w| w.values().to_vec()).collect();
        *self.low.lock().unwrap() = shares(&decomposition.low);
        *self.high.lock().unwrap() = shares(&decomposition.high);
        *self.pass.lock().unwrap() = pass.values().to_vec();
    }
}

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut future = std::pin::pin!(future);
    loop {
        if let Poll::Ready(value) = future.as_mut().poll(&mut cx) {
            return value;
        }
        std::thread::park();
    }
}

fn pow_mod(mut base: u64, mut exp: u64) -> u64 {
    let q = Q as u64;
    let mut acc = 1;
    base %= q;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc * base % q;
        }
        base = base * base % q;
        exp >>= 1;
    }
    acc
}

/// Lagrange coefficients at 0 for the evaluation points `points`.
fn lagrange(points: &[u64]) -> Vec<u64> {
    let q = Q as u64;
    points
        .iter()
        .map(|&i| {
            let (mut num, mut den) = (1, 1);
            for &j in points {
                if i != j {
                    num = num * j % q;
                    den = den * ((j + q - i) % q) % q;
                }
            }
            num * pow_mod(den, q - 2) % q
        })
        .collect()
}

/// The value of `shares` (index `p - 1` for party `p`) from the parties `points`.
fn open(shares: &[u64], points: &[u64], coefficients: &[u64]) -> u64 {
    let q = Q as u64;
    points.iter().zip(coefficients).fold(0, |acc, (&p, &c)| {
        (acc + shares[p as usize - 1] % q * c) % q
    })
}

/// The value of a little-endian bit word whose bits are already opened.
fn word_value(bits: &[u64]) -> u64 {
    bits.iter()
        .enumerate()
        .fold(0, |acc, (i, &b)| acc | (b << i))
}

/// The results of one attempt.
struct AttemptResult {
    mpc_accept: Vec<bool>,
    plain_accept: bool,
    failing_coefficients: usize,
    low_mismatch: usize,
    high_mismatch: usize,
    pass_mismatch: usize,
    not_a_bit: usize,
    second_quorum_mismatch: usize,
}

/// The key of `committee` at the level `L`: the validated path at ML-DSA-65, the TEST-ONLY
/// unvalidated path at the other levels.
fn level_keygen<L: MlDsaLevel>(committee: Committee, seed: u64) -> local::Key<L> {
    if Level::of::<L>() == Ok(Level::MlDsa65) {
        return local::keygen::<L>(committee, Randomness::Seeded(seed)).expect("keygen");
    }
    unvalidated_keygen::<L>(committee, seed)
}

#[cfg(feature = "unvalidated-params")]
fn unvalidated_keygen<L: MlDsaLevel>(committee: Committee, seed: u64) -> local::Key<L> {
    local::unvalidated::keygen::<L>(committee, Randomness::Seeded(seed)).expect("keygen")
}

#[cfg(not(feature = "unvalidated-params"))]
fn unvalidated_keygen<L: MlDsaLevel>(_: Committee, _: u64) -> local::Key<L> {
    panic!("ML-DSA-44 and ML-DSA-87 run only with --features unvalidated-params (TEST-ONLY)")
}

/// The context of a member at the level `L`: `Ctx::new` at ML-DSA-65, `Ctx::unvalidated` at the
/// other levels (TEST-ONLY).
fn level_ctx<L: MlDsaLevel>(end: &InProcessTransport, t: usize) -> Ctx<'_, InProcessTransport> {
    if Level::of::<L>() == Ok(Level::MlDsa65) {
        return Ctx::new(end, t, Level::MlDsa65).unwrap();
    }
    unvalidated_ctx(end, t)
}

#[cfg(feature = "unvalidated-params")]
fn unvalidated_ctx(end: &InProcessTransport, t: usize) -> Ctx<'_, InProcessTransport> {
    Ctx::unvalidated(end, t).unwrap()
}

#[cfg(not(feature = "unvalidated-params"))]
fn unvalidated_ctx(_: &InProcessTransport, _: usize) -> Ctx<'_, InProcessTransport> {
    panic!("ML-DSA-44 and ML-DSA-87 run only with --features unvalidated-params (TEST-ONLY)")
}

fn run_attempt<L: MlDsaLevel + Send + Sync>(
    key: &local::Key<L>,
    seed: u64,
    number: u64,
) -> AttemptResult
where
    local::Key<L>: Sync,
    talus_core::types::ThresholdPublicKey<L>: Sync,
{
    let n = key.committee.parties;
    let t = key.committee.threshold;
    let caller = Caller {
        entry: 0,
        attempt: number,
    };
    let randomness = Randomness::Seeded(seed);
    let captures: Vec<Capture> = (0..n).map(|_| Capture::default()).collect();
    let network = InProcessNetwork::new(n).with_round_timeout(ROUND_TIMEOUT);
    let accepts: Vec<bool> = std::thread::scope(|scope| {
        let handles: Vec<_> = (1..=n as PartyId)
            .map(|id| {
                let end = network.endpoint(id);
                let capture = &captures[id as usize - 1];
                let public_key = &key.public_key;
                let member = move || {
                    block_on(async {
                        let ctx = level_ctx::<L>(&end, t);
                        let mut steps = MemberSteps::new(ctx, public_key, caller, randomness)
                            .unwrap()
                            .with_test_hooks(capture);
                        let prepared = AttemptSteps::<L>::preprocess(&mut steps)
                            .await
                            .expect("preprocessing")
                            .expect("a prepared attempt");
                        prepared.accept()
                    })
                };
                std::thread::Builder::new()
                    .stack_size(MEMBER_STACK_BYTES)
                    .spawn_scoped(scope, member)
                    .expect("member thread")
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    compare(key, &captures, accepts, t)
}

/// `W = A y` in the clear from the members' contributions.
fn plain_w<L: MlDsaLevel>(key: &local::Key<L>, captures: &[Capture]) -> <L as MlDsaLevel>::S2Vec {
    let q = Q as u64;
    let mut y = L::s1_zero();
    for capture in captures {
        let contribution = capture.contribution.lock().unwrap();
        let contribution = contribution.as_ref().expect("a contribution");
        for (c, &value) in contribution.iter().enumerate() {
            let coeff = &mut y.poly_mut(c / N).coeffs[c % N];
            *coeff = ((u64::from(*coeff) + value) % q) as u32;
        }
    }
    let a = L::expand_a(&key.public_key.rho);
    L::mat_vec_mul(&a, &y)
}

fn compare<L: MlDsaLevel>(
    key: &local::Key<L>,
    captures: &[Capture],
    mpc_accept: Vec<bool>,
    t: usize,
) -> AttemptResult {
    let n = captures.len();
    let alpha = 2 * L::GAMMA2 as u64;
    let w = plain_w(key, captures);
    let (w1, r0) = decompose_vec::<L>(&w);
    let plain_accept = bcc_holds::<L>(&r0);
    let lanes = talus_mpc::protocol::masked_opening::commitment_lanes::<L>(L::K * N).unwrap();
    let first: Vec<u64> = (1..=t as u64).collect();
    let last: Vec<u64> = ((n - t + 1) as u64..=n as u64).collect();
    let (c_first, c_last) = (lagrange(&first), lagrange(&last));
    let low: Vec<Vec<Vec<u64>>> = captures
        .iter()
        .map(|c| c.low.lock().unwrap().clone())
        .collect();
    let high: Vec<Vec<Vec<u64>>> = captures
        .iter()
        .map(|c| c.high.lock().unwrap().clone())
        .collect();
    let pass: Vec<Vec<u64>> = captures
        .iter()
        .map(|c| c.pass.lock().unwrap().clone())
        .collect();
    let mut result = AttemptResult {
        mpc_accept,
        plain_accept,
        failing_coefficients: 0,
        low_mismatch: 0,
        high_mismatch: 0,
        pass_mismatch: 0,
        not_a_bit: 0,
        second_quorum_mismatch: 0,
    };
    let opened_word = |word: &[Vec<Vec<u64>>], lane: usize, coeffs: &[u64], points: &[u64]| {
        let wires = word[0].len();
        (0..wires)
            .map(|i| {
                let shares: Vec<u64> = (0..n).map(|p| word[p][i][lane]).collect();
                open(&shares, points, coeffs)
            })
            .collect::<Vec<u64>>()
    };
    for (lane, &c) in lanes.iter().enumerate() {
        let value = u64::from(w.poly(c / N).coeffs[c % N]);
        let r0c = r0.poly(c / N).coeffs[c % N];
        let r0_signed = if r0c > Q / 2 {
            r0c as i64 - Q as i64
        } else {
            r0c as i64
        };
        let plain_pass = r0_signed.unsigned_abs() < L::BCC_BOUND as u64;
        if !plain_pass {
            result.failing_coefficients += 1;
        }
        let low_bits = opened_word(&low, lane, &c_first, &first);
        let high_bits = opened_word(&high, lane, &c_first, &first);
        if low_bits.iter().chain(&high_bits).any(|&b| b > 1) {
            result.not_a_bit += 1;
        }
        if word_value(&low_bits) != value % alpha {
            result.low_mismatch += 1;
        }
        if word_value(&high_bits) != u64::from(w1.poly(c / N).coeffs[c % N]) {
            result.high_mismatch += 1;
        }
        let pass_shares: Vec<u64> = (0..n).map(|p| pass[p][lane]).collect();
        let opened_pass = open(&pass_shares, &first, &c_first);
        if opened_pass > 1 {
            result.not_a_bit += 1;
        }
        if (opened_pass == 1) != plain_pass {
            result.pass_mismatch += 1;
        }
        if open(&pass_shares, &last, &c_last) != opened_pass {
            result.second_quorum_mismatch += 1;
        }
    }
    result
}

fn env_or(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .map(|v| v.parse().expect(name))
        .unwrap_or(default)
}

/// The acceptance of the plaintext check for the nonce distribution the protocol samples: per
/// trial, `n` contributions drawn as `protocol::nonce::sample_contribution` draws them, `y` their
/// sum, `W = A y` for the key of `TALUS_CLEARANCE_SEED`, and `bcc_holds`. No MPC; it tells
/// whether `W` is as uniform as the closed form assumes at this committee size.
/// Runs `test` at the level of `TALUS_CLEARANCE_LEVEL` (44, 65 or 87; default 65).
macro_rules! at_level {
    ($test:ident) => {
        match env_or("TALUS_CLEARANCE_LEVEL", 65) {
            44 => $test::<MlDsa44>("ML-DSA-44"),
            65 => $test::<MlDsa65>("ML-DSA-65"),
            87 => $test::<MlDsa87>("ML-DSA-87"),
            other => panic!("TALUS_CLEARANCE_LEVEL={other}: 44, 65 or 87"),
        }
    };
}

#[test]
#[ignore]
fn the_plaintext_acceptance_of_the_protocol_nonce() {
    at_level!(plaintext_acceptance);
}

fn plaintext_acceptance<L: MlDsaLevel>(name: &str) {
    use rand::SeedableRng;
    use talus_mpc::protocol::nonce::{sample_contribution, NonceParams};
    let t = env_or("TALUS_CLEARANCE_T", 2) as usize;
    let trials = env_or("TALUS_CLEARANCE_TRIALS", 20_000);
    let seed = env_or("TALUS_CLEARANCE_SEED", 1);
    let n = 2 * t - 1;
    let committee = Committee {
        parties: n,
        threshold: t,
    };
    let key = level_keygen::<L>(committee, seed);
    let a = L::expand_a(&key.public_key.rho);
    let params = NonceParams::for_level::<L>(n).expect("nonce parameters");
    // TALUS_CLEARANCE_STREAMS=1: trial `i` draws member `p`'s contribution from the stream the
    // preprocessing of attempt `first + i` uses (`Randomness::Seeded(seed)`, `Stream::Nonce`), so
    // the trials are the nonces of those attempts; otherwise from one generator.
    let streams = env_or("TALUS_CLEARANCE_STREAMS", 0) == 1;
    let first = env_or("TALUS_CLEARANCE_FIRST", 0);
    let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(seed ^ 0x5eed_c1ea);
    let q = Q as u64;
    let (mut accepted, mut failing) = (0u64, 0u64);
    for trial in 0..trials {
        let mut y = L::s1_zero();
        for party in 1..=n as u32 {
            let caller = Caller {
                entry: 0,
                attempt: first + trial,
            };
            let mut stream = Randomness::Seeded(seed).rng(
                caller,
                party,
                talus_mpc::preprocessing::Stream::Nonce,
                0,
            );
            let source: &mut rand_chacha::ChaCha20Rng =
                if streams { &mut stream } else { &mut rng };
            let contribution = sample_contribution(&params, source);
            for (c, &value) in contribution.iter().enumerate() {
                let coeff = &mut y.poly_mut(c / N).coeffs[c % N];
                *coeff = ((u64::from(*coeff) + value) % q) as u32;
            }
        }
        let (_, r0) = decompose_vec::<L>(&L::mat_vec_mul(&a, &y));
        accepted += u64::from(bcc_holds::<L>(&r0));
        for i in 0..L::K {
            for &c in &r0.poly(i).coeffs {
                let signed = if c > Q / 2 {
                    c as i64 - Q as i64
                } else {
                    c as i64
                };
                failing += u64::from(signed.unsigned_abs() >= L::BCC_BOUND as u64);
            }
        }
    }
    println!(
        "PLAINTEXT-MODEL level={name} t={t} n={n} seed={seed} streams={streams} first={first} bound={} \
         trials={trials} accepted={accepted} rate={:.4} failing_per_trial={:.4}",
        params.bound,
        accepted as f64 / trials as f64,
        failing as f64 / trials as f64
    );
}

#[test]
#[ignore]
fn the_accept_bit_agrees_with_the_plaintext_clearance() {
    at_level!(accept_bit_agreement);
}

fn accept_bit_agreement<L: MlDsaLevel + Send + Sync>(name: &str)
where
    local::Key<L>: Sync,
    talus_core::types::ThresholdPublicKey<L>: Sync,
{
    let t = env_or("TALUS_CLEARANCE_T", 2) as usize;
    let first = env_or("TALUS_CLEARANCE_FIRST", 0);
    let attempts = env_or("TALUS_CLEARANCE_ATTEMPTS", 2);
    let seed = env_or("TALUS_CLEARANCE_SEED", 1);
    let committee = Committee {
        parties: 2 * t - 1,
        threshold: t,
    };
    let key = level_keygen::<L>(committee, seed);
    let (mut accepted, mut plain_accepted, mut bad) = (0, 0, 0);
    for number in first..first + attempts {
        let started = std::time::Instant::now();
        let r = run_attempt(&key, seed, number);
        let agree = r.mpc_accept.iter().all(|&a| a == r.plain_accept);
        let lane_errors = r.low_mismatch
            + r.high_mismatch
            + r.pass_mismatch
            + r.not_a_bit
            + r.second_quorum_mismatch;
        accepted += usize::from(r.mpc_accept[0]);
        plain_accepted += usize::from(r.plain_accept);
        if !agree || lane_errors != 0 {
            bad += 1;
        }
        println!(
            "CLEARANCE level={name} t={t} n={} seed={seed} attempt={number} mpc_accept={} plain_accept={} \
             failing_coefficients={} low_mismatch={} high_mismatch={} pass_mismatch={} \
             not_a_bit={} second_quorum_mismatch={} members_agree={} {:.1}s",
            2 * t - 1,
            u8::from(r.mpc_accept[0]),
            u8::from(r.plain_accept),
            r.failing_coefficients,
            r.low_mismatch,
            r.high_mismatch,
            r.pass_mismatch,
            r.not_a_bit,
            r.second_quorum_mismatch,
            r.mpc_accept.iter().all(|&a| a == r.mpc_accept[0]),
            started.elapsed().as_secs_f64(),
        );
    }
    println!(
        "CLEARANCE-SUMMARY level={name} t={t} seed={seed} first={first} attempts={attempts} \
         mpc_accepted={accepted} plain_accepted={plain_accepted} attempts_with_a_difference={bad}"
    );
    assert_eq!(
        bad, 0,
        "the accept bit differs from the plaintext clearance"
    );
}

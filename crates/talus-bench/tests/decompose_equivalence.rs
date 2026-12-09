//! Equivalence of the library's decomposition and clearance (`talus_mpc::protocol::{decompose,
//! clearance}`) with the frozen harness's conversion circuit (`qe::Eng::{convert, bcc_f,
//! and_lanes}` in `e2e_v651_tags.rs`), and of both with FIPS 204.
//!
//! * `frozen_copy_is_verbatim`: the frozen code this test runs (`frozen_conversion/mod.rs`) is
//!   a byte-for-byte copy of the frozen file's blocks.
//! * `clear_circuits_agree_wire_by_wire`: on the same inputs, the frozen engine and the library
//!   circuit, both evaluated in the clear, produce the same wires (public/shared tag and value
//!   of every lane) and the same product, triple and round counts, and the frozen engine's
//!   lane-AND equals the AND of the library's clearance bits.
//! * `committees_reproduce_the_frozen_outputs`: the library runs between the parties of
//!   (n, T) = (5, 3), (3, 2) and (7, 4) over the in-process transport; the reconstructed `w1`,
//!   `W mod alpha`, clearance bits and the opened accept bit equal the frozen engine's clear
//!   outputs and a plaintext FIPS 204 `Decompose` (`talus_core::mldsa::decompose`), and every
//!   party uses the frozen engine's round and triple counts.
//!
//! That the library sends the same bytes as the frozen harness on the mesh is checked
//! end to end by the golden test of the `networked_party` binary (`harness_golden.rs`).

// A verbatim copy of frozen code: never formatted (scripts/fmt.sh) or linted.
#[rustfmt::skip]
#[allow(clippy::all)]
mod frozen_conversion;

use std::future::Future;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use talus_core::level::{MlDsa65, MlDsaLevel};
use talus_core::sharing::PartyId;
use talus_mpc::protocol::checked_open::Triple;
use talus_mpc::protocol::clearance::{
    accept_bit, lane_pass, products_per_lane, tree_triples, Accept, RoundPlan,
};
use talus_mpc::protocol::decompose::{
    convert, public_word, shared_word, HIGH_BITS, LOW_BITS, WORD_BITS,
};
use talus_mpc::protocol::lanes::{run_ready, BeaverMultiplier, ClearMultiplier, LaneCircuit, Wire};
use talus_mpc::protocol::{Ctx, ProtocolError};
use talus_mpc::transport::{InProcessNetwork, InProcessTransport};

use frozen_conversion::{Eng, W, WI};

const Q: u64 = talus_core::params::Q as u64;
const GAMMA2: u64 = MlDsa65::GAMMA2 as u64;
const BETA: u64 = MlDsa65::BETA as u64;
const ALPHA: u64 = 2 * GAMMA2;
/// Threshold the frozen engine is built with in clear mode; unused there.
const FROZEN_CLEAR_THRESHOLD: usize = 3;
/// Seed of the random coefficients and masks.
const SEED: u64 = 0x618;
/// Random coefficients added to the boundary values.
const RANDOM_VALUES: usize = 200;

// ---- the frozen copy ----

const FROZEN_SOURCE: &str = include_str!("../src/bin/e2e_v651_tags.rs");
const FROZEN_COPY: &str = include_str!("frozen_conversion/mod.rs");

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
    let copy = lf(FROZEN_COPY);
    for i in 1..=2 {
        let block = frozen_block(&copy, i);
        assert!(
            block.lines().count() > 20,
            "block {i} is too short to be the code"
        );
        assert!(
            source.contains(&block),
            "frozen block {i} differs from e2e_v651_tags.rs"
        );
    }
}

// ---- inputs and references ----

/// Coefficients around every rounding boundary, the FIPS 204 special case near q - 1 and the
/// clearance thresholds, plus random ones.
fn coefficients(rng: &mut ChaCha20Rng) -> Vec<u64> {
    let mut w = vec![
        0,
        1,
        2,
        Q - 1,
        Q - 2,
        Q - 1 - GAMMA2,
        Q - GAMMA2,
        Q - GAMMA2 + 1,
    ];
    for m in 0..16u64 {
        for d in [
            GAMMA2 - BETA - 1,
            GAMMA2 - BETA,
            GAMMA2,
            GAMMA2 + 1,
            GAMMA2 + BETA,
            GAMMA2 + BETA + 1,
            GAMMA2 + BETA + 2,
            ALPHA - 1,
        ] {
            w.push(m * ALPHA + d);
        }
    }
    w.extend((0..RANDOM_VALUES).map(|_| rng.gen_range(0..Q)));
    w.retain(|&v| v < Q);
    w
}

/// Masks, with the extreme values 0 and q - 1 and the mask that makes B' = 0.
fn masks(w: &[u64], rng: &mut ChaCha20Rng) -> Vec<u64> {
    (0..w.len())
        .map(|i| match i % 5 {
            0 => 0,
            1 => Q - 1,
            2 => (Q - w[i]) % Q,
            _ => rng.gen_range(0..Q),
        })
        .collect()
}

/// Plaintext FIPS 204: (w1, W mod alpha, clearance bit `|r0| < gamma2 - beta`).
fn fips_reference(w: u64) -> (u64, u64, u64) {
    let (w1, r0) = talus_core::mldsa::decompose(w as u32, GAMMA2 as u32);
    let clear = (r0.unsigned_abs() as u64) < GAMMA2 - BETA;
    (w1 as u64, w % ALPHA, clear as u64)
}

fn bits_of(v: u64) -> Vec<u64> {
    (0..WORD_BITS).map(|i| (v >> i) & 1).collect()
}

/// Poll a future that completes without waiting (every circuit in the clear).
fn ready<F: Future>(f: F) -> F::Output {
    run_ready(f)
}

// ---- the frozen engine in the clear ----

/// Outputs and counters of one circuit evaluation.
#[derive(Debug, PartialEq)]
struct ClearRun {
    high: Vec<Wire>,
    low: Vec<Wire>,
    pass: Wire,
    products: usize,
    triples: usize,
    rounds: u64,
}

fn from_frozen(w: &W) -> Wire {
    match w {
        W::P(v) => Wire::Public(v.clone()),
        W::S(v) => Wire::Shared(v.clone()),
    }
}

fn frozen_clear(opened: &[u64], r: &[u64]) -> (ClearRun, u64, u64) {
    let k = opened.len();
    let mut e = Eng::new(None, 0, FROZEN_CLEAR_THRESHOLD, k, vec![], 0);
    let rbits: WI = (0..23)
        .map(|i| W::S(r.iter().map(|&x| (x >> i) & 1).collect()))
        .collect();
    let bpub: WI = (0..23)
        .map(|i| W::P(opened.iter().map(|&b| (b >> i) & 1).collect()))
        .collect();
    let (hb, x) = ready(e.convert(&bpub, &rbits, GAMMA2)).expect("frozen convert");
    let pass = ready(e.bcc_f(&x, &hb, GAMMA2, BETA)).expect("frozen bcc_f");
    let run = ClearRun {
        high: hb.iter().map(from_frozen).collect(),
        low: x.iter().map(from_frozen).collect(),
        pass: from_frozen(&pass),
        products: e.prods,
        triples: e.ti,
        rounds: e.rounds,
    };
    let mut tree = Eng::new(None, 0, FROZEN_CLEAR_THRESHOLD, k, vec![], 0);
    let accept =
        ready(tree.and_lanes(frozen_conversion::qe_lanes(&pass))).expect("frozen and_lanes");
    (run, accept, tree.rounds)
}

fn library_clear(opened: &[u64], r: &[u64]) -> ClearRun {
    let mut circuit = LaneCircuit::new(ClearMultiplier, opened.len(), 0);
    let r_bits: Vec<Vec<u64>> = r.iter().map(|&v| bits_of(v)).collect();
    let (d, pass) = ready(async {
        let mask = shared_word(&r_bits)?;
        let d = convert(&mut circuit, &public_word(opened), &mask, GAMMA2).await?;
        let pass = lane_pass(&mut circuit, &d, GAMMA2, BETA).await?;
        Ok::<_, ProtocolError>((d, pass))
    })
    .expect("library circuit");
    ClearRun {
        high: d.high,
        low: d.low,
        pass,
        products: circuit.products(),
        triples: circuit.triples_used(),
        rounds: circuit.rounds(),
    }
}

/// (w, r, B') for the test.
fn inputs() -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let mut rng = ChaCha20Rng::seed_from_u64(SEED);
    let w = coefficients(&mut rng);
    let r = masks(&w, &mut rng);
    let opened = w.iter().zip(&r).map(|(a, b)| (a + b) % Q).collect();
    (w, r, opened)
}

fn word_value(word: &[Wire], lane: usize) -> u64 {
    word.iter()
        .enumerate()
        .map(|(i, b)| b.lane(lane) << i)
        .sum()
}

#[test]
fn clear_circuits_agree_wire_by_wire() {
    let (w, r, opened) = inputs();
    let (frozen, frozen_accept, _) = frozen_clear(&opened, &r);
    let library = library_clear(&opened, &r);
    assert_eq!(library, frozen);
    assert_eq!(library.products, products_per_lane(GAMMA2, BETA).unwrap());
    let mut all_pass = 1;
    for (j, &wj) in w.iter().enumerate() {
        let got = (
            word_value(&library.high, j),
            word_value(&library.low, j),
            library.pass.lane(j),
        );
        assert_eq!(got, fips_reference(wj), "W = {wj}");
        all_pass &= library.pass.lane(j);
    }
    assert_eq!(frozen_accept, all_pass);
}

// ---- the library between parties ----

/// Shares of `value` for parties `1..=n` from a random polynomial of degree `t - 1`.
fn shamir(value: u64, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let coefficients: Vec<u64> = std::iter::once(value % Q)
        .chain((1..t).map(|_| rng.gen_range(0..Q)))
        .collect();
    (1..=n as u64)
        .map(|x| {
            coefficients
                .iter()
                .rev()
                .fold(0, |acc, &c| (acc * x + c) % Q)
        })
        .collect()
}

/// `[party][lane][bit]` shares of the bits of `values`.
fn deal_bits(values: &[u64], t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<Vec<Vec<u64>>> {
    let mut out = vec![vec![Vec::with_capacity(WORD_BITS); values.len()]; n];
    for (lane, &v) in values.iter().enumerate() {
        for bit in bits_of(v) {
            let shares = shamir(bit, t, n, rng);
            for p in 0..n {
                out[p][lane].push(shares[p]);
            }
        }
    }
    out
}

/// `[party][triple]` shares of `count` Beaver triples.
fn deal_triples(count: usize, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<Vec<Triple>> {
    let mut out = vec![Vec::with_capacity(count); n];
    for _ in 0..count {
        let (a, b) = (rng.gen_range(0..Q), rng.gen_range(0..Q));
        let (sa, sb, sc) = (
            shamir(a, t, n, rng),
            shamir(b, t, n, rng),
            shamir(a * b % Q, t, n, rng),
        );
        for p in 0..n {
            out[p].push((sa[p] as u32, sb[p] as u32, sc[p] as u32));
        }
    }
    out
}

fn pow_mod(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc * base % Q;
        }
        base = base * base % Q;
        exp >>= 1;
    }
    acc
}

/// The value shared by `shares[p - 1]` at parties `p = 1..=t`.
fn reconstruct(shares: &[u64], t: usize) -> u64 {
    let mut acc = 0;
    for i in 1..=t as u64 {
        let (mut num, mut den) = (1, 1);
        for j in (1..=t as u64).filter(|&j| j != i) {
            num = num * j % Q;
            den = den * ((j + Q - i) % Q) % Q;
        }
        acc = (acc + shares[i as usize - 1] * (num * pow_mod(den, Q - 2) % Q)) % Q;
    }
    acc
}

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

/// One party's shares (lane-major bits) and counters.
struct PartyRun {
    high: Vec<u64>,
    low: Vec<u64>,
    pass: Vec<u64>,
    accept: Accept,
    triples: usize,
    rounds: u64,
}

/// What every party of the committee gets from the dealer.
struct Dealt {
    mask_bits: Vec<Vec<Vec<u64>>>,
    circuit_triples: Vec<Vec<Triple>>,
    tree_triples: Vec<Vec<Triple>>,
}

fn deal(r: &[u64], t: usize, n: usize) -> Dealt {
    let mut rng = ChaCha20Rng::seed_from_u64(SEED ^ ((t as u64) << 8) ^ n as u64);
    let per_lane = products_per_lane(GAMMA2, BETA).expect("sizing");
    Dealt {
        mask_bits: deal_bits(r, t, n, &mut rng),
        circuit_triples: deal_triples(r.len() * per_lane, t, n, &mut rng),
        tree_triples: deal_triples(tree_triples(r.len()), t, n, &mut rng),
    }
}

/// One party: decomposition, clearance, triple check and accept bit.
async fn party(
    end: InProcessTransport,
    t: usize,
    opened: &[u64],
    mask_bits: Vec<Vec<u64>>,
    circuit_triples: Vec<Triple>,
    tree_triples: Vec<Triple>,
) -> Result<PartyRun, ProtocolError> {
    let k = opened.len();
    let plan = RoundPlan::NETWORKED_RUN;
    let ctx = Ctx::unvalidated(&end, t)?;
    let mut circuit =
        LaneCircuit::new(BeaverMultiplier::new(ctx, circuit_triples), k, plan.circuit);
    let d = convert(
        &mut circuit,
        &public_word(opened),
        &shared_word(&mask_bits)?,
        GAMMA2,
    )
    .await?;
    let pass = lane_pass(&mut circuit, &d, GAMMA2, BETA).await?;
    circuit.check_all_triples_used()?;
    let accept = accept_bit(ctx, &pass, tree_triples, plan).await?;
    let lane_major = |word: &[Wire]| -> Vec<u64> {
        (0..k)
            .flat_map(|j| word.iter().map(move |b| b.lane(j)))
            .collect()
    };
    Ok(PartyRun {
        high: lane_major(&d.high),
        low: lane_major(&d.low),
        pass: pass.values().to_vec(),
        accept,
        triples: circuit.triples_used(),
        rounds: circuit.rounds(),
    })
}

fn run_committee(opened: &[u64], r: &[u64], t: usize, n: usize) -> Vec<PartyRun> {
    let dealt = deal(r, t, n);
    let net = InProcessNetwork::new(n);
    std::thread::scope(|s| {
        let handles: Vec<_> = (1..=n as PartyId)
            .map(|id| {
                let p = id as usize - 1;
                let end = net.endpoint(id);
                let inputs = (
                    dealt.mask_bits[p].clone(),
                    dealt.circuit_triples[p].clone(),
                    dealt.tree_triples[p].clone(),
                );
                s.spawn(move || block_on(party(end, t, opened, inputs.0, inputs.1, inputs.2)))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("party thread").expect("honest run"))
            .collect()
    })
}

/// Values of `width` bits per lane behind the lane-major bit shares of the first `t` parties.
fn open_lanes(
    runs: &[PartyRun],
    t: usize,
    width: usize,
    field: fn(&PartyRun) -> &Vec<u64>,
) -> Vec<u64> {
    let bits: Vec<u64> = (0..field(&runs[0]).len())
        .map(|pos| {
            let shares: Vec<u64> = runs.iter().take(t).map(|r| field(r)[pos]).collect();
            reconstruct(&shares, t)
        })
        .collect();
    bits.chunks(width)
        .map(|lane| lane.iter().enumerate().map(|(i, &b)| b << i).sum())
        .collect()
}

/// Lanes whose coefficient passes clearance, so that the accept bit is 1.
const PASSING_LANES: usize = 40;

#[test]
fn committees_reproduce_the_frozen_outputs() {
    let (w, r, opened) = inputs();
    for (n, t) in [(5, 3), (3, 2), (7, 4)] {
        check_committee(&w, &r, &opened, n, t);
    }
    let passing: Vec<usize> = (0..w.len())
        .filter(|&j| fips_reference(w[j]).2 == 1)
        .take(PASSING_LANES)
        .collect();
    let pick = |v: &[u64]| -> Vec<u64> { passing.iter().map(|&j| v[j]).collect() };
    check_committee(&pick(&w), &pick(&r), &pick(&opened), 5, 3);
}

fn check_committee(w: &[u64], r: &[u64], opened: &[u64], n: usize, t: usize) {
    let (frozen, frozen_accept, frozen_tree_rounds) = frozen_clear(opened, r);
    let k = w.len();
    let runs = run_committee(opened, r, t, n);
    let high = open_lanes(&runs, t, HIGH_BITS, |r| &r.high);
    let low = open_lanes(&runs, t, LOW_BITS, |r| &r.low);
    let pass = open_lanes(&runs, t, 1, |r| &r.pass);
    for j in 0..k {
        let frozen_lane = (
            word_value(&frozen.high, j),
            word_value(&frozen.low, j),
            frozen.pass.lane(j),
        );
        assert_eq!(
            (high[j], low[j], pass[j]),
            frozen_lane,
            "({n},{t}) lane {j}"
        );
        assert_eq!(frozen_lane, fips_reference(w[j]), "W = {}", w[j]);
    }
    for run in &runs {
        assert_eq!(run.accept.value, frozen_accept, "({n},{t}) accept bit");
        assert_eq!(
            run.accept.tree_rounds, frozen_tree_rounds,
            "({n},{t}) tree rounds"
        );
        assert_eq!(
            (run.triples, run.rounds),
            (frozen.triples, frozen.rounds),
            "({n},{t})"
        );
    }
}

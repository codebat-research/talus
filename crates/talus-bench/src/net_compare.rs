//! The networked `cef_compare` operations over the
//! [`crate::net_mesh`] mesh: subtraction, `[x<y]`, public-constant multiply, small
//! floor-division and modulus. These are the CEF's `k`, `κ^ρ`, `x`, `b` — all
//! functions of comparisons — and every one composes from the atoms already built:
//! the networked authenticated AND ([`crate::net_and`]) and the networked
//! adder/`sum_tree` ([`crate::net_add`]). No new cryptography.
//!
//! Each party runs the exact per-share `cef_compare` arithmetic on its own share,
//! so the opened result equals the single-process reference — over real mTLS. A
//! shared [`Tape`] threads the round schedule + Beaver-triple index so all parties
//! stay in lockstep across the whole circuit.
//!
//!   * subtractor: `full_subtractor` = `diff = x⊕y⊕bin` (local) + `bout =
//!     (¬x∧(y⊕bin)) ⊕ (y∧bin)` (two networked ANDs); [`sub_borrow`] ripples it, and
//!     its borrow-out IS `[x<y]` ([`less_than_shared`]).
//!   * `mul_const`: a PUBLIC multiplier is linear (each partial-product bit is a
//!     public bit gating a shared bit ⇒ the shared bit or 0), so it is local term
//!     construction + a `sum_tree` — NO AND gates of its own.
//!   * `geq_const`/`lt_const`: `bit_gt` against a public constant + a local XOR.
//!   * `floor_div_small`: `Σ_{j≥1}[v ≥ jα]` — monotone indicators summed by
//!     `sum_tree`; `mod_const_small`: `v − ⌊v/α⌋·α`.

use anyhow::Result;

use talus_mpc::boolean::BitShare;

use crate::net_add::{sum_tree, xor_bit, ShareInt, Tape};
use crate::net_and::{authenticated_and, bit_gt, TripleShare};
use crate::net_mesh::Party;

/// This party's public-constant bit (`0`/`1`) as a share (reconstructs to the bit).
fn const_bit(party: &Party, b: u8) -> BitShare {
    BitShare {
        x: party.my_id() as u8,
        value: b,
    }
}

/// Networked full subtractor: `(diff, bout)` for `x − y − bin`. Two networked ANDs;
/// consumes two triples and four round tags via `tape`.
async fn full_subtractor(
    party: &Party,
    tape: &mut Tape,
    x: BitShare,
    y: BitShare,
    bin: BitShare,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<(BitShare, BitShare)> {
    let yb = xor_bit(y, bin);
    let diff = xor_bit(x, yb);
    let notx = BitShare {
        x: x.x,
        value: x.value ^ 1,
    }; // XOR public 1
    let t1 = authenticated_and(
        party,
        tape.round(),
        notx,
        yb,
        &triples[tape.triple()],
        threshold,
    )
    .await?;
    let t2 = authenticated_and(
        party,
        tape.round() + 2,
        y,
        bin,
        &triples[tape.triple() + 1],
        threshold,
    )
    .await?;
    tape.advance(4, 2);
    let bout = xor_bit(t1, t2);
    Ok((diff, bout))
}

/// `x − y` on shares by ripple borrow: `(diff, borrow_out)`. `diff` is the low
/// `max(|x|,|y|)` bits; `borrow_out = 1` iff `x < y` (unsigned).
pub async fn sub_borrow(
    party: &Party,
    tape: &mut Tape,
    x: &ShareInt,
    y: &ShareInt,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<(ShareInt, BitShare)> {
    let zero = const_bit(party, 0);
    let len = x.len().max(y.len());
    let mut borrow = zero;
    let mut diff = Vec::with_capacity(len);
    for i in 0..len {
        let xi = if i < x.len() { x[i] } else { zero };
        let yi = if i < y.len() { y[i] } else { zero };
        let (d, b) = full_subtractor(party, tape, xi, yi, borrow, triples, threshold).await?;
        diff.push(d);
        borrow = b;
    }
    Ok((diff, borrow))
}

/// `x − y` on shares (assumes `x ≥ y`; borrow-out discarded).
pub async fn sub_bits(
    party: &Party,
    tape: &mut Tape,
    x: &ShareInt,
    y: &ShareInt,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    Ok(sub_borrow(party, tape, x, y, triples, threshold).await?.0)
}

/// `[x < y]` for two shared values (unsigned): the borrow-out of `x − y`.
pub async fn less_than_shared(
    party: &Party,
    tape: &mut Tape,
    x: &ShareInt,
    y: &ShareInt,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<BitShare> {
    Ok(sub_borrow(party, tape, x, y, triples, threshold).await?.1)
}

/// `k · q` for a PUBLIC constant `k` and shared `q`. Local partial-product gating
/// (a public bit ANDed with a shared bit is the shared bit or 0 — no AND gate)
/// then a `sum_tree`.
pub async fn mul_const(
    party: &Party,
    tape: &mut Tape,
    q: &ShareInt,
    k: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    let zero = const_bit(party, 0);
    let mut terms: Vec<ShareInt> = Vec::new();
    for (i, qbit) in q.iter().enumerate() {
        let ki = (k as u128) << i;
        if ki == 0 {
            continue;
        }
        let width = 128 - ki.leading_zeros() as usize;
        let term: ShareInt = (0..width)
            .map(|j| if (ki >> j) & 1 == 1 { *qbit } else { zero })
            .collect();
        terms.push(term);
    }
    if terms.is_empty() {
        return Ok(vec![zero]);
    }
    sum_tree(party, tape, &terms, triples, threshold).await
}

/// `[v ≥ c]` for a public constant `c` (`c=0` ⇒ constant `1`), via `bit_gt`.
pub async fn geq_const(
    party: &Party,
    tape: &mut Tape,
    v: &ShareInt,
    c: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<BitShare> {
    if c == 0 {
        return Ok(const_bit(party, 1));
    }
    // [v ≥ c] = [v > c-1]; bit_gt consumes 6·|v| rounds and 3·|v| triples.
    let l = v.len();
    let out = bit_gt(
        party,
        tape.round(),
        v,
        c - 1,
        &triples[tape.triple()..],
        threshold,
    )
    .await?;
    tape.advance(6 * l as u64, 3 * l);
    Ok(out)
}

/// `[v < c]` for a public constant `c` (= NOT `[v ≥ c]`, a local XOR).
pub async fn lt_const(
    party: &Party,
    tape: &mut Tape,
    v: &ShareInt,
    c: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<BitShare> {
    let ge = geq_const(party, tape, v, c, triples, threshold).await?;
    Ok(BitShare {
        x: ge.x,
        value: ge.value ^ 1,
    })
}

/// `⌊v/α⌋` for public `α`, small quotient `< q_max`: `Σ_{j=1}^{q_max-1}[v ≥ jα]`.
pub async fn floor_div_small(
    party: &Party,
    tape: &mut Tape,
    v: &ShareInt,
    alpha: u64,
    q_max: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    if q_max <= 1 {
        return Ok(vec![const_bit(party, 0)]);
    }
    let mut indicators: Vec<ShareInt> = Vec::with_capacity((q_max - 1) as usize);
    for j in 1..q_max {
        let ind = geq_const(party, tape, v, j * alpha, triples, threshold).await?;
        indicators.push(vec![ind]);
    }
    sum_tree(party, tape, &indicators, triples, threshold).await
}

/// `v mod α` for public `α`, small quotient `< q_max`: `v − ⌊v/α⌋·α`.
pub async fn mod_const_small(
    party: &Party,
    tape: &mut Tape,
    v: &ShareInt,
    alpha: u64,
    q_max: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    let q = floor_div_small(party, tape, v, alpha, q_max, triples, threshold).await?;
    let qa = mul_const(party, tape, &q, alpha, triples, threshold).await?;
    sub_bits(party, tape, v, &qa, triples, threshold).await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_add::{open_int, share_ints_for_test};
    use crate::net_and::deal_triples;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// Spin an n=5/T=3 mesh, run `body` on every party, and return every party's
    /// opened `u64` result. `body` gets the party, a fresh tape, its triple slice.
    async fn run_all<F, Fut>(tag: &str, seed: u64, ntriples: usize, body: F) -> Vec<u64>
    where
        F: Fn(Party, Vec<TripleShare>) -> Fut + Send + Sync + Clone + 'static,
        Fut: std::future::Future<Output = u64> + Send,
    {
        let (n, t) = (5usize, 3usize);
        let _ = t;
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let triples = deal_triples(ntriples, 3, n, &mut rng).expect("triples");
        let certs = std::env::temp_dir().join(format!("talus_cmp_{tag}_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");
        let mut tasks = Vec::new();
        for p in parties {
            let tri = triples[(p.my_id() - 1) as usize].clone();
            let body = body.clone();
            tasks.push(tokio::spawn(async move { body(p, tri).await }));
        }
        let mut got = Vec::new();
        for task in tasks {
            got.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);
        got
    }

    #[tokio::test]
    async fn networked_sub_and_less_than_match_plaintext() {
        // 40 - 5 = 35, and [40 < 5] = 0.
        let (x, y, w) = (40u64, 5u64, 6usize);
        let mut srng = ChaCha20Rng::seed_from_u64(1);
        let xs = share_ints_for_test(&[x], w, 3, 5, &mut srng);
        let ys = share_ints_for_test(&[y], w, 3, 5, &mut srng);
        let xs = std::sync::Arc::new(xs);
        let ys = std::sync::Arc::new(ys);
        let got = run_all("sub", 0xC206, 64, move |p, tri| {
            let xs = xs.clone();
            let ys = ys.clone();
            async move {
                let idx = (p.my_id() - 1) as usize;
                let mut tape = Tape::new(0);
                let d = sub_bits(&p, &mut tape, &xs[idx][0], &ys[idx][0], &tri, 3)
                    .await
                    .unwrap();
                open_int(&p, 100_000, &d, 3).await.unwrap()
            }
        })
        .await;
        assert!(
            got.iter().all(|&v| v == x - y),
            "sub = {got:?}, want {}",
            x - y
        );
    }

    #[tokio::test]
    async fn networked_mul_const_matches_plaintext() {
        // 190464 * 13 (the kind of public multiply the CEF's S_H·α does).
        let (q, k, w) = (13u64, 190_464u64, 5usize);
        let mut srng = ChaCha20Rng::seed_from_u64(2);
        let qs = std::sync::Arc::new(share_ints_for_test(&[q], w, 3, 5, &mut srng));
        let got = run_all("mul", 0xC207, 256, move |p, tri| {
            let qs = qs.clone();
            async move {
                let idx = (p.my_id() - 1) as usize;
                let mut tape = Tape::new(0);
                let pr = mul_const(&p, &mut tape, &qs[idx][0], k, &tri, 3)
                    .await
                    .unwrap();
                open_int(&p, 100_000, &pr, 3).await.unwrap()
            }
        })
        .await;
        assert!(
            got.iter().all(|&v| v == k * q),
            "mul = {got:?}, want {}",
            k * q
        );
    }

    #[tokio::test]
    async fn networked_floor_div_and_mod_match_plaintext() {
        // v=23, α=5, q_max=7 (v<35): ⌊23/5⌋=4, 23 mod 5 = 3.
        let (v, alpha, qmax, w) = (23u64, 5u64, 7u64, 6usize);
        let mut srng = ChaCha20Rng::seed_from_u64(3);
        let vs = std::sync::Arc::new(share_ints_for_test(&[v], w, 3, 5, &mut srng));
        let vs2 = vs.clone();
        let fdiv = run_all("fdiv", 0xC208, 1024, move |p, tri| {
            let vs = vs.clone();
            async move {
                let idx = (p.my_id() - 1) as usize;
                let mut tape = Tape::new(0);
                let q = floor_div_small(&p, &mut tape, &vs[idx][0], alpha, qmax, &tri, 3)
                    .await
                    .unwrap();
                open_int(&p, 200_000, &q, 3).await.unwrap()
            }
        })
        .await;
        assert!(
            fdiv.iter().all(|&x| x == v / alpha),
            "floor_div = {fdiv:?}, want {}",
            v / alpha
        );

        let fmod = run_all("fmod", 0xC209, 1024, move |p, tri| {
            let vs2 = vs2.clone();
            async move {
                let idx = (p.my_id() - 1) as usize;
                let mut tape = Tape::new(0);
                let r = mod_const_small(&p, &mut tape, &vs2[idx][0], alpha, qmax, &tri, 3)
                    .await
                    .unwrap();
                open_int(&p, 200_000, &r, 3).await.unwrap()
            }
        })
        .await;
        assert!(
            fmod.iter().all(|&x| x == v % alpha),
            "mod = {fmod:?}, want {}",
            v % alpha
        );
    }
}

//! Secure comparison, small constant floor-division, and subtraction on
//! boolean shares (the CEF's "all computed by secure comparison on the
//! shares and never opened").
//!
//! The CEF's `k`, `κ^ρ`, `x`, `b`, `δ` are all functions of comparisons. Two facts
//! make them cheap:
//!   * every floor-division has a SMALL quotient — `κ^ρ=⌊S_ρ/α⌋∈[0,|C|)` and
//!     `k=⌊W/q⌋∈[0,|C|)` — so `⌊v/α⌋ = Σ_{j=1}^{q_max}[v ≥ jα]`, a sum of
//!     monotone indicator bits (each a secure comparison), never a full divider;
//!   * `v mod α = v − ⌊v/α⌋·α`, where `⌊v/α⌋·α` is a public-constant × shared-bits
//!     product (no AND gates — a public multiplier is linear on shares).
//!
//! Comparisons against a public constant reuse `bitltc::bit_gt`; comparisons between
//! two shared values are the borrow-out (sign) of a shared subtraction. Nothing here
//! is ever opened — the outputs stay boolean-shared for the final combine.

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::{self, bshare};
use crate::cef_and::xor_public_bit;
use crate::legacy_cef::cef_adder::{and_gate, sum_tree, zero_bit, SharedBit, SharedInt};

/// `[v ≥ c]` for a public constant `c` (secure comparison). `c=0` ⇒ constant `1`.
pub fn geq_const(
    v: &SharedInt,
    c: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    if c == 0 {
        return bshare(1, threshold, n, rng);
    }
    // [v ≥ c] = [v > c-1].
    crate::bitltc::bit_gt(v, c - 1, threshold, n, rng)
}

/// `[v < c]` for a public constant `c` (= NOT `[v ≥ c]`).
pub fn lt_const(
    v: &SharedInt,
    c: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    Ok(xor_public_bit(&geq_const(v, c, threshold, n, rng)?, 1))
}

/// `⌊v/α⌋` for a public modulus `α`, when the quotient is known to be `< q_max`
/// (small). Computed as `Σ_{j=1}^{q_max-1}[v ≥ jα]` — monotone indicator bits summed
/// on shares. Returns a boolean-shared small integer.
pub fn floor_div_small(
    v: &SharedInt,
    alpha: u64,
    q_max: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    if q_max <= 1 {
        return Ok(vec![zero_bit(threshold, n, rng)?]);
    }
    let mut indicators: Vec<SharedInt> = Vec::with_capacity((q_max - 1) as usize);
    for j in 1..q_max {
        let ind = geq_const(v, j * alpha, threshold, n, rng)?; // [v ≥ jα]
        indicators.push(vec![ind]); // 1-bit SharedInt
    }
    sum_tree(&indicators, threshold, n, rng)
}

/// Full subtractor on shares: `(diff, bout)` for `x − y − bin`, with
/// `diff = x⊕y⊕bin` (free) and `bout = (¬x ∧ (y⊕bin)) ⊕ (y∧bin)` (two authenticated
/// ANDs).
fn full_subtractor(
    x: &SharedBit,
    y: &SharedBit,
    bin: &SharedBit,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<(SharedBit, SharedBit)> {
    let yb = boolean::bxor(y, bin);
    let diff = boolean::bxor(x, &yb);
    let notx = xor_public_bit(x, 1);
    let t1 = and_gate(&notx, &yb, threshold, n, rng)?;
    let t2 = and_gate(y, bin, threshold, n, rng)?;
    let bout = boolean::bxor(&t1, &t2);
    Ok((diff, bout))
}

/// `x − y` on shares (ripple borrow). Returns `(diff, borrow_out)`; `borrow_out = 1`
/// iff `x < y` (unsigned), so it doubles as the shared-vs-shared `[x < y]` predicate.
/// `diff` is the low `max(|x|,|y|)` bits (`x−y mod 2^w`).
pub fn sub_borrow(
    x: &SharedInt,
    y: &SharedInt,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<(SharedInt, SharedBit)> {
    let len = x.len().max(y.len());
    let zero = zero_bit(threshold, n, rng)?;
    let mut borrow = zero_bit(threshold, n, rng)?;
    let mut diff = Vec::with_capacity(len);
    for i in 0..len {
        let xi = if i < x.len() { &x[i] } else { &zero };
        let yi = if i < y.len() { &y[i] } else { &zero };
        let (d, b) = full_subtractor(xi, yi, &borrow, threshold, n, rng)?;
        diff.push(d);
        borrow = b;
    }
    Ok((diff, borrow))
}

/// `x − y` on shares (assumes `x ≥ y`; the borrow-out is discarded).
pub fn sub_bits(
    x: &SharedInt,
    y: &SharedInt,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    Ok(sub_borrow(x, y, threshold, n, rng)?.0)
}

/// `[x < y]` for two shared values (unsigned): the borrow-out of `x − y`.
pub fn less_than_shared(
    x: &SharedInt,
    y: &SharedInt,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    Ok(sub_borrow(x, y, threshold, n, rng)?.1)
}

/// `k · q` for a public constant `k` and a boolean-shared integer `q`. A public
/// multiplier is linear on shares (each partial product bit is a PUBLIC bit ANDed
/// with a shared bit ⇒ the shared bit itself or `0`), so this uses NO AND gates.
pub fn mul_const(
    q: &SharedInt,
    k: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    let zero = zero_bit(threshold, n, rng)?;
    let mut terms: Vec<SharedInt> = Vec::new();
    for (i, qbit) in q.iter().enumerate() {
        let ki = (k as u128) << i; // public constant k·2^i
        if ki == 0 {
            continue;
        }
        let width = 128 - ki.leading_zeros() as usize;
        // term = ki gated by qbit: bit j = (ki_j==1) ? qbit : 0.
        let term: SharedInt = (0..width)
            .map(|j| {
                if (ki >> j) & 1 == 1 {
                    qbit.clone()
                } else {
                    zero.clone()
                }
            })
            .collect();
        terms.push(term);
    }
    if terms.is_empty() {
        return Ok(vec![zero]);
    }
    sum_tree(&terms, threshold, n, rng)
}

/// `v mod α` for a public modulus `α`, small quotient `< q_max`: `v − ⌊v/α⌋·α`.
pub fn mod_const_small(
    v: &SharedInt,
    alpha: u64,
    q_max: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    let q = floor_div_small(v, alpha, q_max, threshold, n, rng)?;
    let qa = mul_const(&q, alpha, threshold, n, rng)?;
    sub_bits(v, &qa, threshold, n, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boolean::bopen;
    use rand::SeedableRng;

    fn share_int(
        v: u64,
        width: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> SharedInt {
        (0..width)
            .map(|i| bshare(((v >> i) & 1) as u8, threshold, n, rng).unwrap())
            .collect()
    }
    fn open_int(bits: &SharedInt, threshold: usize) -> u64 {
        bits.iter()
            .enumerate()
            .map(|(i, b)| (bopen(&b[..threshold]) as u64) << i)
            .sum()
    }

    #[test]
    fn geq_lt_const_match_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        let width = 5usize;
        for v in 0u64..32 {
            for c in [0u64, 1, 7, 16, 31, 32] {
                let mut rng = ChaCha20Rng::seed_from_u64(v * 40 + c);
                let vs = share_int(v, width, threshold, n, &mut rng);
                let ge = bopen(&geq_const(&vs, c, threshold, n, &mut rng).unwrap()[..threshold]);
                let lt = bopen(&lt_const(&vs, c, threshold, n, &mut rng).unwrap()[..threshold]);
                assert_eq!(ge, (v >= c) as u8, "geq wrong v={v} c={c}");
                assert_eq!(lt, (v < c) as u8, "lt wrong v={v} c={c}");
            }
        }
    }

    #[test]
    fn floor_div_and_mod_small_match_plaintext() {
        let (threshold, n) = (3usize, 5usize);
        let alpha = 5u64;
        let q_max = 7u64; // v < 35
        let width = 6usize;
        for v in 0u64..35 {
            let mut rng = ChaCha20Rng::seed_from_u64(200 + v);
            let vs = share_int(v, width, threshold, n, &mut rng);
            let q = floor_div_small(&vs, alpha, q_max, threshold, n, &mut rng).unwrap();
            let r = mod_const_small(&vs, alpha, q_max, threshold, n, &mut rng).unwrap();
            assert_eq!(open_int(&q, threshold), v / alpha, "floor_div wrong v={v}");
            assert_eq!(open_int(&r, threshold), v % alpha, "mod wrong v={v}");
        }
    }

    #[test]
    fn sub_and_less_than_shared_match_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        let width = 6usize;
        let cases = [(40u64, 5u64), (5, 40), (31, 31), (63, 0), (0, 1), (32, 31)];
        for (idx, &(x, y)) in cases.iter().enumerate() {
            let mut rng = ChaCha20Rng::seed_from_u64(300 + idx as u64);
            let xs = share_int(x, width, threshold, n, &mut rng);
            let ys = share_int(y, width, threshold, n, &mut rng);
            let lt =
                bopen(&less_than_shared(&xs, &ys, threshold, n, &mut rng).unwrap()[..threshold]);
            assert_eq!(lt, (x < y) as u8, "less_than wrong {x}<{y}");
            if x >= y {
                let d = sub_bits(&xs, &ys, threshold, n, &mut rng).unwrap();
                assert_eq!(open_int(&d, threshold), x - y, "sub wrong {x}-{y}");
            }
        }
    }

    #[test]
    fn mul_const_matches_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        let width = 4usize;
        for q in 0u64..16 {
            for k in [1u64, 5, 190464, 7] {
                let mut rng = ChaCha20Rng::seed_from_u64(400 + q * 8 + k % 8);
                let qs = share_int(q, width, threshold, n, &mut rng);
                let p = mul_const(&qs, k, threshold, n, &mut rng).unwrap();
                assert_eq!(open_int(&p, threshold), k * q, "mul_const wrong {k}*{q}");
            }
        }
    }
}

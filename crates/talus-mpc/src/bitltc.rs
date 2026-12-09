//! `F_BitLTC` — secure bitwise comparison of a bit-shared value against a public
//! bound. Used by `F_Rand`/Protocol 10 (`d = 1[r > 2*eta]`) and by the CEF's
//! secure comparisons.
//!
//! Real boolean circuit over the `GF(2^8)` bit-sharings: scanning from MSB to
//! LSB it maintains `[[gt]]_2` (is `x > B` so far) and `[[eq]]_2` (is the prefix
//! equal). Every non-linear step is an **authenticated** Beaver AND
//! ([`cef_and::authenticated_and`](crate::cef_and::authenticated_and), consistency-checked openings) — the same gate the
//! CEF carry tree uses — so a wrong opening share aborts the gate; a wrong input or an
//! unopened output share is not detected by the gate itself. Linear steps use XOR / public
//! constants.

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::{self, BitShare};
use crate::cef_and::{authenticated_and, gen_and_triple};

/// One authenticated AND of two bit-sharings, using a fresh Beaver triple. Same value as the
/// plain `boolean::band`, plus the gate's consistency-checked openings (a wrong opening share
/// aborts; no attribution).
fn auth_and(
    a: &[BitShare],
    b: &[BitShare],
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Vec<BitShare>> {
    let triple = gen_and_triple(threshold, n, rng)?;
    authenticated_and(a, b, &triple, threshold)
}

/// A public boolean constant `c in {0,1}` as an `n`-party sharing (every share
/// equals `c`; Lagrange-at-0 recovers `c` since the coefficients sum to 1).
fn bconst(c: u8, n: usize) -> Vec<BitShare> {
    (1..=n as u8).map(|x| BitShare { x, value: c }).collect()
}

/// `NOT [[x]]_2` = `[[x]]_2 XOR [[1]]`.
fn not_bit(x: &[BitShare]) -> Vec<BitShare> {
    boolean::bxor(x, &bconst(1, x.len()))
}

/// `[[a]]_2 OR [[b]]_2 = a XOR b XOR (a AND b)` (authenticated AND).
fn or_bit(
    a: &[BitShare],
    b: &[BitShare],
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Vec<BitShare>> {
    let ab = auth_and(a, b, threshold, n, rng)?;
    Ok(boolean::bxor(&boolean::bxor(a, b), &ab))
}

test_pub! {
    /// `[[ 1 if x > bound else 0 ]]_2`, where `x` is given as its bit-sharings
    /// (`x_bits[i] = [[bit i of x]]_2`, LSB-first) and `bound` is public.
    ///
    /// Honest majority (`n >= 2T-1`), real circuit.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn bit_gt(
        x_bits: &[Vec<BitShare>],
        bound: u64,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<BitShare>> {
        let mut gt = bconst(0, n);
        let mut eq = bconst(1, n);
        for i in (0..x_bits.len()).rev() {
            let bi = ((bound >> i) & 1) as u8;
            let xi = &x_bits[i];
            // "x_i > b_i" at this position: x_i when b_i==0, else 0.
            let xi_gt = if bi == 0 { xi.clone() } else { bconst(0, n) };
            // "x_i == b_i": x_i when b_i==1, else NOT x_i.
            let xi_eq = if bi == 1 { xi.clone() } else { not_bit(xi) };
            // gt := gt OR (eq AND xi_gt);  eq := eq AND xi_eq.  (authenticated ANDs)
            let t = auth_and(&eq, &xi_gt, threshold, n, rng)?;
            gt = or_bit(&gt, &t, threshold, n, rng)?;
            eq = auth_and(&eq, &xi_eq, threshold, n, rng)?;
        }
        Ok(gt)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;

    /// Share the low `l` bits of `x` as `l` boolean sharings (LSB-first).
    fn share_bits(
        x: u64,
        l: usize,
        t: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Vec<Vec<BitShare>> {
        (0..l)
            .map(|i| boolean::bshare(((x >> i) & 1) as u8, t, n, rng).unwrap())
            .collect()
    }

    #[test]
    fn bit_gt_matches_plaintext() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let l = 5; // 5-bit values 0..31
        for x in 0u64..32 {
            for b in [0u64, 1, 10, 13, 30, 31] {
                let xb = share_bits(x, l, 3, 5, &mut rng);
                let got = boolean::bopen(&bit_gt(&xb, b, 3, 5, &mut rng).unwrap()[..3]);
                let want = if x > b { 1u8 } else { 0 };
                assert_eq!(got, want, "bit_gt({x} > {b}) = {got}, want {want}");
            }
        }
    }

    #[test]
    fn bit_gt_rejection_bound_2eta() {
        // Protocol 10 uses d = 1[r > 2*eta]; check that shape at eta=2 (2*eta=4).
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        for r in 0u64..8 {
            let rb = share_bits(r, 3, 3, 5, &mut rng);
            let d = boolean::bopen(&bit_gt(&rb, 4, 3, 5, &mut rng).unwrap()[..3]);
            assert_eq!(d, if r > 4 { 1 } else { 0 }, "reject flag wrong for r={r}");
        }
    }
}

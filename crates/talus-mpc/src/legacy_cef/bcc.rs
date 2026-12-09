//! Bit-carry / bound check (BCC) filter on shares (preprocessing): `pass = ∧_j [ |r0_j| < γ2 − β ]`, opening ONLY the aggregate,
//! key-independent BCC bit.
//!
//! The CEF yields, per coordinate, `[x_j]_2 = [ŵ_j mod α]_2`. The FIPS
//! centered low part is `r0_j = x_j` if `x_j ≤ γ2` else `x_j − α` (`α = 2γ2`), so
//! ```text
//!   |r0_j| < γ2 − β   ⟺   x_j < γ2 − β   OR   x_j > γ2 + β
//! ```
//! The two half-conditions are disjoint (`γ2−β < γ2+β`), so the per-coordinate pass
//! bit is their XOR — no AND gate. The coordinates are then combined by an
//! authenticated AND-tree, and only the single aggregate bit is opened. `x_j` (hence
//! `r0`) is never opened: the BCC bit is a deterministic, key-independent accept
//! signal (a rejected nonce is discarded and re-drawn).

use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};

use crate::boolean::bxor;
use crate::cef_and::{authenticated_and, bopen_bit, gen_and_triple, xor_public_bit};
use crate::legacy_cef::cef_adder::SharedBit;
use crate::legacy_cef::cef_adder::SharedInt;
use crate::legacy_cef::cef_compare::{geq_const, lt_const};

/// Per-coordinate BCC pass bit from `x = ŵ mod α`:
/// `pass_j = [x < γ2−β] ⊕ [x > γ2+β]` (disjoint ⇒ XOR = OR). No AND gate.
pub fn coord_pass(
    x: &SharedInt,
    gamma2: u64,
    beta: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    let lo = lt_const(x, gamma2 - beta, threshold, n, rng)?; // [x < γ2−β]
    let hi = geq_const(x, gamma2 + beta + 1, threshold, n, rng)?; // [x > γ2+β]
    Ok(bxor(&lo, &hi))
}

/// per-coordinate pass bit of the SPECIFIED event `BCC_F = [|LowBits_FIPS(w)| < γ2−β]` from the
/// CEF's shared outputs `x = w mod α` and `w1 = HighBits_FIPS(w)`:
/// `BCC_F = BCC_C(x) ∧ ¬([w1 = 0] ∧ [x = γ2+β+1])`. `BCC_C` (`coord_pass`) differs from `BCC_F` exactly
/// at `w = q−γ2+β` (FIPS's `r − r0 = q−1` case shifts the low part by one), where `w1 = 0` and
/// `x = γ2+β+1`; no other `w` has that pair. The equality and zero tests are one AND-tree over the
/// bits of `x` (each compared with the public constant) and the negated bits of `w1`, plus one AND for
/// `pass ∧ ¬fix`; NOT and public constants are free. Nothing is opened.
pub fn coord_pass_f(
    x: &SharedInt,
    w1: &SharedInt,
    gamma2: u64,
    beta: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    let pass_c = coord_pass(x, gamma2, beta, threshold, n, rng)?;
    let c = gamma2 + beta + 1;
    if x.len() < 64 && (c >> x.len()) != 0 {
        // The constant does not fit in the width of x, so x != c always and BCC_F = BCC_C here.
        return Ok(pass_c);
    }
    let mut bits: Vec<SharedBit> = Vec::with_capacity(x.len() + w1.len());
    for (i, b) in x.iter().enumerate() {
        let ci = if i < 64 { ((c >> i) & 1) as u8 } else { 0 };
        bits.push(if ci == 1 {
            b.clone()
        } else {
            xor_public_bit(b, 1)
        }); // [x_i = c_i]
    }
    for b in w1 {
        bits.push(xor_public_bit(b, 1)); // [w1_i = 0]
    }
    let fix = and_tree(&bits, threshold, n, rng)?; // [x = c] ∧ [w1 = 0]
    let t = gen_and_triple(threshold, n, rng)?;
    let both = authenticated_and(&pass_c, &fix, &t, threshold)?; // pass_c ∧ fix
    Ok(bxor(&pass_c, &both)) // pass_c ∧ ¬fix
}

/// Authenticated AND-tree of boolean-shared bits → `[∧ bits]_2`.
fn and_tree(
    bits: &[SharedBit],
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    assert!(!bits.is_empty(), "and_tree: empty input");
    let mut layer = bits.to_vec();
    while layer.len() > 1 {
        let mut next: Vec<SharedBit> = Vec::with_capacity(layer.len().div_ceil(2));
        let mut i = 0;
        while i < layer.len() {
            if i + 1 < layer.len() {
                let t = gen_and_triple(threshold, n, rng)?;
                next.push(authenticated_and(&layer[i], &layer[i + 1], &t, threshold)?);
                i += 2;
            } else {
                next.push(layer[i].clone());
                i += 1;
            }
        }
        layer = next;
    }
    Ok(layer.into_iter().next().unwrap())
}

/// BCC filter over all coordinates' `x_j = ŵ_j mod α` and `w1_j = HighBits_FIPS(ŵ_j)` (the CEF's
/// shared outputs). Returns `pass = ∧_j [ |LowBits_FIPS(ŵ_j)| < γ2−β ]` (the specified `BCC_F`),
/// opening ONLY the aggregate bit. Neither `x_j` nor `w1_j` opens.
pub fn bcc_pass(
    x_per_coord: &[SharedInt],
    w1_per_coord: &[SharedInt],
    gamma2: u64,
    beta: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<bool> {
    // Input contract: every input bit sharing must carry exactly the committee points 1..=n
    // (the points `bshare`/`gen_and_triple(threshold, n)` use) BEFORE any sharewise operation
    // (`bxor` only debug-asserts point equality).
    let n8 = u8::try_from(n).map_err(|_| {
        TalusError::InvalidParameter("bcc_pass: committee size exceeds GF(2^8) points")
    })?;
    let expected: Vec<u8> = (1..=n8).collect();
    if w1_per_coord.len() != x_per_coord.len() {
        return Err(TalusError::InvalidParameter(
            "bcc_pass: one w1 per coordinate required",
        ));
    }
    for x in x_per_coord.iter().chain(w1_per_coord.iter()) {
        for bit in x {
            crate::cef_and::check_points_exact(
                bit,
                &expected,
                "bcc_pass: input points != committee",
            )?;
        }
    }
    let passes: Vec<SharedBit> = x_per_coord
        .iter()
        .zip(w1_per_coord.iter())
        .map(|(x, w1)| coord_pass_f(x, w1, gamma2, beta, threshold, n, rng))
        .collect::<Result<_>>()?;
    let agg = and_tree(&passes, threshold, n, rng)?;
    // Input contract: `agg` comes from `and_tree` over `authenticated_and` gates whose triples are
    // dealt by `gen_and_triple(threshold, n)` at points 1..=n; require exactly those points.
    crate::cef_and::check_points_exact(
        &agg,
        &expected,
        "bcc_pass: accept-bit points != committee",
    )?;
    Ok(bopen_bit(&agg, threshold)? == 1) // typed opening of the boolean accept bit
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boolean::bshare;
    use rand::SeedableRng;
    use talus_core::level::{MlDsa44, MlDsaLevel};

    fn wbits(v: u64) -> usize {
        let mut w = 1usize;
        while (1u64 << w) <= v {
            w += 1;
        }
        w
    }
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

    /// Plaintext BCC: |r0| < γ2−β where r0 = x if x≤γ2 else x−α.
    fn plain_pass(x: u64, gamma2: u64, alpha: u64, beta: u64) -> bool {
        let r0 = if x <= gamma2 {
            x as i64
        } else {
            x as i64 - alpha as i64
        };
        r0.unsigned_abs() < gamma2 - beta
    }

    #[test]
    fn coord_pass_matches_plaintext_across_the_stripe() {
        let (threshold, n) = (2usize, 3usize);
        let gamma2 = MlDsa44::GAMMA2 as u64;
        let alpha = MlDsa44::ALPHA;
        let beta = MlDsa44::BETA as u64;
        let width = wbits(alpha - 1);
        // Sample x across the stripe incl. both boundaries of the fail band.
        let xs = [
            0u64,
            gamma2 - beta - 1,
            gamma2 - beta,
            gamma2,
            gamma2 + beta,
            gamma2 + beta + 1,
            alpha - 1,
        ];
        for &x in &xs {
            let mut rng = ChaCha20Rng::seed_from_u64(500 + x);
            let xsh = share_int(x, width, threshold, n, &mut rng);
            // w1 = 1 (nonzero), so BCC_F = BCC_C and the x-only stripe semantics are unchanged.
            let w1sh = share_int(1, 6, threshold, n, &mut rng);
            let got = bcc_pass(&[xsh], &[w1sh], gamma2, beta, threshold, n, &mut rng).unwrap();
            assert_eq!(
                got,
                plain_pass(x, gamma2, alpha, beta),
                "BCC wrong at x={x}"
            );
        }
    }

    #[test]
    fn bcc_is_and_over_all_coords() {
        let (threshold, n) = (2usize, 3usize);
        let gamma2 = MlDsa44::GAMMA2 as u64;
        let beta = MlDsa44::BETA as u64;
        let width = wbits(MlDsa44::ALPHA - 1);
        let mut rng = ChaCha20Rng::seed_from_u64(999);

        // All coords in-bound ⇒ pass. Then flip one into the fail band ⇒ fail.
        let good = [10u64, 20, gamma2 - beta - 1, gamma2 + beta + 1];
        let xs: Vec<SharedInt> = good
            .iter()
            .map(|&v| share_int(v, width, threshold, n, &mut rng))
            .collect();
        let w1s: Vec<SharedInt> = good
            .iter()
            .map(|_| share_int(1, 6, threshold, n, &mut rng))
            .collect();
        assert!(
            bcc_pass(&xs, &w1s, gamma2, beta, threshold, n, &mut rng).unwrap(),
            "all-good must pass"
        );

        let mut bad = good.to_vec();
        bad[2] = gamma2; // squarely in the fail band [γ2−β, γ2+β]
        let xs: Vec<SharedInt> = bad
            .iter()
            .map(|&v| share_int(v, width, threshold, n, &mut rng))
            .collect();
        assert!(
            !bcc_pass(&xs, &w1s, gamma2, beta, threshold, n, &mut rng).unwrap(),
            "one-bad must fail"
        );
    }
}

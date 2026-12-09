//! BCC (Bounded Coefficient Check) condition for TALUS.
//!
//! BCC holds iff |r0_j| < GAMMA2 - BETA for all coefficients of r0 = LowBits(w).
//! This is the offline filter applied during batch preprocessing.

use crate::level::{MlDsaLevel, PolyVecOps};
use crate::mldsa::decompose;
use crate::params::{N, Q};

/// Returns true iff |r0_j| < BCC_BOUND for every coefficient.
/// Constant-time: always inspects every coefficient to avoid leaking
/// which coefficient (if any) failed the boundary check.
pub fn bcc_holds<P: MlDsaLevel>(r0: &P::S2Vec) -> bool {
    let mut ok = true;
    for i in 0..P::K {
        let poly = r0.poly(i);
        for &c in &poly.coeffs {
            let c_i32 = if c > Q / 2 {
                (c as i64 - Q as i64) as i32
            } else {
                c as i32
            };
            ok &= (c_i32.unsigned_abs() as i64) < P::BCC_BOUND;
        }
    }
    ok
}

/// Compute (w1, r0) = Decompose(w) for a S2Vec.
pub fn decompose_vec<P: MlDsaLevel>(w: &P::S2Vec) -> (P::S2Vec, P::S2Vec) {
    let mut w1 = P::s2_zero();
    let mut r0 = P::s2_zero();
    for i in 0..P::K {
        let wp = w.poly(i);
        let w1p = w1.poly_mut(i);
        let r0p = r0.poly_mut(i);
        for j in 0..N {
            let (hi, lo) = decompose(wp.coeffs[j], P::GAMMA2);
            w1p.coeffs[j] = hi;
            r0p.coeffs[j] = if lo < 0 {
                ((lo as i64) + Q as i64) as u32
            } else {
                lo as u32
            };
        }
    }
    (w1, r0)
}

/// Monte Carlo estimate of the BCC pass rate.
#[cfg(test)]
pub fn estimate_bcc_rate<P: MlDsaLevel>(trials: usize, rng: &mut impl rand::Rng) -> f64 {
    let mut pass = 0usize;
    for _ in 0..trials {
        let mut all_ok = true;
        'outer: for _ in 0..(P::K * N) {
            let c = rng.gen::<u32>() % Q;
            let (_, r0) = decompose(c, P::GAMMA2);
            if r0.unsigned_abs() as i64 >= P::BCC_BOUND {
                all_ok = false;
                break 'outer;
            }
        }
        if all_ok {
            pass += 1;
        }
    }
    pass as f64 / trials as f64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
    use crate::ring::PolyVec;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn test_bcc_holds_on_zero() {
        let r0 = PolyVec::<6>::zero();
        assert!(bcc_holds::<MlDsa65>(&r0), "Zero polynomial should pass BCC");
    }

    #[test]
    fn test_bcc_fails_on_large() {
        let mut r0 = PolyVec::<6>::zero();
        r0.polys[0].coeffs[0] = MlDsa65::BCC_BOUND as u32;
        assert!(!bcc_holds::<MlDsa65>(&r0));
    }

    #[test]
    fn test_bcc_boundary_exact() {
        // BCC_BOUND = γ₂ - β = γ₂ - τ·η
        // |r0| < BCC_BOUND → pass (strict less-than)
        let bound = MlDsa65::BCC_BOUND; // 261888 - 196 = 261692
        assert_eq!(bound, MlDsa65::GAMMA2 as i64 - MlDsa65::BETA as i64);

        // Exactly at bound-1 → pass
        let mut r0 = PolyVec::<6>::zero();
        r0.polys[0].coeffs[0] = (bound - 1) as u32;
        assert!(bcc_holds::<MlDsa65>(&r0), "bound-1 should pass");

        // Exactly at bound → fail
        r0.polys[0].coeffs[0] = bound as u32;
        assert!(!bcc_holds::<MlDsa65>(&r0), "exactly at bound should fail");

        // Negative value at bound-1 → pass
        r0.polys[0].coeffs[0] = (Q as i64 - bound + 1) as u32; // centered: -(bound-1)
        assert!(bcc_holds::<MlDsa65>(&r0), "negative bound-1 should pass");

        // Negative value at bound → fail
        r0.polys[0].coeffs[0] = (Q as i64 - bound) as u32; // centered: -bound
        assert!(!bcc_holds::<MlDsa65>(&r0), "negative at bound should fail");
    }

    #[test]
    fn test_bcc_all_coefficients_checked() {
        // BCC must check ALL coefficients — failure at any position should fail
        for poly_idx in 0..6usize {
            for coeff_idx in [0, 1, 127, 128, 255] {
                let mut r0 = PolyVec::<6>::zero();
                r0.polys[poly_idx].coeffs[coeff_idx] = MlDsa65::BCC_BOUND as u32;
                assert!(
                    !bcc_holds::<MlDsa65>(&r0),
                    "should fail at poly={}, coeff={}",
                    poly_idx,
                    coeff_idx
                );
            }
        }
    }

    #[test]
    fn test_bcc_rate_approximate() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let rate = estimate_bcc_rate::<MlDsa65>(1000, &mut rng);
        assert!(
            rate > 0.15 && rate < 0.55,
            "BCC rate {} out of expected range",
            rate
        );
    }

    #[test]
    fn test_bcc_rate_statistical() {
        // Chi-squared style check: test that observed BCC pass rate matches
        // analytical prediction (1 - 2β/α)^(K*N)
        let mut rng = ChaCha20Rng::seed_from_u64(777);
        let trials = 50_000;
        let rate = estimate_bcc_rate::<MlDsa65>(trials, &mut rng);

        // Analytical: p = (1 - 2β/α)^(K*N) = (1 - 392/523776)^1536
        let p_coeff = 1.0 - (2.0 * MlDsa65::BETA as f64) / MlDsa65::ALPHA as f64;
        let p_expected = p_coeff.powi((MlDsa65::K * N) as i32);

        // Chi-squared test: χ² = Σ (O-E)²/E
        let observed_pass = rate * trials as f64;
        let observed_fail = trials as f64 - observed_pass;
        let expected_pass = p_expected * trials as f64;
        let expected_fail = trials as f64 - expected_pass;
        let chi2 = (observed_pass - expected_pass).powi(2) / expected_pass
            + (observed_fail - expected_fail).powi(2) / expected_fail;

        // χ²(1, α=0.01) = 6.635; reject if chi2 > 6.635
        assert!(
            chi2 < 6.635,
            "BCC rate {:.4} (expected {:.4}), χ²={:.2} > 6.635 (p<0.01)",
            rate,
            p_expected,
            chi2
        );
    }

    #[test]
    fn test_bcc_constants_all_levels() {
        // Verify BCC_BOUND = γ₂ - τ·η for all levels
        assert_eq!(
            MlDsa44::BCC_BOUND,
            MlDsa44::GAMMA2 as i64 - (MlDsa44::TAU as i64 * MlDsa44::ETA as i64)
        );
        assert_eq!(
            MlDsa65::BCC_BOUND,
            MlDsa65::GAMMA2 as i64 - (MlDsa65::TAU as i64 * MlDsa65::ETA as i64)
        );
        assert_eq!(
            MlDsa87::BCC_BOUND,
            MlDsa87::GAMMA2 as i64 - (MlDsa87::TAU as i64 * MlDsa87::ETA as i64)
        );
        // All bounds must be positive for BCC to be useful
        const { assert!(MlDsa44::BCC_BOUND > 0) };
        const { assert!(MlDsa65::BCC_BOUND > 0) };
        const { assert!(MlDsa87::BCC_BOUND > 0) };
    }

    #[test]
    fn test_decompose_vec_consistency() {
        // decompose_vec must agree with coefficient-wise decompose
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let mut w = PolyVec::<6>::zero();
        for p in &mut w.polys {
            for c in &mut p.coeffs {
                *c = rand::Rng::gen::<u32>(&mut rng) % Q;
            }
        }
        let (w1, r0) = decompose_vec::<MlDsa65>(&w);
        for i in 0..6 {
            for j in 0..N {
                let (expected_w1, expected_r0) =
                    crate::mldsa::decompose(w.polys[i].coeffs[j], MlDsa65::GAMMA2);
                assert_eq!(
                    w1.polys[i].coeffs[j], expected_w1,
                    "w1 mismatch at poly={}, coeff={}",
                    i, j
                );
                let r0_val = r0.polys[i].coeffs[j];
                let r0_signed = if r0_val > Q / 2 {
                    r0_val as i32 - Q as i32
                } else {
                    r0_val as i32
                };
                assert_eq!(
                    r0_signed, expected_r0,
                    "r0 mismatch at poly={}, coeff={}",
                    i, j
                );
            }
        }
    }
}

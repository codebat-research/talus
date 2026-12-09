//! Plaintext Carry-Elimination reference ORACLE — NOT the distributed protocol path.
//!
//! This module reconstructs `w = Σ λ_i·w_i` and `r0` in the CLEAR from per-party
//! `(w1_i, r0_i)` contributions, using integer Lagrange coefficients. It exists ONLY as a
//! cross-check oracle for the carry-elimination math in this crate's own tests. The actual
//! TALUS-MPC pipeline runs the carry elimination ON SHARES in `talus-mpc::cef` and never
//! opens `w` or `r0` (see the paper's carry-elimination algorithm); do not run this on secret data.

use crate::error::{Result, TalusError};
use crate::level::{MlDsaLevel, PolyVecOps};
use crate::mldsa::decompose;
use crate::params::{N, Q};
use crate::sharing::PartyId;
use std::collections::HashMap;

/// One party's CEF contribution: their share of (w1, r0) from A·y_i.
#[derive(Clone, Debug)]
pub struct CefShare<P: MlDsaLevel> {
    pub party_id: PartyId,
    pub w1_share: P::S2Vec,
    pub r0_share: P::S2Vec,
}

/// Compute a party's CEF share from their A·y_i.
pub fn party_cef_share<P: MlDsaLevel>(party_id: PartyId, ay_i: &P::S2Vec) -> CefShare<P> {
    let mut w1_share = P::s2_zero();
    let mut r0_share = P::s2_zero();
    for i in 0..P::K {
        let ayp = ay_i.poly(i);
        let w1p = w1_share.poly_mut(i);
        let r0p = r0_share.poly_mut(i);
        for j in 0..N {
            let (hi, lo) = decompose(ayp.coeffs[j], P::GAMMA2);
            w1p.coeffs[j] = hi;
            r0p.coeffs[j] = if lo < 0 {
                ((lo as i64) + Q as i64) as u32
            } else {
                lo as u32
            };
        }
    }
    CefShare {
        party_id,
        w1_share,
        r0_share,
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

/// Integer Lagrange coefficient λ_i at point 0 for signing set S.
///
/// The running fraction is reduced to lowest terms after each factor, so the operands stay
/// bounded by binomial-coefficient magnitudes rather than by the raw product `Π(-j)`. The
/// naive product-then-divide overflows i128 at |S| ≈ 34 (34! > i128::MAX) even though the
/// coefficient itself is tiny; the reduced form fits far larger honest-majority committees.
///
/// Returns `Err(LagrangeNotInteger)` if the coefficient is not an integer (non-consecutive
/// party IDs), or `Err(LagrangeOverflow)` if the reduced integer exceeds i64.
pub fn lagrange_int(party_id: PartyId, signing_set: &[PartyId]) -> Result<i64> {
    let i = party_id as i128;
    let mut num = 1i128;
    let mut den = 1i128;
    for &j in signing_set {
        if j == party_id {
            continue;
        }
        let jj = j as i128;
        num *= -jj;
        den *= i - jj;
        let g = gcd_i128(num.abs(), den.abs());
        if g > 1 {
            num /= g;
            den /= g;
        }
    }
    if den < 0 {
        num = -num;
        den = -den;
    }
    // In lowest terms the coefficient is an integer iff the denominator reduced to 1.
    if den != 1 {
        return Err(TalusError::LagrangeNotInteger);
    }
    if num < i64::MIN as i128 || num > i64::MAX as i128 {
        return Err(TalusError::LagrangeOverflow);
    }
    Ok(num as i64)
}

/// Coordinator: combine CEF shares to recover (w1, r0).
///
/// Robustness: validates the share set once up front — every share must carry a
/// `party_id` present in `lambdas` (i.e. belong to the signing set). An adversarial or
/// malformed share with an unknown `party_id` is a typed [`TalusError::InvalidParameter`]
/// rather than a panic inside the combine loop.
pub fn coordinator_cef_combine<P: MlDsaLevel>(
    shares: &[CefShare<P>],
    lambdas: &HashMap<PartyId, i64>,
) -> Result<(P::S2Vec, P::S2Vec)> {
    for share in shares {
        if !lambdas.contains_key(&share.party_id) {
            return Err(TalusError::InvalidParameter(
                "CEF share party_id is not in the signing set (no Lagrange coefficient)",
            ));
        }
    }
    // Reject duplicate party_ids, which would otherwise be double-counted (each summed with
    // the same λ_i) into a silently-wrong `w` — mirrors the Shamir `reconstruct` hardening.
    let mut ids: Vec<PartyId> = shares.iter().map(|s| s.party_id).collect();
    let unique = ids.len();
    ids.sort_unstable();
    ids.dedup();
    if ids.len() != unique {
        return Err(TalusError::InvalidParameter(
            "duplicate CEF share party_id in the combine set",
        ));
    }

    let mut w1_out = P::s2_zero();
    let mut r0_out = P::s2_zero();

    for k in 0..P::K {
        for n in 0..N {
            let mut w1_int: i128 = 0;
            let mut r0_int: i128 = 0;
            for share in shares {
                // Safe: every share's party_id was validated to be present above.
                let lam = lambdas[&share.party_id] as i128;
                w1_int += lam * share.w1_share.poly(k).coeffs[n] as i128;
                let r0_val = share.r0_share.poly(k).coeffs[n];
                let r0_signed: i128 = if r0_val > Q / 2 {
                    r0_val as i128 - Q as i128
                } else {
                    r0_val as i128
                };
                r0_int += lam * r0_signed;
            }
            let w_combined = w1_int * P::ALPHA as i128 + r0_int;
            let w_mod_q = ((w_combined % Q as i128) + Q as i128) as u64 % Q as u64;
            let (w1, r0) = decompose(w_mod_q as u32, P::GAMMA2);

            w1_out.poly_mut(k).coeffs[n] = w1;
            r0_out.poly_mut(k).coeffs[n] = if r0 < 0 {
                ((r0 as i64) + Q as i64) as u32
            } else {
                r0 as u32
            };
        }
    }

    Ok((w1_out, r0_out))
}

/// Convenience: build lambdas map from signing set using integer Lagrange coefficients.
///
/// Returns `Err` if any coefficient is not an integer (non-consecutive IDs).
pub fn build_lambda_map(signing_set: &[PartyId]) -> Result<HashMap<PartyId, i64>> {
    signing_set
        .iter()
        .map(|&pid| lagrange_int(pid, signing_set).map(|l| (pid, l)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::{MlDsa65, MlDsaLevel};
    use crate::ring::PolyVec;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn test_lagrange_int_sum_is_one() {
        let s = vec![1u32, 2, 3];
        let sum: i64 = s.iter().map(|&pid| lagrange_int(pid, &s).unwrap()).sum();
        assert_eq!(sum, 1);
    }

    #[test]
    fn test_lagrange_int_sum_is_one_consecutive_sets() {
        let sets: Vec<Vec<u32>> = vec![
            vec![1, 2],
            vec![1, 2, 3],
            vec![1, 2, 3, 4, 5],
            vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        ];
        for s in &sets {
            let sum: i64 = s.iter().map(|&pid| lagrange_int(pid, s).unwrap()).sum();
            assert_eq!(sum, 1, "Σλ_i ≠ 1 for set {:?}", s);
        }
    }

    #[test]
    fn test_lagrange_int_non_consecutive_returns_error() {
        // Non-consecutive IDs → LagrangeNotInteger
        let result = lagrange_int(1, &[1, 3, 5]);
        assert_eq!(result, Err(TalusError::LagrangeNotInteger));
    }

    #[test]
    fn test_lagrange_int_large_party_sets() {
        let s: Vec<u32> = (1..=20).collect();
        let sum: i64 = s.iter().map(|&pid| lagrange_int(pid, &s).unwrap()).sum();
        assert_eq!(sum, 1, "Σλ_i ≠ 1 for 20-party set");
    }

    #[test]
    fn test_lagrange_int_t2_consecutive() {
        let s = vec![1u32, 2];
        assert_eq!(lagrange_int(1, &s).unwrap(), 2);
        assert_eq!(lagrange_int(2, &s).unwrap(), -1);
    }

    #[test]
    fn test_cef_combine_agrees_with_direct() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let mut rho = [0u8; 32];
        rand::RngCore::fill_bytes(&mut rng, &mut rho);
        let a = MlDsa65::expand_a(&rho);

        let signing_set = vec![1u32, 2, 3];
        let lambdas = build_lambda_map(&signing_set).unwrap();

        let mut shares = Vec::new();
        let mut w_combined = PolyVec::<6>::zero();

        for &pid in &signing_set {
            let seed: [u8; 32] = rand::Rng::gen(&mut rng);
            let y_i = MlDsa65::sample_y(&seed, 0);
            let ay_i = MlDsa65::mat_vec_mul(&a, &y_i);
            let lam = *lambdas.get(&pid).unwrap();
            for k in 0..6 {
                for n in 0..N {
                    let contrib = if lam >= 0 {
                        ((ay_i.polys[k].coeffs[n] as u64 * lam as u64) % Q as u64) as u32
                    } else {
                        ((Q as i64 - ((ay_i.polys[k].coeffs[n] as i64 * (-lam)) % Q as i64)) as u64
                            % Q as u64) as u32
                    };
                    w_combined.polys[k].coeffs[n] =
                        ((w_combined.polys[k].coeffs[n] as u64 + contrib as u64) % Q as u64) as u32;
                }
            }
            shares.push(party_cef_share::<MlDsa65>(pid, &ay_i));
        }

        let (w1_cef, _) = coordinator_cef_combine::<MlDsa65>(&shares, &lambdas).unwrap();
        for k in 0..6 {
            for n in 0..N {
                let (w1_direct, _) = decompose(w_combined.polys[k].coeffs[n], MlDsa65::GAMMA2);
                assert_eq!(
                    w1_cef.polys[k].coeffs[n], w1_direct,
                    "CEF mismatch at k={}, n={}",
                    k, n
                );
            }
        }
    }

    #[test]
    fn test_cef_combine_multiple_consecutive_sets() {
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        let mut rho = [0u8; 32];
        rand::RngCore::fill_bytes(&mut rng, &mut rho);
        let a = MlDsa65::expand_a(&rho);

        for signing_set in &[vec![1u32, 2, 3], vec![1, 2, 3, 4, 5], vec![1, 2]] {
            let lambdas = build_lambda_map(signing_set).unwrap();
            let mut shares = Vec::new();
            let mut w_combined = PolyVec::<6>::zero();
            for &pid in signing_set {
                let seed: [u8; 32] = rand::Rng::gen(&mut rng);
                let y_i = MlDsa65::sample_y(&seed, 0);
                let ay_i = MlDsa65::mat_vec_mul(&a, &y_i);
                let lam = *lambdas.get(&pid).unwrap();
                for k in 0..6 {
                    for n in 0..N {
                        let contrib = if lam >= 0 {
                            ((ay_i.polys[k].coeffs[n] as u64 * lam as u64) % Q as u64) as u32
                        } else {
                            ((Q as i64 - ((ay_i.polys[k].coeffs[n] as i64 * (-lam)) % Q as i64))
                                as u64
                                % Q as u64) as u32
                        };
                        w_combined.polys[k].coeffs[n] =
                            ((w_combined.polys[k].coeffs[n] as u64 + contrib as u64) % Q as u64)
                                as u32;
                    }
                }
                shares.push(party_cef_share::<MlDsa65>(pid, &ay_i));
            }
            let (w1_cef, _) = coordinator_cef_combine::<MlDsa65>(&shares, &lambdas).unwrap();
            for k in 0..6 {
                for n in 0..N {
                    let (w1_direct, _) = decompose(w_combined.polys[k].coeffs[n], MlDsa65::GAMMA2);
                    assert_eq!(
                        w1_cef.polys[k].coeffs[n], w1_direct,
                        "CEF mismatch at k={}, n={}, set={:?}",
                        k, n, signing_set
                    );
                }
            }
        }
    }

    #[test]
    fn test_cef_accumulation_worst_case_overflow() {
        let signing_set: Vec<u32> = (1..=10).collect();
        let lambdas = build_lambda_map(&signing_set).unwrap();
        let max_lambda = lambdas.values().map(|&l| l.unsigned_abs()).max().unwrap();
        let alpha = MlDsa65::ALPHA as i128;
        let gamma2 = MlDsa65::GAMMA2 as i128;
        let worst = 10i128 * max_lambda as i128 * (15 * alpha + gamma2 - 1);
        assert!(
            worst < i128::MAX / 2 && worst > i128::MIN / 2,
            "CEF accumulation overflow risk: worst-case = {}",
            worst
        );
    }

    /// Audit fix: `lagrange_int` must not overflow for large honest-majority committees —
    /// the naive product-then-divide overflowed i128 at |S| ≈ 34, well under the range the
    /// tiny coefficient fits. The gcd-reduced form handles a 40-party set.
    #[test]
    fn lagrange_int_large_committee_no_overflow() {
        let s: Vec<u32> = (1..=40).collect();
        let sum: i64 = s.iter().map(|&pid| lagrange_int(pid, &s).unwrap()).sum();
        assert_eq!(sum, 1, "Σλ_i(0) = 1 must hold for a 40-party set");
        // Spot-check a known value: λ_1 for {1..T} is C(T-1,1)·(-1)^0-pattern; just confirm
        // it is a finite integer (no overflow/panic).
        assert!(lagrange_int(1, &s).is_ok());
    }

    /// Audit fix: duplicate party_ids in the combine set are double-counted into a wrong
    /// `w`; they must be a typed error (mirrors the Shamir `reconstruct` hardening).
    #[test]
    fn cef_combine_rejects_duplicate_ids() {
        let signing_set = vec![1u32, 2, 3];
        let lambdas = build_lambda_map(&signing_set).unwrap();
        let s1 = party_cef_share::<MlDsa65>(1, &MlDsa65::s2_zero());
        let dup = party_cef_share::<MlDsa65>(1, &MlDsa65::s2_zero());
        let s2 = party_cef_share::<MlDsa65>(2, &MlDsa65::s2_zero());
        assert!(
            matches!(
                coordinator_cef_combine::<MlDsa65>(&[s1, dup, s2], &lambdas),
                Err(TalusError::InvalidParameter(_))
            ),
            "duplicate party_id must be rejected"
        );
    }

    /// Panic hardening: a malformed/adversarial CEF share carrying a `party_id` that is
    /// NOT in the signing set (so it has no Lagrange coefficient) must be a typed error, not
    /// a panic in the combine loop (the earlier `.expect("missing lambda")`).
    #[test]
    fn cef_combine_rejects_a_share_from_outside_the_signing_set() {
        let signing_set = vec![1u32, 2, 3];
        let lambdas = build_lambda_map(&signing_set).unwrap();
        let rogue = party_cef_share::<MlDsa65>(99, &MlDsa65::s2_zero());
        let result = coordinator_cef_combine::<MlDsa65>(&[rogue], &lambdas);
        assert!(
            matches!(result, Err(TalusError::InvalidParameter(_))),
            "a share from outside the signing set must be a typed error, not a panic"
        );
    }
}

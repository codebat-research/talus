//! Shamir Nonce DKG — the core privacy mechanism of TALUS.
//!
//! Each party i generates a degree-(T-1) polynomial f_i(x) = ŷ_i + a_{i,1}·x + ...
//! where ŷ_i is short (bounded by γ₁/|S|) and a_{i,k} ~ Uniform(Z_q).

use crate::level::{MlDsaLevel, PolyVecOps};
use crate::params::{rand_mod_bound, rand_mod_q, N, Q};
use crate::ring::{mod_add, Poly};
use crate::sharing::PartyId;
use rand::Rng;

/// Party i's Shamir nonce polynomial for one signing session.
#[derive(Clone, Debug)]
pub struct NonceDkgPoly {
    pub party_id: PartyId,
    pub poly_coeffs: Vec<Vec<Poly>>, // [L][T]
    pub threshold: usize,
    pub l: usize,
}

/// Generate party i's nonce DKG polynomial.
pub fn generate_nonce_poly<P: MlDsaLevel>(
    party_id: PartyId,
    signing_set_size: u32,
    threshold: usize,
    rng: &mut impl Rng,
) -> NonceDkgPoly {
    let gamma1_share = P::GAMMA1 / signing_set_size;

    let mut poly_coeffs = Vec::with_capacity(P::L);
    for _l in 0..P::L {
        let mut coeffs = Vec::with_capacity(threshold);

        // Constant term: short, uniform in {-γ₁/|S|, …, γ₁/|S|}
        let mut y_hat = Poly::zero();
        let range = 2 * gamma1_share + 1;
        for c in &mut y_hat.coeffs {
            let val = rand_mod_bound(rng, range);
            *c = if val <= gamma1_share {
                val
            } else {
                Q - (val - gamma1_share)
            };
        }
        coeffs.push(y_hat);

        // Higher coefficients: UNIFORM over Z_q
        for _t in 1..threshold {
            let mut a = Poly::zero();
            for c in &mut a.coeffs {
                *c = rand_mod_q(rng);
            }
            coeffs.push(a);
        }
        poly_coeffs.push(coeffs);
    }

    NonceDkgPoly {
        party_id,
        poly_coeffs,
        threshold,
        l: P::L,
    }
}

/// Evaluate party i's polynomial at evaluation point x (party j's ID).
pub fn evaluate_at<P: MlDsaLevel>(poly: &NonceDkgPoly, eval_point: u32) -> P::S1Vec {
    let mut result = P::s1_zero();
    for l in 0..P::L {
        let degree = poly.poly_coeffs[l].len();
        let mut val = Poly::zero();
        for t in (0..degree).rev() {
            if t < degree - 1 {
                val.scalar_mul_inplace(eval_point);
            }
            for k in 0..N {
                val.coeffs[k] = mod_add(val.coeffs[k], poly.poly_coeffs[l][t].coeffs[k]);
            }
        }
        *result.poly_mut(l) = val;
    }
    result
}

/// Aggregate evaluations: y_j = Σ_{i∈S} f_i(j)
pub fn aggregate_nonce_shares<P: MlDsaLevel>(evaluations: &[P::S1Vec]) -> P::S1Vec {
    let mut result = P::s1_zero();
    for eval in evaluations {
        for l in 0..P::L {
            let rp = result.poly_mut(l);
            let ep = eval.poly(l);
            for k in 0..N {
                rp.coeffs[k] = mod_add(rp.coeffs[k], ep.coeffs[k]);
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::{MlDsa65, MlDsaLevel};
    use crate::ring::mod_mul;
    use crate::sharing::lagrange_coefficient;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    fn verify_dkg_reconstruction<P: MlDsaLevel>(
        threshold: usize,
        signing_set: &[PartyId],
        rng: &mut ChaCha20Rng,
    ) {
        let n = signing_set.len() as u32;
        let polys: Vec<_> = signing_set
            .iter()
            .map(|&pid| generate_nonce_poly::<P>(pid, n, threshold, rng))
            .collect();

        let nonce_shares: Vec<_> = signing_set
            .iter()
            .map(|&j| {
                let evals: Vec<_> = polys.iter().map(|p| evaluate_at::<P>(p, j)).collect();
                aggregate_nonce_shares::<P>(&evals)
            })
            .collect();

        // Expected: sum of constant terms
        let mut y_exp = P::s1_zero();
        for poly in &polys {
            for l in 0..P::L {
                for k in 0..N {
                    y_exp.poly_mut(l).coeffs[k] = mod_add(
                        y_exp.poly_mut(l).coeffs[k],
                        poly.poly_coeffs[l][0].coeffs[k],
                    );
                }
            }
        }

        // Reconstruct from any T shares
        let lambdas: Vec<u32> = signing_set
            .iter()
            .map(|&pid| lagrange_coefficient(pid, signing_set).unwrap())
            .collect();
        let mut y_rec = P::s1_zero();
        for (i, share) in nonce_shares.iter().enumerate() {
            for l in 0..P::L {
                for k in 0..N {
                    let c = mod_mul(share.poly(l).coeffs[k], lambdas[i]);
                    y_rec.poly_mut(l).coeffs[k] = mod_add(y_rec.poly_mut(l).coeffs[k], c);
                }
            }
        }

        for l in 0..P::L {
            for k in 0..N {
                assert_eq!(
                    y_rec.poly(l).coeffs[k],
                    y_exp.poly(l).coeffs[k],
                    "DKG mismatch at l={}, k={}, T={}, set={:?}",
                    l,
                    k,
                    threshold,
                    signing_set
                );
            }
        }
    }

    #[test]
    fn test_nonce_dkg_correctness() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        verify_dkg_reconstruction::<MlDsa65>(3, &[1, 2, 3], &mut rng);
    }

    #[test]
    fn test_nonce_dkg_various_thresholds() {
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        // T=2
        verify_dkg_reconstruction::<MlDsa65>(2, &[1, 2], &mut rng);
        verify_dkg_reconstruction::<MlDsa65>(2, &[1, 2, 3], &mut rng);
        // T=3
        verify_dkg_reconstruction::<MlDsa65>(3, &[1, 2, 3, 4, 5], &mut rng);
        // T=5
        verify_dkg_reconstruction::<MlDsa65>(5, &[1, 2, 3, 4, 5], &mut rng);
    }

    #[test]
    fn test_nonce_dkg_non_consecutive_ids() {
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        verify_dkg_reconstruction::<MlDsa65>(2, &[2, 5], &mut rng);
        verify_dkg_reconstruction::<MlDsa65>(3, &[1, 3, 5], &mut rng);
        verify_dkg_reconstruction::<MlDsa65>(3, &[2, 4, 6], &mut rng);
        verify_dkg_reconstruction::<MlDsa65>(3, &[5, 10, 15], &mut rng);
    }

    #[test]
    fn test_nonce_dkg_different_subsets_same_result() {
        // Different T-subsets of the same shares must reconstruct the same nonce
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let threshold = 3;
        let all_parties: Vec<u32> = vec![1, 2, 3, 4, 5];
        let n = all_parties.len() as u32;

        let polys: Vec<_> = all_parties
            .iter()
            .map(|&pid| generate_nonce_poly::<MlDsa65>(pid, n, threshold, &mut rng))
            .collect();

        let nonce_shares: Vec<_> = all_parties
            .iter()
            .map(|&j| {
                let evals: Vec<_> = polys.iter().map(|p| evaluate_at::<MlDsa65>(p, j)).collect();
                aggregate_nonce_shares::<MlDsa65>(&evals)
            })
            .collect();

        // Reconstruct from {1,2,3}
        let set1 = vec![1u32, 2, 3];
        let lam1: Vec<u32> = set1
            .iter()
            .map(|&pid| lagrange_coefficient(pid, &set1).unwrap())
            .collect();
        let mut y1 = <MlDsa65 as MlDsaLevel>::s1_zero();
        for (i, &pid) in set1.iter().enumerate() {
            let idx = (pid - 1) as usize;
            for l in 0..5 {
                for k in 0..N {
                    y1.poly_mut(l).coeffs[k] = mod_add(
                        y1.poly_mut(l).coeffs[k],
                        mod_mul(nonce_shares[idx].poly(l).coeffs[k], lam1[i]),
                    );
                }
            }
        }

        // Reconstruct from {1,3,5}
        let set2 = vec![1u32, 3, 5];
        let lam2: Vec<u32> = set2
            .iter()
            .map(|&pid| lagrange_coefficient(pid, &set2).unwrap())
            .collect();
        let mut y2 = <MlDsa65 as MlDsaLevel>::s1_zero();
        for (i, &pid) in set2.iter().enumerate() {
            let idx = (pid - 1) as usize;
            for l in 0..5 {
                for k in 0..N {
                    y2.poly_mut(l).coeffs[k] = mod_add(
                        y2.poly_mut(l).coeffs[k],
                        mod_mul(nonce_shares[idx].poly(l).coeffs[k], lam2[i]),
                    );
                }
            }
        }

        for l in 0..5 {
            for k in 0..N {
                assert_eq!(
                    y1.poly(l).coeffs[k],
                    y2.poly(l).coeffs[k],
                    "Different subsets give different reconstruction at l={}, k={}",
                    l,
                    k
                );
            }
        }
    }

    #[test]
    fn test_nonce_constant_term_bound() {
        // Constant term should be bounded by γ₁/|S|
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let signing_set_size = 3u32;
        let bound = MlDsa65::GAMMA1 / signing_set_size;
        for _ in 0..100 {
            let poly = generate_nonce_poly::<MlDsa65>(1, signing_set_size, 2, &mut rng);
            for l in 0..5 {
                for &c in &poly.poly_coeffs[l][0].coeffs {
                    let centered = if c > Q / 2 {
                        Q as i64 - c as i64
                    } else {
                        c as i64
                    };
                    assert!(
                        centered.unsigned_abs() <= bound as u64,
                        "constant term coeff {} exceeds bound {}",
                        centered,
                        bound
                    );
                }
            }
        }
    }
}

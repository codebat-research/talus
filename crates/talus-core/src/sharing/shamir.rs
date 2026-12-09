//! Shamir Secret Sharing over Z_q
//!
//! Implements (t, n)-threshold secret sharing using polynomial interpolation.
//! The secret is the constant term of a degree-(t-1) polynomial; evaluation
//! at points 1..n gives the shares.
//!
//! # Reference: TALUS paper §3 (Shamir Secret Sharing)

use super::{mod_add, mod_inverse, mod_mul, PartyId};
use crate::error::{Result, TalusError};
use crate::params::{rand_mod_q, Q};
use rand_chacha::ChaCha20Rng;

/// A single Shamir share (party_id, value) over Z_q.
#[derive(Clone, Debug)]
pub struct ShamirShare {
    pub party_id: PartyId,
    pub value: u32,
}

/// Shamir secret sharing scheme.
pub struct ShamirSharing {
    threshold: usize,
    num_parties: usize,
    rng: ChaCha20Rng,
}

impl ShamirSharing {
    pub fn new(threshold: usize, num_parties: usize, rng: ChaCha20Rng) -> Result<Self> {
        if threshold < 1 || threshold > num_parties {
            return Err(TalusError::InvalidParameter(
                "threshold must be in [1, num_parties]",
            ));
        }
        Ok(Self {
            threshold,
            num_parties,
            rng,
        })
    }

    /// Share a secret: f(0) = secret, f(1..=n) = shares.
    pub fn share(&mut self, secret: u32) -> Vec<ShamirShare> {
        let mut coeffs = vec![secret % Q];
        for _ in 1..self.threshold {
            coeffs.push(rand_mod_q(&mut self.rng));
        }
        (1..=(self.num_parties as u32))
            .map(|pid| ShamirShare {
                party_id: pid,
                value: eval_poly(&coeffs, pid),
            })
            .collect()
    }
}

fn eval_poly(coeffs: &[u32], x: u32) -> u32 {
    let mut res = 0u64;
    let mut xpow = 1u64;
    let x = x as u64;
    for &c in coeffs {
        res = (res + c as u64 * xpow) % Q as u64;
        xpow = (xpow * x) % Q as u64;
    }
    res as u32
}

/// Lagrange coefficient λ_i(0) = ∏_{j∈S, j≠i} (-j)/(i-j) mod q
///
/// Returns `Err(NoModularInverse)` if the denominator is zero mod q (should not
/// happen for distinct party IDs with id < q).
pub fn lagrange_coefficient(party_id: PartyId, signing_set: &[PartyId]) -> Result<u32> {
    let i = party_id as i64;
    let q = Q as i64;
    let mut num = 1i64;
    let mut den = 1i64;
    for &j in signing_set {
        if j == party_id {
            continue;
        }
        let jj = j as i64;
        num = (num * ((-jj % q + q) % q)) % q;
        den = (den * ((i - jj).rem_euclid(q))) % q;
    }
    let den_inv = mod_inverse(den as u32, Q).ok_or(TalusError::NoModularInverse)?;
    Ok(mod_mul(num as u32, den_inv))
}

/// Reconstruct the secret from a set of distinct shares by Lagrange interpolation at 0.
///
/// Robustness: the share set is validated before interpolation —
/// * `party_id = 0` is rejected: 0 is the secret's own evaluation point, never a share, and
///   admitting it silently corrupts the result;
/// * duplicate `party_id`s are rejected: a repeated id double-counts and reconstructs a wrong
///   secret while every Lagrange denominator stays non-zero (so the corruption is silent).
///
/// The caller supplies the reconstruction set and is responsible for its size: interpolation
/// through fewer than `threshold` genuine shares returns a well-formed but meaningless value
/// (this is intrinsic to Shamir — a plain share carries no threshold tag). Give exactly the
/// intended quorum's shares. The honest-majority `open_coeffs_checked` (see `dkg.rs`) adds the
/// over-determined consistency check when more than `threshold` shares are available.
pub fn reconstruct(shares: &[ShamirShare]) -> Result<u32> {
    let ids: Vec<PartyId> = shares.iter().map(|s| s.party_id).collect();
    if ids.contains(&0) {
        return Err(TalusError::InvalidParameter(
            "share party_id must be non-zero (0 is the secret's evaluation point)",
        ));
    }
    let mut sorted = ids.clone();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != ids.len() {
        return Err(TalusError::InvalidParameter(
            "duplicate share party_id in the reconstruction set",
        ));
    }
    let mut result = 0u32;
    for s in shares {
        let lam = lagrange_coefficient(s.party_id, &ids)?;
        result = mod_add(result, mod_mul(lam, s.value));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn test_share_reconstruct() {
        let rng = ChaCha20Rng::seed_from_u64(42);
        let mut ss = ShamirSharing::new(3, 5, rng).unwrap();
        let secret = 12345u32;
        let shares = ss.share(secret);
        let subset: Vec<_> = shares.iter().take(3).cloned().collect();
        assert_eq!(reconstruct(&subset).unwrap(), secret);
        let subset2 = vec![shares[1].clone(), shares[2].clone(), shares[4].clone()];
        assert_eq!(reconstruct(&subset2).unwrap(), secret);
    }

    /// Robustness: `reconstruct` refuses a `party_id = 0` and refuses duplicate ids
    /// (which would otherwise silently interpolate a WRONG secret) instead of returning a
    /// corrupted value.
    #[test]
    fn reconstruct_rejects_zero_and_duplicate_ids() {
        let rng = ChaCha20Rng::seed_from_u64(7);
        let mut ss = ShamirSharing::new(3, 5, rng).unwrap();
        let secret = 424_242u32;
        let shares = ss.share(secret);

        // Honest distinct set reconstructs exactly (the baseline).
        let good = vec![shares[0].clone(), shares[1].clone(), shares[2].clone()];
        assert_eq!(reconstruct(&good).unwrap(), secret);

        // id = 0 (the secret's own point) is refused.
        let with_zero = vec![
            ShamirShare {
                party_id: 0,
                value: shares[0].value,
            },
            shares[1].clone(),
            shares[2].clone(),
        ];
        assert!(
            matches!(
                reconstruct(&with_zero),
                Err(TalusError::InvalidParameter(_))
            ),
            "party_id 0 must be rejected"
        );

        // A duplicated share is refused rather than silently double-counted into a wrong
        // secret. (Every Lagrange denominator stays non-zero here, so without the guard the
        // corruption would be silent.)
        let dup = vec![shares[0].clone(), shares[0].clone(), shares[1].clone()];
        assert!(
            matches!(reconstruct(&dup), Err(TalusError::InvalidParameter(_))),
            "duplicate party_id must be rejected"
        );
    }

    #[test]
    fn test_lagrange_coefficients_sum_one() {
        let s = vec![1u32, 2, 3];
        let sum: u32 = s
            .iter()
            .map(|&pid| lagrange_coefficient(pid, &s).unwrap())
            .fold(0, mod_add);
        assert_eq!(sum, 1);
    }

    #[test]
    fn test_invalid_threshold() {
        let rng = ChaCha20Rng::seed_from_u64(42);
        assert!(ShamirSharing::new(0, 5, rng.clone()).is_err());
        assert!(ShamirSharing::new(6, 5, rng).is_err());
    }
}

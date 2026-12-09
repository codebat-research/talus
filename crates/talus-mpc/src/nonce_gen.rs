//! Nonce DKG (first preprocessing step).
//!
//! Each committee member `h in C` (|C| >= 2T-1) samples a degree-`(T-1)` sharing
//! polynomial `g_h` whose free term `yhat_h` is uniform on the restricted box
//! `[-gamma1/|C| + 1, gamma1/|C|]` per coefficient, and sends `g_h(i)` ONLY to the
//! signing quorum `i in S` (|S| = T). Each `i in S` stores
//! `yhat_i = sum_h g_h(i)`; the pooled nonce `y = sum_h yhat_h` is reconstructable
//! ONLY by `S` (quorum binding, Rem. nonce-lifecycle).
//!
//! Because each `yhat_h` lies in the `1/|C|`-scaled box, the |C|-party sum stays
//! inside the FIPS mask range `[-gamma1 + 1, gamma1]`; the summed nonce is the
//! Irwin-Hall distribution central to TALUS, and no single party ever holds `y`.

use std::collections::HashMap;

use rand::Rng;
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::{rand_mod_q, N, Q};
use talus_core::sharing::shamir::lagrange_coefficient;
use talus_core::sharing::PartyId;

/// A pooled nonce shared degree-`(T-1)` among a fixed signing quorum `S`.
pub struct PooledNonce<P: MlDsaLevel> {
    /// The quorum `S` this nonce is bound to (|S| = T).
    pub quorum: Vec<PartyId>,
    /// `yhat_i` for each `i in S` (the party's share of the pooled nonce). Only
    /// the quorum uses these, in online signing.
    pub shares: HashMap<PartyId, P::S1Vec>,
    /// Each committee member's OWN local contribution `yhat_h` (its private free
    /// term). Each `h` decomposes only its own `yhat_h` (decompose step) and VSS-deals the
    /// result; no party ever learns another party's `yhat_h`, and the aggregate
    /// `y = sum_h yhat_h` is never held by anyone. Exposed here for the reference's
    /// single-process CEF path, which consumes them only through per-`h` local
    /// decomposition, never as a cross-party aggregate.
    pub contributions: Vec<P::S1Vec>,
    /// Per-committee-member Shamir sharing of `yhat_h` over the FULL committee points
    /// `1..=|C|`, evaluated from the SAME polynomial `g_h` used for the quorum shares
    /// (NOT a fresh sharing). `contrib_shares[h][&j]` holds `g_h(j)` per coordinate.
    /// Binds the bounded-nonce range proof to the value carried downstream (committee binding): `n = |C| >=
    /// 2T-1` supplies the redundancy the correct-or-abort binding check needs.
    pub contrib_shares: Vec<HashMap<PartyId, P::S1Vec>>,
}

test_pub! {
    /// Run the nonce DKG over a committee of `committee_size` members, binding the
    /// pooled nonce to the signing quorum `quorum` (|quorum| = `threshold`).
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn nonce_dkg<P: MlDsaLevel>(
        committee_size: usize,
        quorum: &[PartyId],
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> PooledNonce<P> {
        assert!(
            committee_size >= 2 * threshold - 1,
            "committee needs |C| >= 2T-1"
        );
        assert_eq!(
            quorum.len(),
            threshold,
            "quorum size must equal the threshold"
        );

        // Restricted box [-bound+1, bound], bound = floor(gamma1/|C|): the |C|-party
        // sum then stays in [-gamma1+|C|, gamma1] ⊆ [-gamma1+1, gamma1].
        let bound = P::GAMMA1 / committee_size as u32;
        let span = 2 * bound; // number of admissible values in the box

        let mut shares: HashMap<PartyId, P::S1Vec> =
            quorum.iter().map(|&i| (i, P::s1_zero())).collect();
        // Each committee member's OWN contribution yhat_h (its private local value).
        let mut contributions: Vec<P::S1Vec> = (0..committee_size).map(|_| P::s1_zero()).collect();
        // Per-member committee sharing of yhat_h from the SAME g_h (the committee-binding input).
        let mut contrib_shares: Vec<HashMap<PartyId, P::S1Vec>> = (0..committee_size)
            .map(|_| {
                (1..=committee_size as u32)
                    .map(|j| (j, P::s1_zero()))
                    .collect()
            })
            .collect();

        // Evaluate a polynomial at point x (mod q).
        let eval = |poly: &[u32], x: u32| -> u32 {
            let mut val = 0u64;
            let mut xp = 1u64;
            for &a in poly {
                val = (val + a as u64 * xp) % Q as u64;
                xp = (xp * x as u64) % Q as u64;
            }
            val as u32
        };

        for h in 0..committee_size {
            for l in 0..P::L {
                for c in 0..N {
                    // yhat_h coefficient, uniform on [-bound+1, bound], centered mod q.
                    let r = rng.gen_range(0..span) as i64;
                    let centered = r - (bound as i64 - 1); // in [-bound+1, bound]
                    let free = ((centered % Q as i64 + Q as i64) % Q as i64) as u32;
                    contributions[h].poly_mut(l).coeffs[c] = free;

                    // degree-(threshold-1) sharing polynomial with free term `free`.
                    let mut poly = vec![free];
                    for _ in 1..threshold {
                        poly.push(rand_mod_q(rng));
                    }

                    // Accumulate g_h(i) into yhat_i for each i in S (the quorum aggregate).
                    for &i in quorum {
                        let s = shares.get_mut(&i).unwrap();
                        let cur = s.poly(l).coeffs[c] as u64;
                        s.poly_mut(l).coeffs[c] = ((cur + eval(&poly, i) as u64) % Q as u64) as u32;
                    }
                    // Store the per-member committee sharing g_h(j) for j in 1..=|C|
                    // (the SAME g_h — not a fresh sharing).
                    for j in 1..=committee_size as u32 {
                        contrib_shares[h].get_mut(&j).unwrap().poly_mut(l).coeffs[c] = eval(&poly, j);
                    }
                }
            }
        }

        PooledNonce {
            quorum: quorum.to_vec(),
            shares,
            contributions,
            contrib_shares,
        }
    }
}

/// Reconstruct the pooled nonce `y = G(0)` from the quorum's shares (Lagrange at
/// `0` over `S`). Only the bound quorum `S` can do this.
pub fn reconstruct_nonce<P: MlDsaLevel>(pooled: &PooledNonce<P>) -> P::S1Vec {
    let ids = &pooled.quorum;
    let lams: Vec<u32> = ids
        .iter()
        .map(|&i| lagrange_coefficient(i, ids).unwrap())
        .collect();
    let mut y = P::s1_zero();
    for l in 0..P::L {
        for c in 0..N {
            let mut acc = 0u64;
            for (k, &i) in ids.iter().enumerate() {
                let sh = pooled.shares[&i].poly(l).coeffs[c] as u64;
                acc = (acc + lams[k] as u64 * sh) % Q as u64;
            }
            y.poly_mut(l).coeffs[c] = acc as u32;
        }
    }
    y
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use talus_core::level::MlDsa65;

    fn centered(v: u32) -> i64 {
        if v > Q / 2 {
            v as i64 - Q as i64
        } else {
            v as i64
        }
    }

    #[test]
    fn pooled_nonce_reconstructs_in_range_bound_to_quorum() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let quorum: Vec<PartyId> = vec![1, 2, 3];
        let committee = 5; // |C| = 2T-1
        let pooled = nonce_dkg::<MlDsa65>(committee, &quorum, 3, &mut rng);

        // Quorum binding: shares exist exactly for S.
        assert_eq!(pooled.quorum, quorum);
        let mut keys: Vec<_> = pooled.shares.keys().copied().collect();
        keys.sort();
        assert_eq!(keys, quorum);

        // The pooled nonce reconstructs from S and lies in the FIPS mask range
        // [-gamma1+1, gamma1] (the summed-nonce property).
        let y = reconstruct_nonce::<MlDsa65>(&pooled);
        let g1 = MlDsa65::GAMMA1 as i64;
        let mut saw_pos = false;
        let mut saw_neg = false;
        for l in 0..MlDsa65::L {
            for c in 0..N {
                let v = centered(y.poly(l).coeffs[c]);
                assert!(
                    v > -g1 && v <= g1,
                    "pooled nonce coeff {v} outside [-gamma1+1, gamma1]"
                );
                if v > 0 {
                    saw_pos = true;
                }
                if v < 0 {
                    saw_neg = true;
                }
            }
        }
        assert!(
            saw_pos && saw_neg,
            "pooled nonce looks degenerate (all one sign)"
        );
    }

    #[test]
    fn pooled_nonce_equals_sum_of_contributions() {
        // Boundary invariant: the reconstructed pooled nonce is EXACTLY the sum of
        // the per-committee-member contributions yhat_h — no hidden aggregate, and
        // the Lagrange reconstruction faithfully realizes the summed (Irwin-Hall)
        // nonce. This is what lets the decompose step decompose each yhat_h locally and still have
        // the combined w1 be HighBits(A · Σ yhat_h).
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let quorum: Vec<PartyId> = vec![2, 4, 5];
        let committee = 5;
        let pooled = nonce_dkg::<MlDsa65>(committee, &quorum, 3, &mut rng);
        assert_eq!(pooled.contributions.len(), committee);

        let y = reconstruct_nonce::<MlDsa65>(&pooled);
        for l in 0..MlDsa65::L {
            for c in 0..N {
                let mut sum = 0u64;
                for h in 0..committee {
                    sum += pooled.contributions[h].poly(l).coeffs[c] as u64;
                }
                assert_eq!(
                    (sum % Q as u64) as u32,
                    y.poly(l).coeffs[c],
                    "pooled nonce != sum of contributions at (l={l}, c={c})"
                );
            }
        }
    }

    #[test]
    fn different_quorum_gets_independent_binding() {
        // Two DKG runs to disjoint-ish quorums produce independent bound nonces;
        // each reconstructs only from its own quorum.
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        let s_a: Vec<PartyId> = vec![1, 2, 3];
        let s_b: Vec<PartyId> = vec![3, 4, 5];
        let a = nonce_dkg::<MlDsa65>(5, &s_a, 3, &mut rng);
        let b = nonce_dkg::<MlDsa65>(5, &s_b, 3, &mut rng);
        assert_eq!(a.quorum, s_a);
        assert_eq!(b.quorum, s_b);
        let ya = reconstruct_nonce::<MlDsa65>(&a);
        let yb = reconstruct_nonce::<MlDsa65>(&b);
        // Independent draws → different pooled nonces.
        assert_ne!(ya.poly(0).coeffs, yb.poly(0).coeffs);
    }
}

//! Proactive share refresh for TALUS-MPC (reshare-of-zero).
//!
//! # What this is
//!
//! Rotates the Shamir *shares* of the signing key without touching the key
//! itself. Each party contributes a fresh degree-`(T-1)` sharing of the value
//! **zero**; every party adds the sub-shares it receives to its own key share.
//! Because each contributed polynomial has a zero constant term, their sum is a
//! sharing of `0`, so the reconstructed secret `s1` (and hence `t = A·s1 + s2`
//! and the public key `pk = (rho, t1)`) is **unchanged** — only the share values
//! move to a fresh degree-`(T-1)` polynomial. This is the classic proactive
//! secret-sharing reshare-of-zero of Herzberg, Jarecki, Krawczyk, Yung,
//! *"Proactive Secret Sharing Or: How to Cope with Perpetual Leakage"*
//! (CRYPTO 1995, "HJKY95").
//!
//! # Paper mapping
//!
//! The TALUS paper describes this mechanism in the cap-placement discussion,
//! in its discussion of the signing-lifetime cap and key rotation:
//! *"Re-randomising the sharing without changing `pk` (proactive refresh, which
//! resists a mobile adversary) keeps `s1` fixed..."*, and the refreshed object is
//! the degree-`(T-1)` Shamir sharing held over **all** `N` points (Appendix,
//! "Consequence (S1)": *"the key is Shamir-shared degree-(T-1) over all N
//! points"*). The paper deliberately discharges the *signing-lifetime cap* by
//! key **rotation** (a fresh `pk`), not by refresh: proactive refresh resists a
//! **mobile adversary** (one that corrupts different parties in different epochs)
//! but does not reset the per-key signature cap, because the key itself is unchanged. This
//! module implements the refresh mechanism itself.
//!
//! # Note on "Protocol 10"
//!
//! In the key-generation construction, `Pi_Rand[S_eta]` ("Protocol 10") is the *key-generation* secret-shared rejection sampler,
//! **not** the share refresh. The paper states the proactive-refresh property
//! (mobile-adversary resistance, `pk` unchanged, `s1` fixed) but does not pin a
//! bespoke refresh protocol, so — per the standard practice it names — we
//! implement the canonical HJKY95 reshare-of-zero over the existing degree-`(T-1)`
//! sharing on the `N` party points.
//!
//! # Scope in this reference
//!
//! The dealer-free DKG (`keygen.rs`) threshold-shares BOTH `s1` and `s2` across the `N`
//! signer states (`MpcSignerState.{s1_share, s2_share}`); the coordinator holds only the
//! public `pk`. Refresh therefore rotates BOTH the `s1` shares (L polys) and the `s2` shares
//! (K polys) with independent reshares-of-zero — leaving the reconstructed `(s1, s2)`, and
//! thus `pk`, byte-identical. Rotating `s2` too is required by the mobile-adversary model:
//! `s2_share` is genuine secret-key material, so leaving it on its original polynomial
//! forever would let an adversary that visits `T` parties across epochs recover `s2`.
//!
//! Like the rest of this single-process reference (cf. the "PoC" notes in
//! `preprocess.rs`), the refresh runs the honest reshare-of-zero without a
//! verifiable-commitment layer: the online signing path reconstructs `z` by
//! Lagrange and never consults a commitment. A fully verifiable refresh would
//! have each party VSS-commit to its zero-reshare polynomial and check those before
//! accepting the refresh; that verification sits on the same reshare-of-zero implemented here.
//!
//! # Erasure (mobile-adversary model)
//!
//! HJKY95 requires each party to **erase**, at the end of an epoch, both its old
//! share and all refresh randomness (the reshare polynomials and the sub-shares
//! it produced/received); otherwise a mobile adversary that visits the party in
//! two epochs could stitch old and new state together. In this single-process
//! reference the old share is overwritten in place, and every reshare polynomial
//! and sub-share buffer is zeroized (`zeroize`) once consumed.

use anyhow::{ensure, Result};
use rand_chacha::ChaCha20Rng;
use talus_core::{
    level::{MlDsaLevel, PolyVecOps},
    params::{rand_mod_q, N},
    ring::{mod_add, Poly},
};
use zeroize::Zeroize;

use crate::keygen::MpcSignerState;

/// One source party's reshare-of-zero polynomials, `[dim][T]` coefficients with
/// `coeffs[i][0] == 0` (the zero constant term that keeps the secret fixed). `dim` is the
/// number of secret polynomials in the vector being refreshed (`L` for `s1`, `K` for `s2`).
///
/// Holds refresh randomness, so it is zeroized on drop (erasure step).
struct ZeroReshare {
    /// Indexed `[i][t]`: the `t`-th coefficient of the `i`-th secret polynomial.
    coeffs: Vec<Vec<Poly>>,
}

impl ZeroReshare {
    /// Sample a fresh degree-`(threshold-1)` sharing of the zero vector (`dim` polynomials):
    /// each constant term is the zero polynomial, the `threshold-1` higher coefficients are
    /// uniform over `Z_q`.
    fn sample(dim: usize, threshold: usize, rng: &mut ChaCha20Rng) -> Self {
        let mut coeffs = Vec::with_capacity(dim);
        for _ in 0..dim {
            let mut poly_coeffs = Vec::with_capacity(threshold);
            // Constant term ≡ 0  →  this is a *sharing of zero*: reconstruction
            // (f(0)) is unchanged when it is added to an existing sharing.
            poly_coeffs.push(Poly::zero());
            // Higher coefficients uniform over Z_q  →  the fresh randomness that
            // rotates the shares off the old polynomial.
            for _t in 1..threshold {
                let mut a = Poly::zero();
                for c in &mut a.coeffs {
                    *c = rand_mod_q(rng);
                }
                poly_coeffs.push(a);
            }
            coeffs.push(poly_coeffs);
        }
        Self { coeffs }
    }

    /// Evaluate the reshare polynomials at point `x` (a target party's ID), coefficient-wise
    /// via Horner's rule — the `dim` sub-share polynomials destined for that party.
    fn eval_at(&self, x: u32) -> Vec<Poly> {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for poly_coeffs in &self.coeffs {
            let degree = poly_coeffs.len();
            let mut val = Poly::zero();
            for t in (0..degree).rev() {
                if t < degree - 1 {
                    val.scalar_mul_inplace(x);
                }
                for k in 0..N {
                    val.coeffs[k] = mod_add(val.coeffs[k], poly_coeffs[t].coeffs[k]);
                }
            }
            out.push(val);
        }
        out
    }
}

impl Drop for ZeroReshare {
    fn drop(&mut self) {
        for polys in &mut self.coeffs {
            for p in polys.iter_mut() {
                p.zeroize();
            }
        }
    }
}

/// Proactive refresh of the TALUS-MPC signing-key shares (HJKY95 reshare-of-zero).
///
/// Rotates every signer's `s1_share` in place onto a fresh degree-`(threshold-1)`
/// sharing polynomial while leaving the reconstructed secret `s1` — and therefore
/// the public key `pk` — unchanged. Party IDs are read from the signer states, so
/// non-consecutive IDs are handled. Refresh randomness and the pre-refresh share
/// values are erased (see the module-level "Erasure" note).
///
/// # Errors
/// Returns an error if the signer set is empty or `threshold` is not in
/// `[1, num_parties]` (honest-majority sizing is the caller's responsibility,
/// matching `dealer_free_keygen`).
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
pub fn refresh_shares<P: MlDsaLevel>(
    signers: &mut [MpcSignerState<P>],
    threshold: usize,
    rng: &mut ChaCha20Rng,
) -> Result<()> {
    let num_parties = signers.len();
    ensure!(num_parties >= 1, "refresh: empty signer set");
    ensure!(
        (1..=num_parties).contains(&threshold),
        "refresh: threshold {} out of range [1, {}]",
        threshold,
        num_parties
    );

    // Evaluation points are the parties' existing IDs; the refreshed sharing must
    // live on the very same points the key sharing already occupies.
    let points: Vec<u32> = signers.iter().map(|s| s.party_id).collect();

    // `delta_s1[j]` / `delta_s2[j]` accumulate the sum of all parties' sub-shares destined
    // for the j-th party — that party's total zero-share contribution this epoch, for the
    // `s1` (L polys) and `s2` (K polys) sharings respectively. Both `s1` and `s2` are genuine
    // degree-(T-1) sharings (`keygen.rs`), so BOTH must be rotated or a mobile adversary that
    // visits T parties across epochs would harvest T static `s2` shares and recover `s2`.
    let mut delta_s1: Vec<Vec<Poly>> = (0..num_parties).map(|_| vec![Poly::zero(); P::L]).collect();
    let mut delta_s2: Vec<Vec<Poly>> = (0..num_parties).map(|_| vec![Poly::zero(); P::K]).collect();

    // Pass 1 — s1 reshares (each party contributes one degree-(T-1) sharing of ZERO). This
    // pass consumes the RNG exactly as the s1-only refresh did, so the s1 share-set is stable.
    for _source in 0..num_parties {
        let reshare = ZeroReshare::sample(P::L, threshold, rng);
        for (j, &x) in points.iter().enumerate() {
            let mut sub = reshare.eval_at(x);
            for l in 0..P::L {
                for k in 0..N {
                    delta_s1[j][l].coeffs[k] = mod_add(delta_s1[j][l].coeffs[k], sub[l].coeffs[k]);
                }
            }
            for p in sub.iter_mut() {
                p.zeroize();
            }
        }
        drop(reshare); // erasure via Drop
    }

    // Pass 2 — s2 reshares (K polys), one per party.
    for _source in 0..num_parties {
        let reshare = ZeroReshare::sample(P::K, threshold, rng);
        for (j, &x) in points.iter().enumerate() {
            let mut sub = reshare.eval_at(x);
            for kk in 0..P::K {
                for k in 0..N {
                    delta_s2[j][kk].coeffs[k] =
                        mod_add(delta_s2[j][kk].coeffs[k], sub[kk].coeffs[k]);
                }
            }
            for p in sub.iter_mut() {
                p.zeroize();
            }
        }
        drop(reshare); // erasure via Drop
    }

    // Every party folds its aggregated zero-shares into BOTH key shares, in place. The OLD
    // share values are overwritten (erased) by this update.
    for (j, signer) in signers.iter_mut().enumerate() {
        for l in 0..P::L {
            let share = signer.s1_share.poly_mut(l);
            for k in 0..N {
                share.coeffs[k] = mod_add(share.coeffs[k], delta_s1[j][l].coeffs[k]);
            }
        }
        for kk in 0..P::K {
            let share = signer.s2_share.poly_mut(kk);
            for k in 0..N {
                share.coeffs[k] = mod_add(share.coeffs[k], delta_s2[j][kk].coeffs[k]);
            }
        }
    }

    // Erasure: drop the aggregated refresh randomness once it has been applied.
    for row in delta_s1.iter_mut().chain(delta_s2.iter_mut()) {
        for p in row.iter_mut() {
            p.zeroize();
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keygen::dealer_free_keygen;
    use rand::SeedableRng;
    use talus_core::level::MlDsa65;
    use talus_core::sharing::{lagrange_coefficient, mod_mul, PartyId};

    /// Coefficient-wise Lagrange reconstruction of the s1 vector from a quorum.
    fn reconstruct<P: MlDsaLevel>(shares: &[(PartyId, P::S1Vec)]) -> P::S1Vec {
        let ids: Vec<PartyId> = shares.iter().map(|(p, _)| *p).collect();
        let lambdas: Vec<u32> = ids
            .iter()
            .map(|&pid| lagrange_coefficient(pid, &ids).expect("valid party IDs"))
            .collect();
        let mut secret = P::s1_zero();
        for (i, (_, share)) in shares.iter().enumerate() {
            for l in 0..P::L {
                for k in 0..N {
                    let c = mod_mul(share.poly(l).coeffs[k], lambdas[i]);
                    let acc = secret.poly_mut(l);
                    acc.coeffs[k] = mod_add(acc.coeffs[k], c);
                }
            }
        }
        secret
    }

    fn s1_equal<P: MlDsaLevel>(a: &P::S1Vec, b: &P::S1Vec) -> bool {
        (0..P::L).all(|l| a.poly(l).coeffs == b.poly(l).coeffs)
    }

    fn quorum_shares(
        signers: &[MpcSignerState<MlDsa65>],
        set: &[PartyId],
    ) -> Vec<(PartyId, <MlDsa65 as MlDsaLevel>::S1Vec)> {
        set.iter()
            .map(|&pid| {
                let s = signers.iter().find(|s| s.party_id == pid).unwrap();
                (pid, s.s1_share.clone())
            })
            .collect()
    }

    #[test]
    fn reshare_of_zero_preserves_secret_but_rotates_shares() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let (_coord, mut signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);

        let before = quorum_shares(&signers, &[1, 2, 3]);
        let s1_before = reconstruct::<MlDsa65>(&before);
        let snapshot: Vec<_> = signers
            .iter()
            .map(|s| (s.party_id, s.s1_share.clone()))
            .collect();

        refresh_shares::<MlDsa65>(&mut signers, 3, &mut rng).expect("refresh");

        // Every share moved.
        for s in &signers {
            let old = &snapshot.iter().find(|(p, _)| *p == s.party_id).unwrap().1;
            assert!(
                !s1_equal::<MlDsa65>(&s.s1_share, old),
                "share {} unchanged",
                s.party_id
            );
        }
        // Secret is invariant, from two distinct quorums.
        let after_a = reconstruct::<MlDsa65>(&quorum_shares(&signers, &[1, 2, 3]));
        let after_b = reconstruct::<MlDsa65>(&quorum_shares(&signers, &[2, 4, 5]));
        assert!(s1_equal::<MlDsa65>(&s1_before, &after_a));
        assert!(s1_equal::<MlDsa65>(&s1_before, &after_b));
    }

    /// Audit fix: refresh must ALSO rotate the `s2` shares (a mobile adversary that visits T
    /// parties across epochs would otherwise harvest T static `s2` shares). Confirms every
    /// `s2` share moved and the reconstructed `s2` is invariant across two distinct quorums.
    #[test]
    fn refresh_rotates_and_preserves_s2_too() {
        use talus_core::level::PolyVecOps;
        let recon_s2 = |signers: &[MpcSignerState<MlDsa65>],
                        set: &[PartyId]|
         -> <MlDsa65 as MlDsaLevel>::S2Vec {
            let lambdas: Vec<u32> = set
                .iter()
                .map(|&pid| lagrange_coefficient(pid, set).unwrap())
                .collect();
            let mut secret = MlDsa65::s2_zero();
            for (i, &pid) in set.iter().enumerate() {
                let s = signers.iter().find(|s| s.party_id == pid).unwrap();
                for kk in 0..MlDsa65::K {
                    for k in 0..N {
                        let c = mod_mul(s.s2_share.poly(kk).coeffs[k], lambdas[i]);
                        let acc = secret.poly_mut(kk);
                        acc.coeffs[k] = mod_add(acc.coeffs[k], c);
                    }
                }
            }
            secret
        };
        let s2_eq = |x: &<MlDsa65 as MlDsaLevel>::S2Vec, y: &<MlDsa65 as MlDsaLevel>::S2Vec| {
            (0..MlDsa65::K).all(|kk| x.poly(kk).coeffs == y.poly(kk).coeffs)
        };

        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let (_coord, mut signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);
        let s2_before = recon_s2(&signers, &[1, 2, 3]);
        let snap: Vec<_> = signers
            .iter()
            .map(|s| (s.party_id, s.s2_share.clone()))
            .collect();

        refresh_shares::<MlDsa65>(&mut signers, 3, &mut rng).expect("refresh");

        for s in &signers {
            let old = &snap.iter().find(|(p, _)| *p == s.party_id).unwrap().1;
            let moved = (0..MlDsa65::K).any(|kk| s.s2_share.poly(kk).coeffs != old.poly(kk).coeffs);
            assert!(moved, "s2 share {} was not rotated", s.party_id);
        }
        assert!(
            s2_eq(&s2_before, &recon_s2(&signers, &[1, 2, 3])),
            "s2 changed (quorum A)"
        );
        assert!(
            s2_eq(&s2_before, &recon_s2(&signers, &[2, 4, 5])),
            "s2 changed (quorum B)"
        );
    }

    #[test]
    fn rejects_bad_threshold() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let (_c, mut signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);
        assert!(refresh_shares::<MlDsa65>(&mut signers, 0, &mut rng).is_err());
        assert!(refresh_shares::<MlDsa65>(&mut signers, 6, &mut rng).is_err());
    }
}

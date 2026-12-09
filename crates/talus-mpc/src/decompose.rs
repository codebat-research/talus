//! Per-committee Decompose + VSS-deal (preprocessing).
//!
//! Each committee member `h` holds its OWN local contribution `yhat_h` (from the
//! nonce-DKG). Locally — no interaction — it computes its public-matrix image
//! `what_h = A · yhat_h`, decomposes it, as FIPS 204 `Decompose` does, into `(w_{1,h}, r_{0,h})`
//! (`alpha = 2·gamma2`), then **VSS-deals** both parts to the committee as
//! independent degree-`(T-1)` Shamir sharings.
//!
//! ## Security boundary (why VSS-deal, not broadcast)
//! `h` is entitled to know its own `yhat_h`, `what_h`, `w_{1,h}`, `r_{0,h}` (it
//! sampled `yhat_h`). Dealing makes each part `T`-private: no OTHER party learns
//! `h`'s `r_{0,h}`, and — crucially — the **aggregate** low part
//! `r0 = sum_h r_{0,h}` is never reconstructed. Only the masked aggregate `B`
//! (one-time-padded by `sum_h rho_h`) is ever opened. Revealing an individual
//! `r_{0,h}` or the raw aggregate `r0` would leak information about the nonce (the
//! carry channel); keeping them shared is the carry-privacy invariant. The high
//! parts `w_{1,h}` are shared for the on-shares carry combination (CEF), never
//! opened until the final combined `w1` (online, key-independent).
//!
//! Because `HighBits` does not distribute over the sum
//! (`HighBits(A·sum yhat_h) != sum HighBits(A·yhat_h)`), the per-`h` decompositions
//! cannot simply be added — the missing carry is exactly what the CEF
//! recovers on shares. This brick only produces the per-`h` shared inputs the CEF
//! consumes.

use std::collections::HashMap;

use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;
use talus_core::sharing::PartyId;

/// FLOOR Decompose of a `S2Vec` : `w_{1,h} = ⌊ŵ_h/α⌋` and
/// `r_{0,h} = ŵ_h mod α ∈ [0,α)` — NOT the FIPS-centered `Decompose`. The CEF
/// (Lemma reconstruction) sums `S_r = Σ r_{0,h}` (floor residues) and
/// `S_H = Σ w_{1,h}` (floor highs), applying the FIPS centering bit `δ` only at the
/// end; so the per-`h` split must be the floor split.
fn floor_decompose_vec<P: MlDsaLevel>(w: &P::S2Vec, alpha: u32) -> (P::S2Vec, P::S2Vec) {
    let mut w1 = P::s2_zero();
    let mut r0 = P::s2_zero();
    for i in 0..P::K {
        for c in 0..N {
            let v = w.poly(i).coeffs[c];
            w1.poly_mut(i).coeffs[c] = v / alpha;
            r0.poly_mut(i).coeffs[c] = v % alpha;
        }
    }
    (w1, r0)
}

use crate::dkg::share_coeffs;

/// The VSS-dealt Decompose outputs for one committee member `h`.
pub struct DealtDecomp<P: MlDsaLevel> {
    /// `[w_{1,h}]`: degree-`(T-1)` Shamir shares of the high part, keyed by committee
    /// member id. Combined on shares in the CEF; never opened here.
    pub w1_shares: HashMap<PartyId, P::S2Vec>,
    /// `[r_{0,h}]`: degree-`(T-1)` Shamir shares of the low part. `T`-private and
    /// NEVER opened individually — only the masked aggregate `B` opens.
    pub r0_shares: HashMap<PartyId, P::S2Vec>,
}

/// VSS-deal a `S2Vec` to the committee `{1..=committee_size}` as a fresh degree-
/// `(T-1)` Shamir sharing (one independent sharing polynomial per coefficient).
/// A child RNG is drawn from `rng` so successive deals are independent yet the whole
/// run stays deterministic.
fn deal_s2vec<P: MlDsaLevel>(
    v: &P::S2Vec,
    committee_size: usize,
    threshold: usize,
    rng: &mut ChaCha20Rng,
) -> Result<HashMap<PartyId, P::S2Vec>> {
    let coeffs: Vec<[u32; N]> = (0..P::K).map(|i| v.poly(i).coeffs).collect();
    let child = ChaCha20Rng::seed_from_u64(rng.next_u64());
    let shares = share_coeffs(&coeffs, threshold, committee_size, child)?;
    let mut map = HashMap::with_capacity(shares.len());
    for ps in shares {
        let mut sv = P::s2_zero();
        for i in 0..P::K {
            sv.poly_mut(i).coeffs = ps.polys[i];
        }
        map.insert(ps.party_id, sv);
    }
    Ok(map)
}

test_pub! {
    /// For each committee member's contribution `yhat_h`, compute
    /// `(w_{1,h}, r_{0,h}) = Decompose(A · yhat_h, alpha)` and VSS-deal both to the
    /// committee `{1..=committee_size}` at degree `T-1`.
    ///
    /// Returns one [`DealtDecomp`] per contribution, in committee order.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn decompose_and_deal<P: MlDsaLevel>(
        contributions: &[P::S1Vec],
        a_matrix: &P::AMatrix,
        committee_size: usize,
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<DealtDecomp<P>>> {
        let alpha = P::ALPHA as u32;
        let mut out = Vec::with_capacity(contributions.len());
        for yhat_h in contributions {
            let what_h = P::mat_vec_mul(a_matrix, yhat_h);
            let (w1_h, r0_h) = floor_decompose_vec::<P>(&what_h, alpha);
            out.push(DealtDecomp {
                w1_shares: deal_s2vec::<P>(&w1_h, committee_size, threshold, rng)?,
                r0_shares: deal_s2vec::<P>(&r0_h, committee_size, threshold, rng)?,
            });
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dkg::{open_coeffs, PartyShare};
    use talus_core::level::MlDsa65;
    use talus_core::params::Q;

    /// Reconstruct a shared `S2Vec` from a chosen subset of committee ids by
    /// degree-`(T-1)` Lagrange (F_Open with no consistency check).
    fn reconstruct(shares: &HashMap<PartyId, MlDsa65Vec>, ids: &[PartyId]) -> Vec<[u32; N]> {
        let ps: Vec<PartyShare> = ids
            .iter()
            .map(|&id| PartyShare {
                party_id: id,
                polys: (0..MlDsa65::K)
                    .map(|i| shares[&id].poly(i).coeffs)
                    .collect(),
            })
            .collect();
        open_coeffs(&ps).unwrap()
    }

    type MlDsa65Vec = <MlDsa65 as MlDsaLevel>::S2Vec;

    fn setup() -> (
        Vec<DealtDecomp<MlDsa65>>,
        Vec<MlDsa65Vec>,
        <MlDsa65 as MlDsaLevel>::AMatrix,
    ) {
        use crate::nonce_gen::nonce_dkg;
        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let committee = 5usize;
        let threshold = 3usize;
        let quorum: Vec<PartyId> = vec![1, 2, 3];
        let pooled = nonce_dkg::<MlDsa65>(committee, &quorum, threshold, &mut rng);

        let rho = [7u8; 32];
        let a = MlDsa65::expand_a(&rho);
        // Reference: direct Decompose(A · yhat_h) per h (what the shares must equal).
        let direct: Vec<MlDsa65Vec> = pooled
            .contributions
            .iter()
            .map(|y| {
                let w = MlDsa65::mat_vec_mul(&a, y);
                floor_decompose_vec::<MlDsa65>(&w, MlDsa65::ALPHA as u32).0 // floor w1 reference
            })
            .collect();

        let dealt = decompose_and_deal::<MlDsa65>(
            &pooled.contributions,
            &a,
            committee,
            threshold,
            &mut rng,
        )
        .unwrap();
        (dealt, direct, a)
    }

    #[test]
    fn high_and_low_reconstruct_to_the_exact_decompose() {
        use crate::nonce_gen::nonce_dkg;
        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let committee = 5usize;
        let threshold = 3usize;
        let quorum: Vec<PartyId> = vec![1, 2, 3];
        let pooled = nonce_dkg::<MlDsa65>(committee, &quorum, threshold, &mut rng);
        let rho = [7u8; 32];
        let a = MlDsa65::expand_a(&rho);

        let dealt = decompose_and_deal::<MlDsa65>(
            &pooled.contributions,
            &a,
            committee,
            threshold,
            &mut rng,
        )
        .unwrap();

        let alpha = MlDsa65::ALPHA;
        for (h, dd) in dealt.iter().enumerate() {
            let what_h = MlDsa65::mat_vec_mul(&a, &pooled.contributions[h]);
            let (w1_ref, r0_ref) = floor_decompose_vec::<MlDsa65>(&what_h, alpha as u32);

            // [w_{1,h}] and [r_{0,h}] reconstruct to the exact FLOOR Decompose output
            // (⌊ŵ/α⌋, ŵ mod α), the floor decomposition.
            let w1_rec = reconstruct(&dd.w1_shares, &[1, 2, 3]);
            let r0_rec = reconstruct(&dd.r0_shares, &[1, 2, 3]);
            for i in 0..MlDsa65::K {
                assert_eq!(
                    w1_rec[i],
                    w1_ref.poly(i).coeffs,
                    "w1 mismatch h={h} poly={i}"
                );
                assert_eq!(
                    r0_rec[i],
                    r0_ref.poly(i).coeffs,
                    "r0 mismatch h={h} poly={i}"
                );
                // Floor Decompose invariant: w1·α + r0 == ŵ exactly (r0 ∈ [0,α), ŵ < q).
                for c in 0..N {
                    let lhs = w1_rec[i][c] as u64 * alpha + r0_rec[i][c] as u64;
                    assert_eq!(
                        lhs as u32,
                        what_h.poly(i).coeffs[c],
                        "Decompose invariant broke h={h} poly={i} coeff={c}"
                    );
                }
            }
        }
        let _ = Q;
    }

    #[test]
    fn any_threshold_subset_reconstructs_the_same_value() {
        let (dealt, direct, _a) = setup();
        // A degree-(T-1) sharing is well defined: two DIFFERENT T-subsets of the
        // committee reconstruct the identical high part.
        for (h, dd) in dealt.iter().enumerate() {
            let via_123 = reconstruct(&dd.w1_shares, &[1, 2, 3]);
            let via_345 = reconstruct(&dd.w1_shares, &[3, 4, 5]);
            for i in 0..MlDsa65::K {
                assert_eq!(via_123[i], via_345[i], "subset disagreement h={h} poly={i}");
                assert_eq!(
                    via_123[i],
                    direct[h].poly(i).coeffs,
                    "wrong high value h={h}"
                );
            }
        }
    }

    #[test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn fewer_than_threshold_shares_do_not_reveal_the_secret() {
        let (dealt, direct, _a) = setup();
        // T-privacy test: T-1 shares under-determine the degree-(T-1) sharing, so
        // interpolating at 0 through only T-1 points yields a value that does NOT
        // match the secret high part (for at least some coefficient).
        let dd = &dealt[0];
        let with_2 = reconstruct(&dd.w1_shares, &[1, 2]); // only T-1 = 2 shares
        let mut differs = false;
        for i in 0..MlDsa65::K {
            if with_2[i] != direct[0].poly(i).coeffs {
                differs = true;
                break;
            }
        }
        assert!(
            differs,
            "T-1 shares reproduced the secret — sharing is not T-private"
        );
    }
}

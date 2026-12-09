//! Open the masked aggregate `B` (preprocessing).
//!
//! `B = sum_h ([r_{0,h}] + [rho_h])` is the ONE value the offline preprocess opens.
//! Both summands are degree-`(T-1)` Shamir sharings (the decompose step deals `[r_{0,h}]`, the mask step
//! deals the full-stripe `[rho_h]`), so `[B]` is their linear combination, opened
//! by `F_Open` with a consistency check (`dkg::open_coeffs_checked`): reconstruct from
//! `T` shares, then verify every remaining committee share lies on the same
//! degree-`(T-1)` polynomial. A corrupt share is detected and the opening aborts (the reported
//! id is a diagnostic, not an attribution);
//! honest majority guarantees `>= T` good shares.
//!
//! ## Security boundary — carry-privacy
//! Only `B` is ever reconstructed. The individual `r_{0,h}` and `rho_h`, and the
//! raw aggregate low part `r0 = sum_h r_{0,h}`, are NEVER opened. Because each
//! `rho_h` is a full-stripe `U[0, alpha)`, `B mod alpha` one-time-pads `r0`
//! — so opening `B` reveals nothing about the nonce's low bits (the carry channel).
//! `B` itself is exactly what the CEF needs: its stripe index `floor(B/alpha)`
//! and residue `B mod alpha` feed the on-shares carry recovery.

use std::collections::HashMap;

use talus_core::error::{Result, TalusError};
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::sharing::PartyId;

use crate::dkg::{open_coeffs_checked, PartyShare};

/// `F_Open` the masked aggregate `B = sum_h ([r_{0,h}] + [rho_h])` with
/// a consistency check (abort). Each input is a per-committee-member list; entry `h` maps a
/// committee id to that member's degree-`(T-1)` `S2Vec` share of the value.
///
/// Sums, per party, all `r_{0,h}` and `rho_h` shares into one aggregate share, then
/// reconstructs by degree-`(T-1)` interpolation, verifying every extra committee
/// share (honest-majority detect, not error correction). Returns the opened `B`
/// (`K·N` coefficients over `Z_q`) or `InconsistentShares(party)` on a corrupt share.
pub fn open_b<P: MlDsaLevel>(
    r0_shares: &[HashMap<PartyId, P::S2Vec>],
    rho_shares: &[HashMap<PartyId, P::S2Vec>],
    threshold: usize,
) -> Result<Vec<[u32; N]>> {
    // Committee ids, from the first r0 sharing (all sharings cover the committee).
    let mut parties: Vec<PartyId> = r0_shares
        .first()
        .map(|m| m.keys().copied().collect())
        .unwrap_or_default();
    parties.sort_unstable();

    // Robustness: every sharing must cover every committee id. A corrupt/short dealer that
    // omits a party would otherwise panic the aggregator (`sh[&i]`); instead report the
    // omitting sharing's missing party as an inconsistent share (abort).
    for sh in r0_shares.iter().chain(rho_shares.iter()) {
        for &i in &parties {
            if !sh.contains_key(&i) {
                return Err(TalusError::InconsistentShares(i));
            }
        }
    }

    // Per party: aggregate share = sum over h of [r_{0,h}](party) + [rho_h](party).
    let mut per_party: Vec<PartyShare> = parties
        .iter()
        .map(|&i| PartyShare {
            party_id: i,
            polys: vec![[0u32; N]; P::K],
        })
        .collect();
    for (slot, &i) in parties.iter().enumerate() {
        for k in 0..P::K {
            for c in 0..N {
                let mut acc = 0u64;
                for sh in r0_shares {
                    acc += sh[&i].poly(k).coeffs[c] as u64;
                }
                for sh in rho_shares {
                    acc += sh[&i].poly(k).coeffs[c] as u64;
                }
                per_party[slot].polys[k][c] = (acc % Q as u64) as u32;
            }
        }
    }

    // F_Open with a consistency check (abort): only B is reconstructed.
    open_coeffs_checked(&per_party, threshold)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dkg::share_coeffs;
    use rand::{RngCore, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::MlDsa65;

    type V = <MlDsa65 as MlDsaLevel>::S2Vec;

    /// Deal a known `S2Vec` as a degree-`(T-1)` sharing over parties `1..=n`.
    fn deal(v: &V, threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> HashMap<PartyId, V> {
        let coeffs: Vec<[u32; N]> = (0..MlDsa65::K).map(|k| v.poly(k).coeffs).collect();
        let child = ChaCha20Rng::seed_from_u64(rng.next_u64());
        let shares = share_coeffs(&coeffs, threshold, n, child).unwrap();
        let mut m = HashMap::new();
        for ps in shares {
            let mut sv = MlDsa65::s2_zero();
            for k in 0..MlDsa65::K {
                sv.poly_mut(k).coeffs = ps.polys[k];
            }
            m.insert(ps.party_id, sv);
        }
        m
    }

    fn rand_vec(rng: &mut ChaCha20Rng) -> V {
        let mut v = MlDsa65::s2_zero();
        for k in 0..MlDsa65::K {
            for c in 0..N {
                v.poly_mut(k).coeffs[c] = rng.next_u32() % Q;
            }
        }
        v
    }

    #[test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn b_equals_sum_of_r0_and_rho() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        // Three committee members' r0_h and rho_h (known plaintext for the check).
        let r0: Vec<V> = (0..3).map(|_| rand_vec(&mut rng)).collect();
        let rho: Vec<V> = (0..3).map(|_| rand_vec(&mut rng)).collect();
        let r0_sh: Vec<_> = r0.iter().map(|v| deal(v, threshold, n, &mut rng)).collect();
        let rho_sh: Vec<_> = rho
            .iter()
            .map(|v| deal(v, threshold, n, &mut rng))
            .collect();

        let b = open_b::<MlDsa65>(&r0_sh, &rho_sh, threshold).unwrap();

        // B == sum_h (r0_h + rho_h) mod q, coordinate-wise.
        for k in 0..MlDsa65::K {
            for c in 0..N {
                let mut want = 0u64;
                for h in 0..3 {
                    want += r0[h].poly(k).coeffs[c] as u64 + rho[h].poly(k).coeffs[c] as u64;
                }
                assert_eq!(b[k][c], (want % Q as u64) as u32, "B wrong at ({k},{c})");
            }
        }
        // Carry-privacy sanity: the opened B is the masked aggregate, not any single
        // member's low part (rho masks it) — B differs from every r0_h.
        assert!(
            r0.iter().any(|v| b[0][0] != v.poly(0).coeffs[0]),
            "B collapsed onto an individual r0_h"
        );
    }

    #[test]
    fn corrupt_share_is_detected_and_blamed() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        let r0: Vec<V> = (0..2).map(|_| rand_vec(&mut rng)).collect();
        let rho: Vec<V> = (0..2).map(|_| rand_vec(&mut rng)).collect();
        let r0_sh: Vec<_> = r0.iter().map(|v| deal(v, threshold, n, &mut rng)).collect();
        let mut rho_sh: Vec<_> = rho
            .iter()
            .map(|v| deal(v, threshold, n, &mut rng))
            .collect();

        // Corrupt party 4's share of rho_0 (flip one coefficient).
        let s = rho_sh[0].get_mut(&4).unwrap();
        s.poly_mut(0).coeffs[0] ^= 1;

        let err = open_b::<MlDsa65>(&r0_sh, &rho_sh, threshold).unwrap_err();
        match err {
            talus_core::error::TalusError::InconsistentShares(p) => {
                assert_eq!(p, 4, "wrong party id reported");
            }
            other => panic!("expected InconsistentShares, got {other:?}"),
        }
    }

    /// Audit fix (panic-hardening): a sharing that OMITS a committee party (a corrupt/short
    /// dealer, or mismatched membership) must be reported as an inconsistent share, not panic
    /// the aggregator on the `sh[&i]` index.
    #[test]
    fn missing_party_share_is_blamed_not_panicked() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        let r0: Vec<V> = (0..2).map(|_| rand_vec(&mut rng)).collect();
        let rho: Vec<V> = (0..2).map(|_| rand_vec(&mut rng)).collect();
        let r0_sh: Vec<_> = r0.iter().map(|v| deal(v, threshold, n, &mut rng)).collect();
        let mut rho_sh: Vec<_> = rho
            .iter()
            .map(|v| deal(v, threshold, n, &mut rng))
            .collect();

        // A short dealer: rho_0's sharing is missing party 3.
        rho_sh[0].remove(&3);

        match open_b::<MlDsa65>(&r0_sh, &rho_sh, threshold).unwrap_err() {
            talus_core::error::TalusError::InconsistentShares(p) => {
                assert_eq!(p, 3, "the omitted party must be reported");
            }
            other => panic!("expected InconsistentShares(3), got {other:?}"),
        }
    }
}

//! TALUS-MPC KeyGen — dealer-free distributed key generation .
//!
//! Faithful to Quorus Protocol 5 `Key generation` (GEN), realized in the
//! `(F_Coin, F_Rand, F_Open)`-hybrid model (see the paper's key-generation appendix). GEN
//! performs NO secure multiplication: it is
//!   1. `rho <- F_Coin`  (public coin);
//!   2. `[[s1]] <- F_Rand[S_eta]`, `[[s2]] <- F_Rand[S_eta]`  (dealer-free,
//!      secret-shared rejection sampling, coefficients uniform on `[-eta, eta]` — [`crate::f_rand`]);
//!   3. `[[t]] = A[[s1]] + [[s2]]`, computed LOCALLY (public-matrix linear map,
//!      degree-`(T-1)` in and out);
//!   4. `t <- F_Open([[t]])` with an honest-majority consistency check (abort on failure, no attribution)
//!      ([`crate::dkg::open_coeffs_checked`]);
//!   5. `pk = (rho, t1)`.
//!
//! [`dealer_free_keygen`] computes every party's part in one process; its gates are semi-honest. Only
//! the opening of `t` is consistency-checked. This module
//! makes no security claim of its own; the README ("Limits") lists the assumptions and the
//! model (honest majority, static corruption, abort without identification) under
//! which the scheme is analysed. Shortness of `s1,s2` is enforced by the rejection sampling itself, so
//! the DKG realization needs no separate range proof.
//!
//! The only secret-dependent value opened is the noisy MLWE `t = A*s1 + s2`; no
//! per-party `A*s1` image is ever formed, and the coordinator holds no secret key
//! material.

use rand::Rng;
use rand_chacha::ChaCha20Rng;
use talus_core::{
    level::{MlDsaLevel, PolyVecOps},
    mldsa::power2round,
    params::{N, Q},
    sharing::PartyId,
    types::ThresholdPublicKey,
};
use zeroize::Zeroize;

use crate::dkg::{open_coeffs_checked, PartyShare};
use crate::f_rand::rand_s_eta_batch;

/// State held by the MPC coordinator — public data only (no secret key material).
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct MpcCoordinatorState<P: MlDsaLevel> {
    pub pk: ThresholdPublicKey<P>,
    pub threshold: usize,
    pub num_parties: usize,
}

impl<P: MlDsaLevel> std::fmt::Debug for MpcCoordinatorState<P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MpcCoordinatorState")
            .field("pk", &"<public key>")
            .field("threshold", &self.threshold)
            .field("num_parties", &self.num_parties)
            .finish()
    }
}

/// State held by a signer — its degree-`(T-1)` Shamir shares of `s1` and `s2`
/// (each `T`-private), zeroized on drop.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct MpcSignerState<P: MlDsaLevel> {
    pub party_id: PartyId,
    pub s1_share: P::S1Vec,
    pub s2_share: P::S2Vec,
    pub pk: ThresholdPublicKey<P>,
}

impl<P: MlDsaLevel> Drop for MpcSignerState<P> {
    fn drop(&mut self) {
        self.s1_share.zeroize();
        self.s2_share.zeroize();
    }
}

impl<P: MlDsaLevel> std::fmt::Debug for MpcSignerState<P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MpcSignerState")
            .field("party_id", &self.party_id)
            .field("s1_share", &"<REDACTED>")
            .field("s2_share", &"<REDACTED>")
            .finish()
    }
}

/// Run TALUS-MPC dealer-free KeyGen (Protocol 5 GEN). Requires honest majority
/// (`num_parties >= 2*threshold - 1`), the setting the paper's MPC profile assumes.
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
pub fn dealer_free_keygen<P: MlDsaLevel>(
    threshold: usize,
    num_parties: usize,
    rng: &mut ChaCha20Rng,
) -> (MpcCoordinatorState<P>, Vec<MpcSignerState<P>>) {
    assert!(threshold >= 1 && threshold <= num_parties);
    assert!(
        num_parties >= 2 * threshold - 1,
        "dealer-free DKG needs honest majority: num_parties >= 2*threshold - 1"
    );

    // ── (1) F_Coin: public rho, then A = ExpandA(rho). ──
    let mut seed = [0u8; 32];
    rng.fill(&mut seed);
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };
    let mut hasher = Shake256::default();
    hasher.update(&seed);
    hasher.update(&[P::K as u8, P::L as u8]);
    let mut rho = [0u8; 32];
    hasher.finalize_xof().read(&mut rho);
    let a_matrix = P::expand_a(&rho);

    // ── (2) F_Rand[S_eta]: dealer-free per-coefficient sharings of s1 and s2. ──
    let s1_coeffs = rand_s_eta_batch(P::ETA, P::L * N, threshold, num_parties, rng)
        .expect("F_Rand[S_eta] for s1");
    let s2_coeffs = rand_s_eta_batch(P::ETA, P::K * N, threshold, num_parties, rng)
        .expect("F_Rand[S_eta] for s2");

    // Reassemble each party's polyvec share from the per-coefficient sharings.
    let mut s1_shares: Vec<P::S1Vec> = (0..num_parties).map(|_| P::s1_zero()).collect();
    for l in 0..P::L {
        for c in 0..N {
            let coeff_sh = &s1_coeffs[l * N + c];
            for (j, party) in s1_shares.iter_mut().enumerate() {
                party.poly_mut(l).coeffs[c] = coeff_sh[j].value;
            }
        }
    }
    let mut s2_shares: Vec<P::S2Vec> = (0..num_parties).map(|_| P::s2_zero()).collect();
    for k in 0..P::K {
        for c in 0..N {
            let coeff_sh = &s2_coeffs[k * N + c];
            for (j, party) in s2_shares.iter_mut().enumerate() {
                party.poly_mut(k).coeffs[c] = coeff_sh[j].value;
            }
        }
    }

    // ── (3) Locally compute [[t]] = A[[s1]] + [[s2]] (public-matrix linear map). ──
    let t_party_shares: Vec<PartyShare> = (0..num_parties)
        .map(|j| {
            let as1 = P::mat_vec_mul(&a_matrix, &s1_shares[j]);
            let polys: Vec<[u32; N]> = (0..P::K)
                .map(|i| {
                    let mut row = [0u32; N];
                    for c in 0..N {
                        row[c] = ((as1.poly(i).coeffs[c] as u64
                            + s2_shares[j].poly(i).coeffs[c] as u64)
                            % Q as u64) as u32;
                    }
                    row
                })
                .collect();
            PartyShare {
                party_id: (j + 1) as PartyId,
                polys,
            }
        })
        .collect();

    // ── (4) F_Open([[t]]) with an honest-majority consistency check (abort, no attribution). ──
    let t_raw =
        open_coeffs_checked(&t_party_shares, threshold).expect("F_Open(t) consistency check");
    let mut t = P::s2_zero();
    for i in 0..P::K {
        t.poly_mut(i).coeffs = t_raw[i];
    }

    // ── (5) (t1, t0) = Power2Round(t); pk = (rho, t1). ──
    let mut t1 = P::s2_zero();
    let mut t0 = P::s2_zero();
    for i in 0..P::K {
        for c in 0..N {
            let (hi, lo) = power2round(t.poly(i).coeffs[c], P::D);
            t1.poly_mut(i).coeffs[c] = hi;
            t0.poly_mut(i).coeffs[c] = lo;
        }
    }
    let pk = ThresholdPublicKey::<P> {
        rho,
        t: t.clone(),
        t1,
        t0,
    };

    let signer_states: Vec<MpcSignerState<P>> = (0..num_parties)
        .map(|j| MpcSignerState {
            party_id: (j + 1) as PartyId,
            s1_share: s1_shares[j].clone(),
            s2_share: s2_shares[j].clone(),
            pk: pk.clone(),
        })
        .collect();
    let coordinator = MpcCoordinatorState::<P> {
        pk,
        threshold,
        num_parties,
    };

    (coordinator, signer_states)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use talus_core::level::MlDsa65;

    #[test]
    fn dealer_free_keygen_shares_a_valid_key() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let (coord, signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);
        assert_eq!(coord.pk.to_bytes().len(), 1952);
        assert_eq!(signers.len(), 5);
        for s in &signers {
            assert_eq!(s.s1_share.poly(0).coeffs.len(), N);
            assert_eq!(s.s2_share.poly(0).coeffs.len(), N);
        }
    }
}

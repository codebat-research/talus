//! Key-secrecy tests — key secrecy of KeyGen .
//!
//! Paper guarantee (key-generation appendix): the DKG's only secret-dependent open
//! is the noisy MLWE value `t = A·s1 + s2`; no single party holds the noise-free
//! image `A·s1`, and no single party holds `s2` in the clear.
//!
//! History: on the earlier trusted-dealer keygen these were RED (the coordinator held
//! cleartext `s2` and the published `A·s1` Feldman image). After the dealer-free DKG
//! restructure — coordinator holds only public data, no `A·s1` image is ever formed,
//! and both `s1` and `s2` are degree-`(T-1)` Shamir-shared — they are GREEN.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_mpc::dkg::{open_coeffs, PartyShare};
use talus_mpc::{dealer_free_keygen, MpcSignerState};

/// Reconstruct `s1` (raw coeffs) from a threshold subset of signer `s1_share`s.
fn reconstruct_s1<P: MlDsaLevel>(signers: &[MpcSignerState<P>], set: &[usize]) -> Vec<[u32; N]> {
    let shares: Vec<PartyShare> = set
        .iter()
        .map(|&i| PartyShare {
            party_id: signers[i].party_id,
            polys: (0..P::L)
                .map(|l| signers[i].s1_share.poly(l).coeffs)
                .collect(),
        })
        .collect();
    open_coeffs(&shares).expect("reconstruct s1")
}

/// Reconstruct `s2` (raw coeffs) from a threshold subset of signer `s2_share`s.
fn reconstruct_s2<P: MlDsaLevel>(signers: &[MpcSignerState<P>], set: &[usize]) -> Vec<[u32; N]> {
    let shares: Vec<PartyShare> = set
        .iter()
        .map(|&i| PartyShare {
            party_id: signers[i].party_id,
            polys: (0..P::K)
                .map(|k| signers[i].s2_share.poly(k).coeffs)
                .collect(),
        })
        .collect();
    open_coeffs(&shares).expect("reconstruct s2")
}

#[test]
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
fn t_p0_coordinator_holds_no_noise_free_as1() {
    let mut rng = ChaCha20Rng::seed_from_u64(1);
    let (coord, signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);
    let a = MlDsa65::expand_a(&coord.pk.rho);

    // Test-harness privilege: reconstruct the true key from a threshold subset.
    let s1_raw = reconstruct_s1::<MlDsa65>(&signers, &[0, 1, 2]);
    let s2_raw = reconstruct_s2::<MlDsa65>(&signers, &[0, 1, 2]);
    let mut s1 = MlDsa65::s1_zero();
    for l in 0..MlDsa65::L {
        s1.poly_mut(l).coeffs = s1_raw[l];
    }
    let as1 = MlDsa65::mat_vec_mul(&a, &s1);

    // The coordinator holds ONLY the public, noisy t = A·s1 + s2. Confirm its only
    // A·s-shaped value (pk.t) equals A·s1 + s2 (reconstruction sound) and DIFFERS
    // from the noise-free image A·s1 — i.e. s2 is genuinely secret, never dropped.
    let mut differs_from_image = false;
    for k in 0..MlDsa65::K {
        for n in 0..N {
            let t_kn = coord.pk.t.poly(k).coeffs[n];
            let as1_kn = as1.poly(k).coeffs[n];
            let s2_kn = s2_raw[k][n];
            assert_eq!(
                t_kn,
                ((as1_kn as u64 + s2_kn as u64) % Q as u64) as u32,
                "reconstruction: t must equal A*s1 + s2"
            );
            if t_kn != as1_kn {
                differs_from_image = true;
            }
        }
    }
    assert!(
        differs_from_image,
        "SECURITY (K-invariant): pk.t equals the noise-free A*s1 (s2 vanished!). \
         The DKG must keep s2 secret-shared so no single party can form A*s1."
    );
}

#[test]
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
fn t_p0_dkg_shares_reconstruct_key() {
    let mut rng = ChaCha20Rng::seed_from_u64(2);
    let (coord, signers) = dealer_free_keygen::<MlDsa65>(3, 5, &mut rng);
    let a = MlDsa65::expand_a(&coord.pk.rho);

    // Two disjoint-ish threshold subsets reconstruct the SAME s1 and s2.
    let s1_a = reconstruct_s1::<MlDsa65>(&signers, &[0, 1, 2]);
    let s1_b = reconstruct_s1::<MlDsa65>(&signers, &[1, 3, 4]);
    assert_eq!(s1_a, s1_b, "s1 is not a consistent threshold sharing");
    let s2_a = reconstruct_s2::<MlDsa65>(&signers, &[0, 1, 2]);
    let s2_b = reconstruct_s2::<MlDsa65>(&signers, &[1, 3, 4]);
    assert_eq!(s2_a, s2_b, "s2 is not a consistent threshold sharing");

    // The shared key reconstructs to the public key: A*s1 + s2 == t.
    let mut s1 = MlDsa65::s1_zero();
    for l in 0..MlDsa65::L {
        s1.poly_mut(l).coeffs = s1_a[l];
    }
    let as1 = MlDsa65::mat_vec_mul(&a, &s1);
    for k in 0..MlDsa65::K {
        for n in 0..N {
            let recon_t = ((as1.poly(k).coeffs[n] as u64 + s2_a[k][n] as u64) % Q as u64) as u32;
            assert_eq!(recon_t, coord.pk.t.poly(k).coeffs[n], "A*s1 + s2 != t");
        }
    }
}

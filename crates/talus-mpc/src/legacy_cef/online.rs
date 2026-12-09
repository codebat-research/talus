//! The coordinator of the single-process CEF path: combines the partial responses of one
//! preprocessed entry (`MpcPreprocessedNonce`) into an ML-DSA signature.
//!
//! **What.** [`mpc_online_sign`] checks the entry's `w1` opening, combines the `z_i` with
//! Lagrange coefficients, checks the norm and the hints, and verifies the signature (FIPS 204).
//!
//! **How to use.** Legacy: only with the CEF path of [`crate::legacy_cef`] (its preprocessing
//! output). The protocol path combines responses in `crate::protocol::online::aggregate`.
//!
//! **How it works.** As `protocol::online::aggregate`, on an entry that holds `w1` in the clear.

use std::collections::HashMap;
use talus_core::{
    level::{MlDsaLevel, PolyVecOps},
    mldsa::{high_bits, sample_challenge_poly},
    params::{N, Q},
    sharing::{lagrange_coefficient, PartyId},
    types::{compute_challenge_hash, ThresholdSignature},
};

use crate::keygen::MpcCoordinatorState;
use crate::legacy_cef::preprocess::MpcPreprocessedNonce;

/// Result of MPC online signing.
pub enum MpcSignResult<P: MlDsaLevel> {
    Success(ThresholdSignature<P>),
    ZBoundFail,
    HintFail,
    /// Mandatory post-signing verification failed (FIPS 204 §5.2).
    VerifyFail,
}

/// Coordinator aggregates z shares and produces the final signature.
pub fn mpc_online_sign<P: MlDsaLevel>(
    nonce: &MpcPreprocessedNonce<P>,
    message: &[u8],
    z_shares: &HashMap<PartyId, P::S1Vec>,
    coordinator: &MpcCoordinatorState<P>,
) -> MpcSignResult<P> {
    let signing_set = &nonce.signing_set;

    // ── Online Round 1: open the offline commitment to w1 and verify it
    // (anti-rushing / anti-equivocation). Only after this is w1 used for c.
    if !crate::w1_commit::verify_w1_opening::<P>(&nonce.w1, &nonce.w1_opening, &nonce.com_w1) {
        return MpcSignResult::VerifyFail;
    }
    let w1_opened = &nonce.w1;

    let c_tilde = compute_challenge_hash::<P>(w1_opened, message, &coordinator.pk);
    let c_poly = sample_challenge_poly(c_tilde.as_ref(), P::TAU);

    // A malformed signing_set (duplicate or non-invertible ids) has no Lagrange
    // coefficients; fail closed rather than panic (the set rides inside the nonce).
    let mut lambdas: Vec<u32> = Vec::with_capacity(signing_set.len());
    for &pid in signing_set {
        match lagrange_coefficient(pid, signing_set) {
            Ok(lam) => lambdas.push(lam),
            Err(_) => return MpcSignResult::VerifyFail,
        }
    }

    let mut z = P::s1_zero();
    for (i, &pid) in signing_set.iter().enumerate() {
        let z_i = match z_shares.get(&pid) {
            Some(zi) => zi,
            None => return MpcSignResult::ZBoundFail,
        };
        let lam = lambdas[i] as u64;
        for l in 0..P::L {
            let zip = z_i.poly(l);
            let zp = z.poly_mut(l);
            for n in 0..N {
                let contrib = ((zip.coeffs[n] as u64 * lam) % Q as u64) as u32;
                zp.coeffs[n] = ((zp.coeffs[n] as u64 + contrib as u64) % Q as u64) as u32;
            }
        }
    }

    if !z.check_norm(P::GAMMA1 - P::BETA) {
        return MpcSignResult::ZBoundFail;
    }

    let a_matrix = P::expand_a(&coordinator.pk.rho);
    let az = P::mat_vec_mul(&a_matrix, &z);

    let mut hints = Vec::new();
    for i in 0..P::K {
        let ct1_poly = coordinator.pk.t1.poly(i).mul_ntt(&c_poly);

        for j in 0..N {
            let ct1_2d = (((ct1_poly.coeffs[j] as u64) << P::D) % Q as u64) as u32;
            let r_val =
                ((az.poly(i).coeffs[j] as u64 + Q as u64 - ct1_2d as u64) % Q as u64) as u32;
            let r_high = high_bits(r_val, P::GAMMA2);
            let w1_j = nonce.w1.poly(i).coeffs[j];
            if r_high != w1_j {
                hints.push((i, j));
            }
        }
    }

    if hints.len() > P::OMEGA {
        return MpcSignResult::HintFail;
    }

    // Mandatory verification: never release an unverified signature (paper §6)
    let sig = ThresholdSignature::new(c_tilde, z, hints);
    if !sig.verify(&coordinator.pk, message) {
        return MpcSignResult::VerifyFail;
    }

    MpcSignResult::Success(sig)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keygen::dealer_free_keygen;
    use crate::legacy_cef::preprocess::preprocess_one;
    use crate::sign::compute_partial_response_mpc;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};

    /// Level-generic end-to-end gate: keygen → REAL preprocess (lazy, one nonce at a
    /// time — the BCC pre-filter makes discarded nonces cheap) → challenge → z_i →
    /// mpc_online_sign → the signature verifies under the STOCK FIPS-204 verifier.
    fn run_sign<P: MlDsaLevel>(seed: u64) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (coord, signers) = dealer_free_keygen::<P>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let message = b"TALUS MPC test";

        // Try nonces until one clears BCC + signing rejection and verifies.
        for _ in 0..80 {
            let nonce = match preprocess_one::<P>(&coord, &signing_set, &mut rng) {
                Some(n) => n,
                None => continue, // BCC-fail: discard, draw another (cheap)
            };
            // Time ONLY the online sign (Round 1 challenge + Round 2 z_i + aggregate
            // + verify) — the user-facing latency, distinct from the offline preprocess.
            let t = std::time::Instant::now();
            let c_tilde = compute_challenge_hash::<P>(&nonce.w1, message, &coord.pk);
            let c_poly = sample_challenge_poly(c_tilde.as_ref(), P::TAU);
            let mut z_shares: HashMap<PartyId, _> = HashMap::new();
            for &pid in &signing_set {
                let signer = signers.iter().find(|s| s.party_id == pid).unwrap();
                let y_i = nonce.y_shares.get(&pid).unwrap();
                z_shares.insert(pid, compute_partial_response_mpc::<P>(signer, y_i, &c_poly));
            }
            if let MpcSignResult::Success(sig) =
                mpc_online_sign::<P>(&nonce, message, &z_shares, &coord)
            {
                let online_us = t.elapsed().as_micros();
                assert!(
                    sig.verify(&coord.pk, message),
                    "MPC signature failed stock FIPS-204 verify"
                );
                println!(
                    "TALUS-MPC sign+verify SUCCESS ({} bytes) — ONLINE sign latency = {} us ({:.3} ms)",
                    sig.to_bytes().len(),
                    online_us,
                    online_us as f64 / 1000.0
                );
                return;
            }
        }
        panic!("no verifying threshold signature within the attempt cap");
    }

    #[test]
    #[ignore = "real on-shares MPC preprocess is minutes/nonce; run on demand"]
    fn end_to_end_sign_ml_dsa_44() {
        run_sign::<MlDsa44>(42);
    }

    #[test]
    #[ignore = "real on-shares MPC preprocess is minutes/nonce; run on demand"]
    fn end_to_end_sign_ml_dsa_65() {
        run_sign::<MlDsa65>(65);
    }

    #[test]
    #[ignore = "real on-shares MPC preprocess is minutes/nonce; run on demand"]
    fn end_to_end_sign_ml_dsa_87() {
        run_sign::<MlDsa87>(87);
    }
}

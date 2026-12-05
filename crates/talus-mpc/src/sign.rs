//! TALUS-MPC Online Signing (2-round: Round 1 opens/echoes `w1`, Round 2 reveals `z_h`)

use std::collections::HashMap;
use talus_core::{
    level::{MlDsaLevel, PolyVecOps},
    mldsa::{high_bits, sample_challenge_poly},
    params::{N, Q},
    sharing::{lagrange_coefficient, PartyId},
    types::{compute_challenge_hash, ThresholdSignature},
};

use crate::{
    keygen::{MpcCoordinatorState, MpcSignerState},
    preprocess::MpcPreprocessedNonce,
};

/// Result of MPC online signing.
pub enum MpcSignResult<P: MlDsaLevel> {
    Success(ThresholdSignature<P>),
    ZBoundFail,
    HintFail,
    /// Mandatory post-signing verification failed (FIPS 204 §5.2).
    VerifyFail,
}

/// Anti-equivocation echo digest. Each signer hashes the Round-1 view it will
/// act on: the opened `w1`, the offline commitment `com` it verified `w1` against,
/// and the `message`. A malicious coordinator that sends a DIVERGENT `(w1, com,
/// message)` to different signers produces divergent digests, caught by
/// [`echo_agrees`] in the echo round (before any `z_i` is released).
pub fn echo_digest<P: MlDsaLevel>(w1: &P::S2Vec, com: &[u8; 32], message: &[u8]) -> [u8; 32] {
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };
    // Deterministic 32-byte fingerprint of w1 (commit_w1 with a fixed zero opening).
    let w1_fp = crate::w1_commit::commit_w1::<P>(w1, &[0u8; 32]);
    let mut h = Shake256::default();
    h.update(b"TALUS-echo\x00");
    h.update(com);
    h.update(&w1_fp);
    h.update(&(message.len() as u64).to_le_bytes());
    h.update(message);
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// The signing quorum agrees iff every signer's [`echo_digest`] is identical. A
/// single divergent view (equivocation) makes this false → abort before Round 2.
pub fn echo_agrees(digests: &[[u8; 32]]) -> bool {
    match digests.first() {
        None => false,
        Some(first) => digests.iter().all(|d| d == first),
    }
}

/// The exact accept condition a signer applies in the echo round: release `z_i`
/// ONLY if its OWN digest is present in the relayed set AND all digests agree.
/// This is robust against BOTH failure modes of a malicious coordinator:
///   * `w1`/com/message equivocation → the digests disagree ([`echo_agrees`] false);
///   * dropping or replacing this signer's echo → its own digest is absent
///     (`contains` false) even if the doctored set is internally self-consistent.
pub fn echo_admits(my_digest: &[u8; 32], digests: &[[u8; 32]]) -> bool {
    digests.contains(my_digest) && echo_agrees(digests)
}

/// Signer i computes z_i = y_i + c · s1_i.
pub fn compute_partial_response_mpc<P: MlDsaLevel>(
    signer: &MpcSignerState<P>,
    y_i: &P::S1Vec,
    c_poly: &talus_core::ring::Poly,
) -> P::S1Vec {
    let mut z_i = P::s1_zero();
    for l in 0..P::L {
        let cs1_l = signer.s1_share.poly(l).mul_ntt(c_poly);
        let yp = y_i.poly(l);
        let zp = z_i.poly_mut(l);
        for n in 0..N {
            zp.coeffs[n] =
                ((yp.coeffs[n] as u64 + cs1_l.coeffs[n] as u64) % Q as u64) as u32;
        }
    }
    z_i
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
                zp.coeffs[n] =
                    ((zp.coeffs[n] as u64 + contrib as u64) % Q as u64) as u32;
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
            let r_val = ((az.poly(i).coeffs[j] as u64 + Q as u64 - ct1_2d as u64) % Q as u64) as u32;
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
    use crate::{keygen::dealer_free_keygen, preprocess::preprocess_one};
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};

    /// Equivocation test (rigorous RED→GREEN): an equivocating coordinator feeds each signer
    /// its OWN internally-consistent `(w1, com, opening)` triple. The per-signer
    /// com-check (`verify_w1_opening`) passes for BOTH signers (so the com-check
    /// ALONE is insufficient — the RED), yet the two signers hold DIFFERENT `w1`.
    /// The echo round catches exactly this: the digests (which bind `w1` AND `com`)
    /// diverge (the GREEN), and honest agreement still passes.
    #[test]
    fn echo_catches_equivocation_that_com_check_alone_misses() {
        use crate::w1_commit::{commit_w1, verify_w1_opening};
        let msg = b"talus msg";

        // Two DISTINCT w1 values, each committed with its own opening.
        let mut w1_a = MlDsa44::s2_zero();
        w1_a.poly_mut(0).coeffs[0] = 5;
        let mut w1_b = MlDsa44::s2_zero();
        w1_b.poly_mut(0).coeffs[0] = 6;
        let op_a = [0xa1u8; 32];
        let op_b = [0xb2u8; 32];
        let com_a = commit_w1::<MlDsa44>(&w1_a, &op_a);
        let com_b = commit_w1::<MlDsa44>(&w1_b, &op_b);

        // RED: each signer's OWN com-check passes — the com-check alone does NOT
        // detect the cross-signer equivocation.
        assert!(verify_w1_opening::<MlDsa44>(&w1_a, &op_a, &com_a), "signer A com-check passes");
        assert!(verify_w1_opening::<MlDsa44>(&w1_b, &op_b, &com_b), "signer B com-check passes");
        assert_ne!(w1_a.poly(0).coeffs, w1_b.poly(0).coeffs, "the two signers hold different w1");

        // GREEN: the echo digests (binding w1 AND com) diverge → equivocation caught.
        let d_a = echo_digest::<MlDsa44>(&w1_a, &com_a, msg);
        let d_b = echo_digest::<MlDsa44>(&w1_b, &com_b, msg);
        assert_ne!(d_a, d_b, "echo digests must diverge on equivocation");
        assert!(!echo_agrees(&[d_a, d_b, d_a]), "the echo round must abort on equivocation");

        // Honest quorum (identical view) still agrees.
        assert!(echo_agrees(&[d_a, d_a, d_a]), "honest identical views must agree");

        // The signer's exact accept predicate `echo_admits` (inclusion AND agreement):
        assert!(echo_admits(&d_a, &[d_a, d_a, d_a]), "honest: my digest present + all agree");
        assert!(!echo_admits(&d_b, &[d_a, d_a, d_b]), "equivocation: digests disagree");
        // A coordinator that DROPS this signer's echo and relays a self-consistent set
        // is still caught — the signer's own digest is absent.
        assert!(!echo_admits(&d_b, &[d_a, d_a, d_a]), "dropped-echo attack: my digest absent");
        assert!(!echo_admits(&d_a, &[]), "empty set never admits");

        // A single-party equivocation on JUST the message or JUST the com is caught too.
        assert!(!echo_agrees(&[d_a, echo_digest::<MlDsa44>(&w1_a, &com_a, b"other")]));
        assert!(!echo_agrees(&[d_a, echo_digest::<MlDsa44>(&w1_a, &[0u8; 32], msg)]));
    }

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
            if let MpcSignResult::Success(sig) = mpc_online_sign::<P>(&nonce, message, &z_shares, &coord) {
                let online_us = t.elapsed().as_micros();
                assert!(sig.verify(&coord.pk, message), "MPC signature failed stock FIPS-204 verify");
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

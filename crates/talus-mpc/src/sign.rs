//! TALUS-MPC online signing helpers: the echo digest of Round 1 and the partial response
//! `z_i = y_i + c s1_i` of Round 2. The single-process coordinator of the CEF path,
//! `mpc_online_sign`, is in `crate::legacy_cef::online`.

use talus_core::{
    level::{MlDsaLevel, PolyVecOps},
    params::{N, Q},
};

use crate::keygen::MpcSignerState;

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
            zp.coeffs[n] = ((yp.coeffs[n] as u64 + cs1_l.coeffs[n] as u64) % Q as u64) as u32;
        }
    }
    z_i
}

#[cfg(test)]
mod tests {
    use super::*;
    use talus_core::level::MlDsa44;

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
        assert!(
            verify_w1_opening::<MlDsa44>(&w1_a, &op_a, &com_a),
            "signer A com-check passes"
        );
        assert!(
            verify_w1_opening::<MlDsa44>(&w1_b, &op_b, &com_b),
            "signer B com-check passes"
        );
        assert_ne!(
            w1_a.poly(0).coeffs,
            w1_b.poly(0).coeffs,
            "the two signers hold different w1"
        );

        // GREEN: the echo digests (binding w1 AND com) diverge → equivocation caught.
        let d_a = echo_digest::<MlDsa44>(&w1_a, &com_a, msg);
        let d_b = echo_digest::<MlDsa44>(&w1_b, &com_b, msg);
        assert_ne!(d_a, d_b, "echo digests must diverge on equivocation");
        assert!(
            !echo_agrees(&[d_a, d_b, d_a]),
            "the echo round must abort on equivocation"
        );

        // Honest quorum (identical view) still agrees.
        assert!(
            echo_agrees(&[d_a, d_a, d_a]),
            "honest identical views must agree"
        );

        // The signer's exact accept predicate `echo_admits` (inclusion AND agreement):
        assert!(
            echo_admits(&d_a, &[d_a, d_a, d_a]),
            "honest: my digest present + all agree"
        );
        assert!(
            !echo_admits(&d_b, &[d_a, d_a, d_b]),
            "equivocation: digests disagree"
        );
        // A coordinator that DROPS this signer's echo and relays a self-consistent set
        // is still caught — the signer's own digest is absent.
        assert!(
            !echo_admits(&d_b, &[d_a, d_a, d_a]),
            "dropped-echo attack: my digest absent"
        );
        assert!(!echo_admits(&d_a, &[]), "empty set never admits");

        // A single-party equivocation on JUST the message or JUST the com is caught too.
        assert!(!echo_agrees(&[
            d_a,
            echo_digest::<MlDsa44>(&w1_a, &com_a, b"other")
        ]));
        assert!(!echo_agrees(&[
            d_a,
            echo_digest::<MlDsa44>(&w1_a, &[0u8; 32], msg)
        ]));
    }
}

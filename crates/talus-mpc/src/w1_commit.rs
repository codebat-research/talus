//! B1 — two-round w1 handling: hiding-and-binding commitment to w1 (offline),
//! opened in online Round 1.
//!
//! If a cleartext w1 were stored in the pool and consumed directly online, an
//! adversary running the offline phase would see w1 before choosing the message (the ROS/commit-before-message
//! setting). Here we bind w1 to a ROM-hash commitment offline and open it only in
//! Round 1 (after mu). The commitment is w1 || opening under SHAKE-256 (32-byte
//! output); binding = collision resistance, hiding = the random 32-byte opening.
//!
//! Note (honest scope): this is the commit-then-open route. A genuinely
//! secret-shared `[w1]` opened in Round 1 (`w1_sharing_commit`) gives the same "hidden until Round 1"
//! property and is a separate, larger refinement. The commitment provides the
//! anti-rushing / anti-equivocation property.
//!
//! Scope of "hiding": hiding concerns what an observer learns from the COMMITMENT
//! alone. The current reference stores the plaintext w1 in every pool entry (each signer's
//! and the coordinator's export) before Round 1, and a commitment does not hide a value the
//! holder has already received. This note changes no behaviour and adopts no secret rows.
//!
//! Canonical inputs: `absorb_w1` packs coefficients by OR at 4 or 6 bits with no
//! range check, so a non-canonical w1 can pack to the same bytes as a legal one (e.g.
//! [16, 0] and [0, 1] at ML-DSA-65/87, [64, 0] and [0, 1] at ML-DSA-44).
//! `verify_w1_opening` therefore rejects any coefficient >= `P::W1_MAX` before hashing;
//! the encoding of legal values 0..W1_MAX-1 is unchanged.

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;

/// Serialize w1 exactly as the challenge hash packs it (4 or 6 bits/coeff),
/// so the commitment binds the same bytes the verifier reconstructs.
fn absorb_w1<P: MlDsaLevel>(hasher: &mut Shake256, w1: &P::S2Vec) {
    let w1_bits = if P::W1_MAX <= 16 { 4u32 } else { 6u32 };
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for i in 0..P::K {
        let poly = w1.poly(i);
        for &c in &poly.coeffs {
            bit_buf |= (c as u64) << bits_in_buf;
            bits_in_buf += w1_bits;
            while bits_in_buf >= 8 {
                hasher.update(&[bit_buf as u8]);
                bit_buf >>= 8;
                bits_in_buf -= 8;
            }
        }
    }
    let _ = N;
    if bits_in_buf > 0 {
        hasher.update(&[bit_buf as u8]);
    }
}

/// Offline: commit to w1 with a random 32-byte opening. Returns the 32-byte
/// commitment. Domain-separated with a "TALUS-w1-commit" prefix.
pub fn commit_w1<P: MlDsaLevel>(w1: &P::S2Vec, opening: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Shake256::default();
    hasher.update(b"TALUS-w1-commit\x00");
    absorb_w1::<P>(&mut hasher, w1);
    hasher.update(opening);
    let mut com = [0u8; 32];
    hasher.finalize_xof().read(&mut com);
    com
}

/// Online Round 1: verify that an opened (w1, opening) matches the committed
/// value. A malicious coordinator that equivocates w1 (or reuses a different
/// opening) fails this check.
pub fn verify_w1_opening<P: MlDsaLevel>(w1: &P::S2Vec, opening: &[u8; 32], com: &[u8; 32]) -> bool {
    // only canonical HighBits values 0..W1_MAX-1, checked on all K*N coefficients
    // BEFORE packing, so an out-of-range value cannot alias a legal w1 (no masking).
    for i in 0..P::K {
        if w1.poly(i).coeffs.iter().any(|&c| (c as u64) >= P::W1_MAX) {
            return false;
        }
    }
    let recomputed = commit_w1::<P>(w1, opening);
    // constant-time-ish compare (short, fixed length)
    let mut diff = 0u8;
    for k in 0..32 {
        diff |= recomputed[k] ^ com[k];
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::MlDsa65;

    #[test]
    fn commit_open_roundtrip_and_binding() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let mut w1 = MlDsa65::s2_zero();
        for i in 0..MlDsa65::K {
            for j in 0..N {
                w1.poly_mut(i).coeffs[j] = rng.gen::<u32>() % (MlDsa65::W1_MAX as u32);
            }
        }
        let mut opening = [0u8; 32];
        rng.fill(&mut opening);
        let com = commit_w1::<MlDsa65>(&w1, &opening);

        // correct open verifies
        assert!(verify_w1_opening::<MlDsa65>(&w1, &opening, &com));

        // equivocated w1 (one coeff changed) fails -> anti-equivocation
        let mut w1b = w1.clone();
        w1b.poly_mut(0).coeffs[0] = (w1b.poly(0).coeffs[0] + 1) % (MlDsa65::W1_MAX as u32);
        assert!(!verify_w1_opening::<MlDsa65>(&w1b, &opening, &com));

        // wrong opening fails
        let mut opening2 = opening;
        opening2[0] ^= 1;
        assert!(!verify_w1_opening::<MlDsa65>(&w1, &opening2, &com));
    }

    fn w1_with<P: MlDsaLevel>(c0: u32, c1: u32) -> P::S2Vec {
        let mut w = P::s2_zero();
        w.poly_mut(0).coeffs[0] = c0;
        w.poly_mut(0).coeffs[1] = c1;
        w
    }

    /// the packed aliases are real (same commitment, which the earlier unguarded helper accepted
    /// because it only compared commitments), and the guarded helper rejects them.
    #[test]
    fn noncanonical_alias_rejected() {
        fn case<P: MlDsaLevel>(name: &str, bits: u32) {
            let valid = w1_with::<P>(0, 1);
            let alias = w1_with::<P>(1 << bits, 0);
            let op = [3u8; 32];
            let com = commit_w1::<P>(&valid, &op);
            assert_eq!(
                commit_w1::<P>(&alias, &op),
                com,
                "{name}: [2^{bits},0] packs like [0,1]"
            );
            assert_eq!(
                commit_w1::<P>(&alias, &[0u8; 32]),
                commit_w1::<P>(&valid, &[0u8; 32]),
                "{name}: same echo fingerprint"
            );
            assert!(
                verify_w1_opening::<P>(&valid, &op, &com),
                "{name}: legal w1 still opens"
            );
            assert!(
                !verify_w1_opening::<P>(&alias, &op, &com),
                "{name}: alias rejected"
            );
            println!(
                "[PASS] {name}: [{},0] aliases [0,1] (same commitment); rejected by the guard",
                1u32 << bits
            );
        }
        case::<talus_core::level::MlDsa44>("ML-DSA-44", 6);
        case::<MlDsa65>("ML-DSA-65", 4);
        case::<talus_core::level::MlDsa87>("ML-DSA-87", 4);
    }

    /// out-of-range values rejected (also in the LAST coefficient); legal boundary values
    /// 0 and W1_MAX-1 open as before.
    #[test]
    fn range_and_boundary() {
        fn case<P: MlDsaLevel>(name: &str, bad: &[u32]) {
            let op = [9u8; 32];
            for &b in bad {
                let w = w1_with::<P>(b, 0);
                assert!(
                    !verify_w1_opening::<P>(&w, &op, &commit_w1::<P>(&w, &op)),
                    "{name}: {b} rejected"
                );
            }
            let top = (P::W1_MAX - 1) as u32;
            let mut last = P::s2_zero();
            last.poly_mut(P::K - 1).coeffs[N - 1] = P::W1_MAX as u32;
            assert!(
                !verify_w1_opening::<P>(&last, &op, &commit_w1::<P>(&last, &op)),
                "{name}: last coefficient checked"
            );
            for (a, b) in [(0u32, 0u32), (top, top), (0, top), (top, 0)] {
                let w = w1_with::<P>(a, b);
                assert!(
                    verify_w1_opening::<P>(&w, &op, &commit_w1::<P>(&w, &op)),
                    "{name}: legal ({a},{b}) opens"
                );
            }
            println!("[PASS] {name}: {bad:?} and W1_MAX in the last coefficient rejected; 0 and {top} open");
        }
        case::<talus_core::level::MlDsa44>("ML-DSA-44", &[44, 63]);
        case::<MlDsa65>("ML-DSA-65", &[16]);
        case::<talus_core::level::MlDsa87>("ML-DSA-87", &[16]);
    }
}

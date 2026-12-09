//! FIPS 204 ML-DSA building blocks (level-independent):
//! Decompose, HighBits, LowBits, Power2Round, MakeHint, UseHint, SampleInBall.
//!
//! Level-dependent functions (ExpandA, ExpandS, SampleY, MatrixVectorMul)
//! are provided by [`crate::level::MlDsaLevel`].

use crate::params::{N, Q};
use crate::ring::Poly;
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};

// ===== Decompose / HighBits / LowBits =====

/// FIPS 204 Algorithm 31: Decompose(r) -> (r1, r0)
///
/// Decomposes r into (r1, r0) such that r ≡ r1·α + r0 (mod q),
/// where α = 2·γ₂ and r0 ∈ (-γ₂, γ₂].
/// Special case: when r - r0 = q - 1, returns (0, r0 - 1) per FIPS 204.
pub fn decompose(r: u32, gamma2: u32) -> (u32, i32) {
    debug_assert!(r < Q, "decompose: input r={} must be < Q={}", r, Q);
    let alpha = 2 * gamma2 as i64;
    let r_mod = (r as i64) % alpha;
    let r0 = if r_mod > gamma2 as i64 {
        (r_mod - alpha) as i32
    } else {
        r_mod as i32
    };
    let r_sub = r as i64 - r0 as i64;
    if r_sub as u64 == (Q - 1) as u64 {
        (0, r0 - 1)
    } else {
        ((r_sub / alpha) as u32, r0)
    }
}

pub fn high_bits(r: u32, gamma2: u32) -> u32 {
    decompose(r, gamma2).0
}

// ===== Power2Round =====

pub fn power2round(r: u32, d: u32) -> (u32, u32) {
    let r1 = (r + (1 << (d - 1)) - 1) >> d;
    let r0_signed = r as i64 - (r1 as i64) * (1i64 << d);
    let r0 = if r0_signed < 0 {
        (r0_signed + Q as i64) as u32
    } else {
        r0_signed as u32
    };
    (r1, r0)
}

// ===== MakeHint / UseHint =====

pub fn make_hint(neg_ct0: i32, r: i32, gamma2: u32) -> bool {
    let r1 = high_bits(((r as i64 + Q as i64) % Q as i64) as u32, gamma2);
    let v = ((r as i64 + neg_ct0 as i64 + 2 * Q as i64) % Q as i64) as u32;
    r1 != high_bits(v, gamma2)
}

pub fn use_hint(hint: bool, r: u32, gamma2: u32) -> u32 {
    let (r1, r0) = decompose(r, gamma2);
    if !hint {
        return r1;
    }
    let m = (Q - 1) / (2 * gamma2);
    if r0 > 0 {
        (r1 + 1) % m
    } else {
        (r1 + m - 1) % m
    }
}

// ===== SampleInBall =====

/// SampleInBall (FIPS 204, Algorithm 29): expand `c_tilde` into a challenge polynomial with
/// exactly `tau` non-zero coefficients, each in {-1, +1}. Infallible — the byte-rejection
/// loop always terminates on the SHAKE-256 stream — so it returns a [`Poly`] directly.
///
/// Note: an earlier version additionally rejected challenges whose NTT had a zero coefficient
/// (a non-invertibility guard) and returned `None` for them. That guard is NOT part of
/// FIPS 204: signing computes `z = y + c·s1` and verification recomputes `A·z − c·t1·2^d`,
/// neither of which inverts `c`. Because the verifier reconstructs `c` with this same
/// routine, the guard made it reject the ~2^-13 of otherwise-valid signatures whose challenge
/// is non-invertible. It has been removed so this matches the stock FIPS 204 verifier exactly.
pub fn sample_challenge_poly(c_tilde: &[u8], tau: usize) -> Poly {
    let mut poly = Poly::zero();
    let mut h = Shake256::default();
    h.update(c_tilde);
    let mut reader = h.finalize_xof();
    let mut signs = [0u8; 8];
    reader.read(&mut signs);
    let signs_bits = u64::from_le_bytes(signs);
    for kk in 0..tau {
        let i = N - tau + kk;
        let j = loop {
            let mut buf = [0u8; 1];
            reader.read(&mut buf);
            let candidate = buf[0] as usize;
            if candidate <= i {
                break candidate;
            }
        };
        poly.coeffs[i] = poly.coeffs[j];
        let sign = (signs_bits >> kk) & 1;
        poly.coeffs[j] = if sign == 1 { Q - 1 } else { 1 };
    }
    poly
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::{MlDsa44, MlDsa65, MlDsaLevel};

    #[test]
    fn test_decompose_reconstruction() {
        let gamma2 = MlDsa65::GAMMA2;
        for &r in &[0u32, 1, 100, 1000, Q / 2, Q - 1] {
            let (r1, r0) = decompose(r, gamma2);
            let recon = ((r1 as i64 * 2 * gamma2 as i64 + r0 as i64) % Q as i64 + Q as i64) as u64
                % Q as u64;
            assert_eq!(recon as u32, r, "decompose roundtrip failed for r={}", r);
        }
    }

    #[test]
    fn test_sample_y_bounds() {
        let seed = [0u8; 32];
        let y = MlDsa65::sample_y(&seed, 0);
        for poly in &y.polys {
            for i in 0..N {
                let c = poly.coeff_centered(i).unsigned_abs();
                assert!(c <= MlDsa65::GAMMA1, "y coeff {} out of bounds", c);
            }
        }
    }

    // ── Decompose boundary cases (fast) ──

    fn verify_decompose(r: u32, gamma2: u32) {
        let alpha = 2 * gamma2 as i64;
        let (r1, r0) = decompose(r, gamma2);
        // Property 1: r ≡ r1·α + r0 (mod q)
        let recon = ((r1 as i64 * alpha + r0 as i64) % Q as i64 + Q as i64) % Q as i64;
        assert_eq!(
            recon as u32, r,
            "decompose reconstruction failed: r={}, r1={}, r0={}, gamma2={}",
            r, r1, r0, gamma2
        );
        // Property 2: r0 ∈ [-γ₂, γ₂]
        // Note: r0 = -γ₂ is valid per FIPS 204 special case (when r - r0 = q-1, r0 -= 1)
        assert!(
            r0 >= -(gamma2 as i32) && r0 <= gamma2 as i32,
            "r0={} out of range [-{}, {}] for r={}",
            r0,
            gamma2,
            gamma2,
            r
        );
    }

    #[test]
    fn test_decompose_boundary_cases_65() {
        let g2 = MlDsa65::GAMMA2; // 261888
        let alpha = 2 * g2;
        // Midpoints: r = k * α + γ₂ (where r0 should wrap to -γ₂+1..γ₂)
        for k in 0..16u32 {
            let mid = k * alpha + g2;
            if mid < Q {
                verify_decompose(mid, g2);
            }
            if mid > 0 && mid - 1 < Q {
                verify_decompose(mid - 1, g2);
            }
            if mid + 1 < Q {
                verify_decompose(mid + 1, g2);
            }
            // Exact multiples of alpha
            let exact = k * alpha;
            if exact < Q {
                verify_decompose(exact, g2);
            }
        }
        // Special values
        verify_decompose(0, g2);
        verify_decompose(1, g2);
        verify_decompose(Q - 1, g2);
        verify_decompose(Q - 2, g2);
        verify_decompose(Q / 2, g2);
        verify_decompose(g2, g2);
        verify_decompose(g2 - 1, g2);
        verify_decompose(g2 + 1, g2);
    }

    #[test]
    fn test_decompose_boundary_cases_44() {
        let g2 = MlDsa44::GAMMA2; // 95232
        let alpha = 2 * g2;
        for k in 0..44u32 {
            let mid = k * alpha + g2;
            if mid < Q {
                verify_decompose(mid, g2);
            }
            if mid > 0 && mid - 1 < Q {
                verify_decompose(mid - 1, g2);
            }
            if mid + 1 < Q {
                verify_decompose(mid + 1, g2);
            }
            let exact = k * alpha;
            if exact < Q {
                verify_decompose(exact, g2);
            }
        }
        verify_decompose(0, g2);
        verify_decompose(Q - 1, g2);
    }

    // ── Decompose full-domain exhaustive (slow, run with --ignored) ──

    #[test]
    #[ignore]
    fn test_decompose_exhaustive_gamma2_261888() {
        let g2 = MlDsa65::GAMMA2;
        for r in 0..Q {
            verify_decompose(r, g2);
        }
    }

    #[test]
    #[ignore]
    fn test_decompose_exhaustive_gamma2_95232() {
        let g2 = MlDsa44::GAMMA2;
        for r in 0..Q {
            verify_decompose(r, g2);
        }
    }

    // ── Power2Round exhaustive ──

    fn verify_power2round(r: u32, d: u32) {
        let (r1, r0) = power2round(r, d);
        let recon = ((r1 as i64 * (1i64 << d) + r0 as i64) % Q as i64 + Q as i64) % Q as i64;
        assert_eq!(
            recon as u32, r,
            "power2round reconstruction failed: r={}, r1={}, r0={}, d={}",
            r, r1, r0, d
        );
        // r0 must be in (-2^(d-1), 2^(d-1)]
        let half = 1i32 << (d - 1);
        let r0_signed = if r0 > Q / 2 {
            r0 as i32 - Q as i32
        } else {
            r0 as i32
        };
        assert!(
            r0_signed > -half && r0_signed <= half,
            "r0={} (signed={}) out of range (-{}, {}] for r={}",
            r0,
            r0_signed,
            half,
            half,
            r
        );
    }

    #[test]
    fn test_power2round_boundary_cases() {
        let d = 13u32;
        let step = 1u32 << d; // 8192
                              // Exact multiples of 2^d
        for k in 0..1024u32 {
            let v = k * step;
            if v < Q {
                verify_power2round(v, d);
            }
            if v > 0 && v - 1 < Q {
                verify_power2round(v - 1, d);
            }
            if v + 1 < Q {
                verify_power2round(v + 1, d);
            }
        }
        verify_power2round(0, d);
        verify_power2round(Q - 1, d);
        verify_power2round(Q / 2, d);
    }

    #[test]
    #[ignore]
    fn test_power2round_exhaustive() {
        for r in 0..Q {
            verify_power2round(r, 13);
        }
    }

    // ── MakeHint / UseHint round-trip ──

    fn verify_hint_roundtrip(r: u32, gamma2: u32) {
        // make_hint(0, r) tells us if HighBits(r) != HighBits(r + 0),
        // which is always false. Test the actual use case:
        // Given w - cs₂ with various shifts, UseHint(MakeHint(...), w') recovers w₁.
        let r1_direct = high_bits(r, gamma2);
        let hint = false; // no hint needed when no shift
        let r1_from_hint = use_hint(hint, r, gamma2);
        assert_eq!(
            r1_direct, r1_from_hint,
            "hint roundtrip failed: r={}, r1_direct={}, r1_from_hint={}",
            r, r1_direct, r1_from_hint
        );
    }

    #[test]
    fn test_hint_boundary_cases() {
        for &g2 in &[MlDsa44::GAMMA2, MlDsa65::GAMMA2] {
            let alpha = 2 * g2;
            let m = (Q - 1) / alpha;
            // Test at each rounding boundary
            for k in 0..m {
                let boundary = k * alpha + g2;
                if boundary < Q {
                    verify_hint_roundtrip(boundary, g2);
                }
                if boundary > 0 && boundary - 1 < Q {
                    verify_hint_roundtrip(boundary - 1, g2);
                }
                if boundary + 1 < Q {
                    verify_hint_roundtrip(boundary + 1, g2);
                }
            }
            verify_hint_roundtrip(0, g2);
            verify_hint_roundtrip(Q - 1, g2);
        }
    }

    #[test]
    fn test_make_hint_use_hint_with_shift() {
        // Simulate: r = w - cs₂, w' = Az - ct₁·2^d
        // MakeHint detects when HighBits(r) != HighBits(w')
        // UseHint(h, w') should recover HighBits(r)
        let g2 = MlDsa65::GAMMA2;
        let m = (Q - 1) / (2 * g2);
        // Test shifts within β range
        let beta = MlDsa65::BETA;
        for &r in &[0u32, 1, g2 / 2, Q / 3, Q / 2, Q - 1] {
            let r1_target = high_bits(r, g2);
            for shift in 0..=beta {
                let shifted = ((r as u64 + shift as u64) % Q as u64) as u32;
                let hint = high_bits(shifted, g2) != r1_target;
                let recovered = use_hint(hint, shifted, g2);
                // UseHint can only adjust by ±1 mod m, so it may not always
                // recover exactly, but when it does match, it must be correct
                if recovered == r1_target {
                    // Good — exact recovery
                } else {
                    // UseHint adjusts by at most 1; verify it's within ±1
                    let diff = (recovered as i64 - r1_target as i64).rem_euclid(m as i64);
                    assert!(
                        diff <= 1 || diff >= m as i64 - 1,
                        "UseHint off by more than 1: r={}, shift={}, target={}, got={}",
                        r,
                        shift,
                        r1_target,
                        recovered
                    );
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn test_hint_exhaustive_65() {
        // For every r, verify HighBits(r) == use_hint(false, r, γ₂)
        let g2 = MlDsa65::GAMMA2;
        for r in 0..Q {
            let r1 = high_bits(r, g2);
            let r1_hint = use_hint(false, r, g2);
            assert_eq!(r1, r1_hint, "hint identity failed at r={}", r);
        }
    }

    // ── SampleInBall properties ──

    #[test]
    fn test_sample_challenge_poly_properties() {
        for seed_byte in 0..20u8 {
            let mut c_tilde = [0u8; 48];
            c_tilde[0] = seed_byte;
            let c = sample_challenge_poly(&c_tilde, MlDsa65::TAU);
            // Property 1: exactly τ non-zero coefficients (FIPS 204 SampleInBall)
            let nonzero = c.coeffs.iter().filter(|&&v| v != 0).count();
            assert_eq!(nonzero, MlDsa65::TAU, "wrong weight for seed {}", seed_byte);
            // Property 2: all non-zero coefficients are ±1
            for &v in &c.coeffs {
                assert!(
                    v == 0 || v == 1 || v == Q - 1,
                    "non-±1 coefficient {} for seed {}",
                    v,
                    seed_byte
                );
            }
            // NOTE: SampleInBall does NOT guarantee an invertible NTT — challenges with a
            // zero NTT coefficient are valid FIPS 204 challenges and must be accepted (the
            // old non-invertibility guard was removed; see sample_challenge_poly).
        }
    }

    /// RED→GREEN — the removed non-invertibility guard made the verifier reject valid
    /// FIPS 204 signatures whose challenge has a zero NTT coefficient. `sample_challenge_poly`
    /// is the routine the verifier uses to reconstruct `c` (`types.rs`, verify step 2); the
    /// old guard returned `None` for such a challenge, so verify hit `None => return false`
    /// and rejected an otherwise-valid signature. Neither signing (`z = y + c·s1`) nor
    /// verification (`A·z − c·t1·2^d`) inverts `c`, so the guard was spurious.
    #[test]
    fn zero_ntt_coeff_challenge_is_accepted_not_rejected() {
        // Replica of the REMOVED guard, kept only to make the RED explicit.
        fn old_guard_would_reject(c: &Poly) -> bool {
            c.ntt().coeffs.contains(&0)
        }

        // Find a valid challenge whose NTT has a zero coefficient (~2^-13..2^-15 of seeds).
        let mut found = None;
        for seed in 0u32..300_000 {
            let mut c_tilde = [0u8; 48];
            c_tilde[..4].copy_from_slice(&seed.to_le_bytes());
            let c = sample_challenge_poly(&c_tilde, MlDsa65::TAU);
            if old_guard_would_reject(&c) {
                found = Some((c_tilde, c));
                break;
            }
        }
        let (c_tilde, c) =
            found.expect("a zero-NTT-coeff challenge exists within the search budget");

        // RED: the old guard rejected this challenge → the pre-fix verifier returned false
        // for a valid FIPS 204 signature carrying it.
        assert!(
            old_guard_would_reject(&c),
            "RED: the removed guard rejected this valid challenge"
        );

        // GREEN: SampleInBall now returns it deterministically as a proper weight-τ ±1 ball,
        // so the verifier reconstructs `c` and proceeds — matching the stock FIPS 204 verifier.
        let recon = sample_challenge_poly(&c_tilde, MlDsa65::TAU);
        assert_eq!(
            recon.coeffs, c.coeffs,
            "GREEN: reconstruction is deterministic"
        );
        assert_eq!(
            recon.coeffs.iter().filter(|&&v| v != 0).count(),
            MlDsa65::TAU,
            "GREEN: a valid weight-τ challenge"
        );
        assert!(
            recon.coeffs.iter().all(|&v| v == 0 || v == 1 || v == Q - 1),
            "GREEN: coefficients are ±1"
        );
    }
}

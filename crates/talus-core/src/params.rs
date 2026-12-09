//! ML-DSA Constants (FIPS 204) — level-independent
//!
//! Level-specific parameters (K, L, ETA, etc.) are in [`crate::level`].

/// Prime modulus q = 2^23 - 2^13 + 1 = 8380417
pub const Q: u32 = 8380417;
/// Polynomial degree n = 256
pub const N: usize = 256;
/// Number of bits for coefficient representation
pub const Q_BITS: usize = 23;
/// Primitive root of unity for NTT (FIPS 204 zeta = 1753)
pub const ZETA: u32 = 1753;
/// Montgomery constant R = 2^32 mod q = 4193792
pub const MONT_R: u64 = 4193792;
/// Montgomery constant R^2 mod q = 2365951
pub const MONT_R2: u64 = 2365951;
/// q^{-1} mod 2^32 = 58728449
pub const Q_INV: u32 = 58728449;

/// Montgomery reduction: a·R^{-1} mod q from a u64 product
#[inline]
pub fn montgomery_reduce(a: u64) -> u32 {
    let t = (a as u32).wrapping_mul(Q_INV);
    let m = ((a as i64) - (t as i64) * (Q as i64)) >> 32;
    if m < 0 {
        (m + Q as i64) as u32
    } else {
        m as u32
    }
}

/// Convert to Montgomery form: a -> a*R mod q
#[inline]
pub fn to_montgomery(a: u32) -> u32 {
    montgomery_reduce((a as u64) * MONT_R2)
}

/// Uniform random element in [0, Q) via rejection sampling (no modular bias).
#[inline]
pub fn rand_mod_q(rng: &mut impl rand::Rng) -> u32 {
    // Q < 2^23, so mask to 23 bits and reject >= Q.
    // Expected iterations: 2^23 / Q ≈ 1.0003, so nearly always 1 draw.
    loop {
        let v = rng.gen::<u32>() & ((1 << Q_BITS) - 1);
        if v < Q {
            return v;
        }
    }
}

/// Uniform random element in [0, bound) via rejection sampling (no modular bias).
/// `bound` must be > 0.
#[inline]
pub fn rand_mod_bound(rng: &mut impl rand::Rng, bound: u32) -> u32 {
    debug_assert!(bound > 0);
    if bound.is_power_of_two() {
        return rng.gen::<u32>() & (bound - 1);
    }
    let mask = bound.next_power_of_two() - 1;
    loop {
        let v = rng.gen::<u32>() & mask;
        if v < bound {
            return v;
        }
    }
}

/// Uniform random u64 in [0, bound) via rejection sampling (no modular bias).
/// `bound` must be > 0.
#[inline]
pub fn rand_mod_bound_u64(rng: &mut impl rand::Rng, bound: u64) -> u64 {
    debug_assert!(bound > 0);
    if bound.is_power_of_two() {
        return rng.gen::<u64>() & (bound - 1);
    }
    let mask = bound.next_power_of_two() - 1;
    loop {
        let v = rng.gen::<u64>() & mask;
        if v < bound {
            return v;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn test_params_consistency() {
        assert_eq!(Q, 8380417);
        assert_eq!(N, 256);
        // q = 2^23 - 2^13 + 1
        assert_eq!(Q, (1 << 23) - (1 << 13) + 1);
        // q ≡ 1 (mod 512) — needed for NTT
        assert_eq!(Q % 512, 1);
    }

    #[test]
    fn test_montgomery_roundtrip() {
        assert_eq!(Q.wrapping_mul(Q_INV), 1u32);
        for &a in &[0u32, 1, 12345, Q - 1, Q / 2, 42] {
            let mont_a = to_montgomery(a);
            let back = montgomery_reduce(mont_a as u64);
            assert_eq!(back, a, "Montgomery roundtrip failed for a={}", a);
        }
    }

    #[test]
    fn test_montgomery_multiplication() {
        // to_mont(a) = a·R, to_mont(b) = b·R
        // mont_reduce(a·R · b·R) = a·b·R (Montgomery form)
        // mont_reduce(a·b·R) = a·b (normal form)
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for _ in 0..1_000_000 {
            let a = rand::Rng::gen::<u32>(&mut rng) % Q;
            let b = rand::Rng::gen::<u32>(&mut rng) % Q;
            let expected = ((a as u64 * b as u64) % Q as u64) as u32;
            let ma = to_montgomery(a);
            let mb = to_montgomery(b);
            let mont_prod = montgomery_reduce(ma as u64 * mb as u64); // a*b*R
            let result = montgomery_reduce(mont_prod as u64); // a*b
            assert_eq!(
                result, expected,
                "Montgomery mul failed: {} * {} = {}, got {}",
                a, b, expected, result
            );
        }
    }

    #[test]
    fn test_montgomery_boundary_values() {
        let cases = [
            (0u32, 0u32),
            (0, 1),
            (1, 1),
            (1, Q - 1),
            (Q - 1, Q - 1),
            (Q / 2, Q / 2),
            (Q / 2, 2),
            (Q - 2, Q - 1),
            (2, Q - 1),
        ];
        for &(a, b) in &cases {
            let expected = ((a as u64 * b as u64) % Q as u64) as u32;
            let ma = to_montgomery(a);
            let mb = to_montgomery(b);
            let mont_prod = montgomery_reduce(ma as u64 * mb as u64);
            let result = montgomery_reduce(mont_prod as u64);
            assert_eq!(
                result, expected,
                "Montgomery boundary: {} * {} = {}, got {}",
                a, b, expected, result
            );
        }
    }

    #[test]
    fn test_montgomery_r_constant() {
        // R = 2^32 mod q
        let r_expected = (1u64 << 32) % Q as u64;
        assert_eq!(MONT_R, r_expected, "MONT_R should be 2^32 mod q");
    }

    #[test]
    fn test_rand_mod_q_uniform() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for _ in 0..100_000 {
            let v = rand_mod_q(&mut rng);
            assert!(v < Q, "rand_mod_q returned {} >= Q", v);
        }
    }

    #[test]
    fn test_rand_mod_bound_uniform() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for &bound in &[1u32, 2, 3, 7, 16, 100, 1000, 523776] {
            for _ in 0..10_000 {
                let v = rand_mod_bound(&mut rng, bound);
                assert!(v < bound, "rand_mod_bound({}) returned {}", bound, v);
            }
        }
    }

    #[test]
    fn test_rand_mod_bound_u64_uniform() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for &bound in &[1u64, 2, 16, 87000, 261888, 523776] {
            for _ in 0..10_000 {
                let v = rand_mod_bound_u64(&mut rng, bound);
                assert!(v < bound, "rand_mod_bound_u64({}) returned {}", bound, v);
            }
        }
    }
}

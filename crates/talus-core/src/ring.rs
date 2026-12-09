//! Ring arithmetic for ML-DSA: Z_q field ops, Poly, NTT, PolyVec

use crate::params::{N, Q};
use zeroize::Zeroize;

// ===== Serde helpers for fixed-size arrays =====
//
// serde's derive only supports [T; N] up to N=32.  We need N=256 for Poly
// coefficients.  We implement Serialize / Deserialize manually for Poly,
// PolyNtt, PolyVec, and PolyVecNtt by round-tripping through Vec.

// ===== Z_q Field Arithmetic =====

pub fn mod_inverse(a: u32, m: u32) -> Option<u32> {
    if a == 0 {
        return None;
    }
    let mut old_r = m as i64;
    let mut r = (a % m) as i64;
    let mut old_s = 0i64;
    let mut s = 1i64;
    while r != 0 {
        let q = old_r / r;
        let tr = r;
        r = old_r - q * r;
        old_r = tr;
        let ts = s;
        s = old_s - q * s;
        old_s = ts;
    }
    if old_r != 1 {
        return None;
    }
    Some((((old_s % m as i64) + m as i64) % m as i64) as u32)
}

#[inline]
pub fn mod_add(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % Q as u64) as u32
}
#[inline]
pub fn mod_sub(a: u32, b: u32) -> u32 {
    ((a as u64 + Q as u64 - b as u64) % Q as u64) as u32
}
#[inline]
pub fn mod_mul(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % Q as u64) as u32
}

// ===== Polynomial Type =====

#[derive(Clone, Debug)]
pub struct Poly {
    pub coeffs: [u32; N],
}

impl Zeroize for Poly {
    fn zeroize(&mut self) {
        self.coeffs.zeroize();
    }
}

impl serde::Serialize for Poly {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.coeffs.as_slice().serialize(s)
    }
}

impl<'de> serde::Deserialize<'de> for Poly {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v: Vec<u32> = Vec::deserialize(d)?;
        if v.len() != N {
            return Err(serde::de::Error::custom(format!(
                "Poly: expected {} coefficients, got {}",
                N,
                v.len()
            )));
        }
        let mut coeffs = [0u32; N];
        coeffs.copy_from_slice(&v);
        Ok(Poly { coeffs })
    }
}

impl Default for Poly {
    fn default() -> Self {
        Self { coeffs: [0; N] }
    }
}

impl Poly {
    pub fn zero() -> Self {
        Self::default()
    }
    pub fn from_coeffs(coeffs: [u32; N]) -> Self {
        Self { coeffs }
    }

    pub fn reduce(&mut self) {
        for c in &mut self.coeffs {
            *c %= Q;
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut r = Self::zero();
        for i in 0..N {
            r.coeffs[i] = (self.coeffs[i] + other.coeffs[i]) % Q;
        }
        r
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut r = Self::zero();
        for i in 0..N {
            r.coeffs[i] = (self.coeffs[i] + Q - other.coeffs[i]) % Q;
        }
        r
    }

    pub fn scalar_mul(&self, scalar: u32) -> Self {
        let mut r = Self::zero();
        let s = scalar as u64 % Q as u64;
        for i in 0..N {
            r.coeffs[i] = ((self.coeffs[i] as u64 * s) % Q as u64) as u32;
        }
        r
    }

    /// In-place scalar multiplication: self *= scalar (mod q). Avoids allocation.
    pub fn scalar_mul_inplace(&mut self, scalar: u32) {
        let s = scalar as u64 % Q as u64;
        for c in &mut self.coeffs {
            *c = ((*c as u64 * s) % Q as u64) as u32;
        }
    }

    pub fn ntt(&self) -> PolyNtt {
        let mut coeffs = self.coeffs;
        ntt_forward(&mut coeffs);
        PolyNtt { coeffs }
    }

    pub fn coeff_centered(&self, i: usize) -> i32 {
        let c = self.coeffs[i];
        if c > Q / 2 {
            (c as i32) - (Q as i32)
        } else {
            c as i32
        }
    }

    /// Check ‖poly‖∞ < bound. Constant-time: always inspects every coefficient.
    pub fn check_norm(&self, bound: u32) -> bool {
        let mut ok = true;
        for &c in &self.coeffs {
            let abs = if c > Q / 2 { Q - c } else { c };
            ok &= abs < bound;
        }
        ok
    }

    pub fn mul_ntt(&self, other: &Self) -> Self {
        self.ntt().pointwise_mul(&other.ntt()).intt()
    }

    pub fn mul_schoolbook(&self, other: &Self) -> Self {
        let mut r = Self::zero();
        let q = Q as i64;
        for i in 0..N {
            for j in 0..N {
                let k = i + j;
                let prod = self.coeffs[i] as i64 * other.coeffs[j] as i64;
                if k < N {
                    r.coeffs[k] = ((r.coeffs[k] as i64 + prod) % q) as u32;
                } else {
                    let idx = k - N;
                    let val = r.coeffs[idx] as i64 - prod;
                    r.coeffs[idx] = (((val % q) + q) % q) as u32;
                }
            }
        }
        r
    }
}

// ===== NTT =====

#[derive(Clone, Debug)]
pub struct PolyNtt {
    pub coeffs: [u32; N],
}

impl serde::Serialize for PolyNtt {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.coeffs.as_slice().serialize(s)
    }
}

impl<'de> serde::Deserialize<'de> for PolyNtt {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v: Vec<u32> = Vec::deserialize(d)?;
        if v.len() != N {
            return Err(serde::de::Error::custom(format!(
                "PolyNtt: expected {} coefficients, got {}",
                N,
                v.len()
            )));
        }
        let mut coeffs = [0u32; N];
        coeffs.copy_from_slice(&v);
        Ok(PolyNtt { coeffs })
    }
}

impl PolyNtt {
    pub fn pointwise_mul(&self, other: &Self) -> Self {
        let mut r = Self { coeffs: [0; N] };
        for i in 0..N {
            r.coeffs[i] = ((self.coeffs[i] as u64 * other.coeffs[i] as u64) % Q as u64) as u32;
        }
        r
    }

    pub fn intt(&self) -> Poly {
        let mut coeffs = self.coeffs;
        ntt_inverse(&mut coeffs);
        Poly { coeffs }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut r = Self { coeffs: [0; N] };
        for i in 0..N {
            r.coeffs[i] = (self.coeffs[i] + other.coeffs[i]) % Q;
        }
        r
    }
}

// FIPS 204 Table 2 precomputed zetas
const ZETAS: [u32; N] = [
    1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987, 7778734, 3542485, 2682288,
    2129892, 3764867, 7375178, 557458, 7159240, 5010068, 4317364, 2663378, 6705802, 4855975,
    7946292, 676590, 7044481, 5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639,
    2283733, 3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875, 394148,
    928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050, 3415069, 1759347, 7562881,
    4805951, 3756790, 6444618, 6663429, 4430364, 5483103, 3192354, 556856, 3870317, 2917338,
    1853806, 3345963, 1858416, 3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977,
    8106357, 2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088, 1528066,
    482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034, 4213992, 4892034, 1987814,
    5183169, 1736313, 235407, 5130263, 3258457, 5801164, 1787943, 5989328, 6125690, 3482206,
    4197502, 7080401, 6018354, 7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816,
    3374250, 1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254, 348812,
    8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527,
    2660408, 6600190, 8321269, 2772600, 1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502,
    4663471, 8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952, 6695264,
    4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040, 4234153, 6607829, 2192938,
    6653329, 2387513, 4768667, 8111961, 5199961, 3747250, 2296099, 1239911, 4541938, 3195676,
    2642980, 1254190, 8368000, 2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156,
    6161950, 7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452, 6757063,
    2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325,
    6987258, 507927, 7192532, 7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564,
    4148469, 749577, 4357667, 3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598,
    5011144, 3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976, 3105558,
    7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265, 6195333, 3123762, 2358373, 6187330,
    5365997, 6663603, 2926054, 7987710, 8077412, 3531229, 4405932, 4606686, 1900052, 7598542,
    1054478, 7648983,
];

pub fn ntt_forward(coeffs: &mut [u32; N]) {
    let mut k = 0usize;
    let mut len = 128;
    while len >= 1 {
        let mut start = 0;
        while start < N {
            k += 1;
            let zeta = ZETAS[k] as u64;
            for j in start..(start + len) {
                let t = (zeta * coeffs[j + len] as u64) % Q as u64;
                coeffs[j + len] = ((coeffs[j] as u64 + Q as u64 - t) % Q as u64) as u32;
                coeffs[j] = ((coeffs[j] as u64 + t) % Q as u64) as u32;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

pub fn ntt_inverse(coeffs: &mut [u32; N]) {
    const N_INV: u64 = 8347681; // 256^{-1} mod Q
    let mut k = N;
    let mut len = 1;
    while len < N {
        let mut start = 0;
        while start < N {
            k -= 1;
            let zeta = (Q as u64 - ZETAS[k] as u64) % Q as u64;
            for j in start..(start + len) {
                let t = coeffs[j];
                coeffs[j] = (t + coeffs[j + len]) % Q;
                let diff = (t as u64 + Q as u64 - coeffs[j + len] as u64) % Q as u64;
                coeffs[j + len] = ((zeta * diff) % Q as u64) as u32;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for c in coeffs.iter_mut() {
        *c = ((*c as u64 * N_INV) % Q as u64) as u32;
    }
}

// ===== Polynomial Vectors =====

#[derive(Clone, Debug)]
pub struct PolyVec<const SIZE: usize> {
    pub polys: [Poly; SIZE],
}

impl<const SIZE: usize> serde::Serialize for PolyVec<SIZE> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.polys.as_slice().serialize(s)
    }
}

impl<'de, const SIZE: usize> serde::Deserialize<'de> for PolyVec<SIZE> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v: Vec<Poly> = Vec::deserialize(d)?;
        if v.len() != SIZE {
            return Err(serde::de::Error::custom(format!(
                "PolyVec: expected {} polys, got {}",
                SIZE,
                v.len()
            )));
        }
        let mut polys: [Poly; SIZE] = std::array::from_fn(|_| Poly::zero());
        for (i, p) in v.into_iter().enumerate() {
            polys[i] = p;
        }
        Ok(PolyVec { polys })
    }
}

impl<const SIZE: usize> PolyVec<SIZE> {
    pub fn zero() -> Self {
        Self {
            polys: std::array::from_fn(|_| Poly::zero()),
        }
    }

    pub fn ntt(&self) -> PolyVecNtt<SIZE> {
        PolyVecNtt {
            polys: std::array::from_fn(|i| self.polys[i].ntt()),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            polys: std::array::from_fn(|i| self.polys[i].add(&other.polys[i])),
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            polys: std::array::from_fn(|i| self.polys[i].sub(&other.polys[i])),
        }
    }

    /// Check ‖vec‖∞ < bound. Constant-time: always inspects every polynomial.
    pub fn check_norm(&self, bound: u32) -> bool {
        let mut ok = true;
        for p in &self.polys {
            ok &= p.check_norm(bound);
        }
        ok
    }
}

#[derive(Clone, Debug)]
pub struct PolyVecNtt<const SIZE: usize> {
    pub polys: [PolyNtt; SIZE],
}

impl<const SIZE: usize> serde::Serialize for PolyVecNtt<SIZE> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.polys.as_slice().serialize(s)
    }
}

impl<'de, const SIZE: usize> serde::Deserialize<'de> for PolyVecNtt<SIZE> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v: Vec<PolyNtt> = Vec::deserialize(d)?;
        if v.len() != SIZE {
            return Err(serde::de::Error::custom(format!(
                "PolyVecNtt: expected {} polys, got {}",
                SIZE,
                v.len()
            )));
        }
        let mut polys: [PolyNtt; SIZE] = std::array::from_fn(|_| PolyNtt { coeffs: [0; N] });
        for (i, p) in v.into_iter().enumerate() {
            polys[i] = p;
        }
        Ok(PolyVecNtt { polys })
    }
}

impl<const SIZE: usize> PolyVecNtt<SIZE> {
    pub fn intt(&self) -> PolyVec<SIZE> {
        PolyVec {
            polys: std::array::from_fn(|i| self.polys[i].intt()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::ZETA;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn test_ntt_roundtrip() {
        let mut poly = Poly::zero();
        poly.coeffs[0] = 1;
        poly.coeffs[1] = 2;
        poly.coeffs[2] = 3;
        let original = poly.clone();
        let back = poly.ntt().intt();
        for i in 0..N {
            assert_eq!(original.coeffs[i], back.coeffs[i]);
        }
    }

    #[test]
    fn test_schoolbook_mul() {
        let mut a = Poly::zero();
        a.coeffs[0] = 1;
        a.coeffs[1] = 1;
        let r = a.mul_schoolbook(&a);
        assert_eq!(r.coeffs[0], 1);
        assert_eq!(r.coeffs[1], 2);
        assert_eq!(r.coeffs[2], 1);
    }

    #[test]
    fn test_ntt_mul_agrees_schoolbook() {
        let mut a = Poly::zero();
        let mut b = Poly::zero();
        a.coeffs[0] = 3;
        a.coeffs[1] = 7;
        b.coeffs[0] = 2;
        b.coeffs[2] = 5;
        let r1 = a.mul_schoolbook(&b);
        let r2 = a.mul_ntt(&b);
        for i in 0..N {
            assert_eq!(r1.coeffs[i], r2.coeffs[i], "mismatch at {}", i);
        }
    }

    // ── ZETAS table verification ──

    fn pow_mod(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
        let mut result = 1u64;
        base %= modulus;
        while exp > 0 {
            if exp & 1 == 1 {
                result = result * base % modulus;
            }
            exp >>= 1;
            base = base * base % modulus;
        }
        result
    }

    fn bit_reverse(mut x: usize, bits: u32) -> usize {
        let mut r = 0usize;
        for _ in 0..bits {
            r = (r << 1) | (x & 1);
            x >>= 1;
        }
        r
    }

    #[test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn test_zetas_table_correctness() {
        // FIPS 204: ζ = 1753, ZETAS[i] = ζ^{brv(i)} mod q
        // where brv is 8-bit bit-reversal
        let q = Q as u64;
        let zeta = ZETA as u64;
        for i in 0..N {
            let brv_i = bit_reverse(i, 8);
            let expected = pow_mod(zeta, brv_i as u64, q) as u32;
            assert_eq!(
                ZETAS[i], expected,
                "ZETAS[{i}] = {}, expected ζ^brv({i}) = ζ^{brv_i} = {expected}",
                ZETAS[i]
            );
        }
    }

    #[test]
    fn test_zeta_is_primitive_root() {
        let q = Q as u64;
        let zeta = ZETA as u64;
        // ζ^256 ≡ -1 (mod q) for ML-DSA NTT
        let z256 = pow_mod(zeta, 256, q);
        assert_eq!(z256, q - 1, "ζ^256 should be -1 mod q");
        // ζ^512 ≡ 1 (mod q)
        let z512 = pow_mod(zeta, 512, q);
        assert_eq!(z512, 1, "ζ^512 should be 1 mod q");
        // ζ^128 ≢ ±1 (mod q) — ensures primitive 512th root
        let z128 = pow_mod(zeta, 128, q);
        assert!(z128 != 1 && z128 != q - 1, "ζ^128 should not be ±1");
    }

    // ── NTT stress tests ──

    #[test]
    fn test_ntt_roundtrip_random() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for _ in 0..1000 {
            let mut p = Poly::zero();
            for c in &mut p.coeffs {
                *c = rand::Rng::gen::<u32>(&mut rng) % Q;
            }
            let original = p.clone();
            let back = p.ntt().intt();
            for i in 0..N {
                assert_eq!(
                    original.coeffs[i], back.coeffs[i],
                    "NTT roundtrip failed at coeff {}",
                    i
                );
            }
        }
    }

    #[test]
    fn test_ntt_mul_agrees_schoolbook_random() {
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        for trial in 0..200 {
            let mut a = Poly::zero();
            let mut b = Poly::zero();
            for c in &mut a.coeffs {
                *c = rand::Rng::gen::<u32>(&mut rng) % Q;
            }
            for c in &mut b.coeffs {
                *c = rand::Rng::gen::<u32>(&mut rng) % Q;
            }
            let r_school = a.mul_schoolbook(&b);
            let r_ntt = a.mul_ntt(&b);
            for i in 0..N {
                assert_eq!(
                    r_school.coeffs[i], r_ntt.coeffs[i],
                    "NTT vs schoolbook mismatch at coeff {} trial {}",
                    i, trial
                );
            }
        }
    }

    #[test]
    fn test_ntt_boundary_polynomials() {
        // All-zero
        let z = Poly::zero();
        let back = z.ntt().intt();
        assert!(
            back.coeffs.iter().all(|&c| c == 0),
            "all-zero NTT roundtrip"
        );

        // All Q-1
        let mut max = Poly::zero();
        max.coeffs.fill(Q - 1);
        let back = max.ntt().intt();
        for i in 0..N {
            assert_eq!(back.coeffs[i], Q - 1, "all-(Q-1) roundtrip at {}", i);
        }

        // Alternating 0, Q-1
        let mut alt = Poly::zero();
        for i in 0..N {
            alt.coeffs[i] = if i % 2 == 0 { 0 } else { Q - 1 };
        }
        let back = alt.ntt().intt();
        for i in 0..N {
            assert_eq!(
                back.coeffs[i], alt.coeffs[i],
                "alternating roundtrip at {}",
                i
            );
        }

        // Single non-zero at each position
        for pos in [0, 1, 127, 128, 255] {
            let mut p = Poly::zero();
            p.coeffs[pos] = 42;
            let back = p.ntt().intt();
            for i in 0..N {
                assert_eq!(
                    back.coeffs[i], p.coeffs[i],
                    "single-coeff NTT roundtrip: pos={}, check coeff {}",
                    pos, i
                );
            }
        }
    }

    // ── Field arithmetic ──

    #[test]
    fn test_mod_inverse_exhaustive_small() {
        // Verify mod_inverse for a range of values
        for a in 1..1000u32 {
            if let Some(inv) = mod_inverse(a, Q) {
                assert_eq!(
                    mod_mul(a, inv),
                    1,
                    "mod_inverse failed: {} * {} != 1 mod {}",
                    a,
                    inv,
                    Q
                );
            }
        }
        // Edge: mod_inverse(0) = None
        assert!(mod_inverse(0, Q).is_none());
        // Edge: mod_inverse(1) = 1
        assert_eq!(mod_inverse(1, Q), Some(1));
        // Edge: mod_inverse(Q-1) = Q-1 (since (Q-1)^2 = Q^2-2Q+1 ≡ 1)
        assert_eq!(mod_inverse(Q - 1, Q), Some(Q - 1));
    }

    #[test]
    fn test_field_arithmetic_properties() {
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        for _ in 0..10000 {
            let a = rand::Rng::gen::<u32>(&mut rng) % Q;
            let b = rand::Rng::gen::<u32>(&mut rng) % Q;
            let c = rand::Rng::gen::<u32>(&mut rng) % Q;
            // Commutativity
            assert_eq!(mod_add(a, b), mod_add(b, a));
            assert_eq!(mod_mul(a, b), mod_mul(b, a));
            // Associativity
            assert_eq!(mod_add(mod_add(a, b), c), mod_add(a, mod_add(b, c)));
            // Identity
            assert_eq!(mod_add(a, 0), a);
            assert_eq!(mod_mul(a, 1), a);
            // Inverse (additive)
            assert_eq!(mod_add(a, mod_sub(0, a)), 0);
            // a - b + b = a
            assert_eq!(mod_add(mod_sub(a, b), b), a);
        }
    }

    // ── check_norm ──

    #[test]
    fn test_check_norm_boundary() {
        let mut p = Poly::zero();
        // All coefficients at exactly bound-1 (centered) → should pass
        let bound = 100u32;
        p.coeffs[0] = bound - 1; // positive
        p.coeffs[1] = Q - (bound - 1); // negative, abs = bound-1
        assert!(p.check_norm(bound), "within bound should pass");

        // One coefficient at exactly bound → should fail
        p.coeffs[2] = bound;
        assert!(!p.check_norm(bound), "at bound should fail (strict <)");

        // Reset, test Q/2 boundary
        let mut p2 = Poly::zero();
        p2.coeffs[0] = Q / 2; // centered: Q/2 is positive in our convention
        assert!(!p2.check_norm(Q / 2), "Q/2 should fail for bound Q/2");
        p2.coeffs[0] = Q / 2 + 1; // centered: this wraps to negative, abs = Q - (Q/2+1)
        let abs_val = Q - (Q / 2 + 1);
        assert!(p2.check_norm(abs_val + 1));
    }
}

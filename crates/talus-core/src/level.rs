//! ML-DSA security levels: MlDsa44, MlDsa65, MlDsa87
//!
//! Provides a `MlDsaLevel` trait that encodes all FIPS 204 parameters as
//! associated constants and types, plus `PolyVecOps` for dynamic-dispatch-free
//! polynomial vector operations at each dimension (4..8).
//!
//! All implementations use stable Rust (no `generic_const_exprs`).

use crate::params::{N, Q};
use crate::ring::{Poly, PolyNtt, PolyVec};
use serde::de::DeserializeOwned;
use std::fmt::Debug;
use zeroize::Zeroize;

// ═══════════════════════════════════════════════════════════════════════════
// PolyVecOps: size-erased operations on PolyVec<SIZE>
// ═══════════════════════════════════════════════════════════════════════════

pub trait PolyVecOps: Clone + Debug + serde::Serialize + DeserializeOwned + Zeroize {
    fn zero() -> Self;
    fn num_polys(&self) -> usize;
    fn poly(&self, i: usize) -> &Poly;
    fn poly_mut(&mut self, i: usize) -> &mut Poly;
    fn ntt_vec(&self) -> Vec<PolyNtt>;
    fn add(&self, other: &Self) -> Self;
    fn sub(&self, other: &Self) -> Self;
    fn check_norm(&self, bound: u32) -> bool;
}

macro_rules! impl_polyvec_ops {
    ($sz:literal) => {
        impl PolyVecOps for PolyVec<$sz> {
            fn zero() -> Self {
                PolyVec::<$sz>::zero()
            }
            fn num_polys(&self) -> usize {
                $sz
            }
            fn poly(&self, i: usize) -> &Poly {
                &self.polys[i]
            }
            fn poly_mut(&mut self, i: usize) -> &mut Poly {
                &mut self.polys[i]
            }
            fn ntt_vec(&self) -> Vec<PolyNtt> {
                self.polys.iter().map(|p| p.ntt()).collect()
            }
            fn add(&self, other: &Self) -> Self {
                PolyVec::<$sz>::add(self, other)
            }
            fn sub(&self, other: &Self) -> Self {
                PolyVec::<$sz>::sub(self, other)
            }
            fn check_norm(&self, bound: u32) -> bool {
                PolyVec::<$sz>::check_norm(self, bound)
            }
        }

        impl Zeroize for PolyVec<$sz> {
            fn zeroize(&mut self) {
                for p in &mut self.polys {
                    p.zeroize();
                }
            }
        }
    };
}

impl_polyvec_ops!(4);
impl_polyvec_ops!(5);
impl_polyvec_ops!(6);
impl_polyvec_ops!(7);
impl_polyvec_ops!(8);

// ═══════════════════════════════════════════════════════════════════════════
// MlDsaLevel trait
// ═══════════════════════════════════════════════════════════════════════════

pub trait MlDsaLevel:
    Clone + Debug + serde::Serialize + serde::de::DeserializeOwned + 'static
{
    const K: usize;
    const L: usize;
    const ETA: u32;
    const TAU: usize;
    const GAMMA1: u32;
    const GAMMA2: u32;
    const OMEGA: usize;
    const C_TILDE_BYTES: usize;
    const D: u32;

    // Derived
    const BETA: u32;
    const ALPHA: u64;
    const BCC_BOUND: i64;
    const W1_MAX: u64;
    /// Bit width for encoding z coefficients in sigEncode (FIPS 204).
    /// = 1 + bitlen(γ₁ - 1): 18 for ML-DSA-44, 20 for ML-DSA-65/87.
    const Z_ENCODE_BITS: u32;

    type S1Vec: PolyVecOps;
    type S2Vec: PolyVecOps;
    type AMatrix: Clone + Debug;
    type CTilde: AsRef<[u8]>
        + AsMut<[u8]>
        + Clone
        + Default
        + PartialEq
        + Debug
        + serde::Serialize
        + serde::de::DeserializeOwned;

    fn s1_zero() -> Self::S1Vec;
    fn s2_zero() -> Self::S2Vec;
    fn expand_a(rho: &[u8; 32]) -> Self::AMatrix;
    fn mat_vec_mul(a: &Self::AMatrix, y: &Self::S1Vec) -> Self::S2Vec;
    fn expand_s(rho_prime: &[u8; 64]) -> (Self::S1Vec, Self::S2Vec);
    fn sample_y(seed: &[u8], nonce: u16) -> Self::S1Vec;
    fn c_tilde_new() -> Self::CTilde;
}

// ═══════════════════════════════════════════════════════════════════════════
// Generic helpers (internal)
// ═══════════════════════════════════════════════════════════════════════════

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake128, Shake256,
};

fn expand_a_entry(rho: &[u8; 32], i: u8, j: u8) -> PolyNtt {
    let mut h = Shake128::default();
    h.update(rho);
    h.update(&[j, i]);
    let mut reader = h.finalize_xof();
    let mut coeffs = [0u32; N];
    let mut idx = 0;
    while idx < N {
        let mut buf = [0u8; 3];
        reader.read(&mut buf);
        let val = ((buf[0] as u32) | ((buf[1] as u32) << 8) | ((buf[2] as u32) << 16)) & 0x7FFFFF;
        if val < Q {
            coeffs[idx] = val;
            idx += 1;
        }
    }
    PolyNtt { coeffs }
}

/// FIPS 204 Algorithm 22 (RejBoundedPoly) + Algorithm 21 (CoeffFromHalfByte).
///
/// For η=2: accept half-byte b < 15, coeff = 2 − (b mod 5).
/// For η=4: accept half-byte b < 9,  coeff = 4 − b.
fn rej_bounded_poly(rho_prime: &[u8; 64], counter: u16, eta: u32) -> Poly {
    let mut poly = Poly::zero();
    let mut h = Shake256::default();
    h.update(rho_prime);
    h.update(&counter.to_le_bytes());
    let mut reader = h.finalize_xof();
    let mut idx = 0;
    while idx < N {
        let mut buf = [0u8; 1];
        reader.read(&mut buf);
        let b = buf[0];
        let z0 = (b & 0x0F) as u32;
        let z1 = (b >> 4) as u32;
        if let Some(c) = coeff_from_half_byte(z0, eta) {
            poly.coeffs[idx] = if c < 0 {
                ((c as i64) + Q as i64) as u32
            } else {
                c as u32
            };
            idx += 1;
        }
        if idx < N {
            if let Some(c) = coeff_from_half_byte(z1, eta) {
                poly.coeffs[idx] = if c < 0 {
                    ((c as i64) + Q as i64) as u32
                } else {
                    c as u32
                };
                idx += 1;
            }
        }
    }
    poly
}

/// FIPS 204 Algorithm 21 (CoeffFromHalfByte).
#[inline]
fn coeff_from_half_byte(b: u32, eta: u32) -> Option<i32> {
    if eta == 2 {
        if b < 15 {
            Some(2 - (b % 5) as i32)
        } else {
            None
        }
    } else {
        // eta == 4
        if b < 9 {
            Some(4 - b as i32)
        } else {
            None
        }
    }
}

/// FIPS 204 Algorithm 26 (ExpandMask) — streaming bit-unpack, no rejection.
///
/// bitlen = 18 for γ₁=2^17 (ML-DSA-44), 20 for γ₁=2^19 (ML-DSA-65/87).
/// Each coefficient: read exactly `bitlen` bits from SHAKE256, coeff = γ₁ − z.
fn sample_y_generic(seed: &[u8], nonce: u16, gamma1: u32, l: usize) -> Vec<Poly> {
    let bitlen: u32 = if gamma1 == (1 << 17) { 18 } else { 20 };
    let mask: u64 = (1u64 << bitlen) - 1;
    let mut polys = Vec::with_capacity(l);
    for i in 0..l {
        let mut poly = Poly::zero();
        let mut h = Shake256::default();
        h.update(seed);
        h.update(&((nonce + i as u16).to_le_bytes()));
        let mut reader = h.finalize_xof();
        let mut bit_buf: u64 = 0;
        let mut bits_in_buf: u32 = 0;
        for j in 0..N {
            while bits_in_buf < bitlen {
                let mut byte = [0u8; 1];
                reader.read(&mut byte);
                bit_buf |= (byte[0] as u64) << bits_in_buf;
                bits_in_buf += 8;
            }
            let z_val = (bit_buf & mask) as u32;
            bit_buf >>= bitlen;
            bits_in_buf -= bitlen;
            let centered = gamma1 as i32 - z_val as i32;
            poly.coeffs[j] = if centered < 0 {
                ((centered as i64) + Q as i64) as u32
            } else {
                centered as u32
            };
        }
        polys.push(poly);
    }
    polys
}

// ═══════════════════════════════════════════════════════════════════════════
// Level implementations via macro
// ═══════════════════════════════════════════════════════════════════════════

// Helper: implement CTilde for [u8; N] where N > 32 (serde doesn't derive for large arrays)
macro_rules! impl_c_tilde_serde {
    ($n:literal) => {
        #[derive(Clone, Debug)]
        pub struct CTildeArr<const SZ: usize>(pub [u8; SZ]);

        impl<const SZ: usize> Default for CTildeArr<SZ> {
            fn default() -> Self {
                Self([0u8; SZ])
            }
        }

        impl<const SZ: usize> PartialEq for CTildeArr<SZ> {
            fn eq(&self, other: &Self) -> bool {
                self.0[..] == other.0[..]
            }
        }

        impl<const SZ: usize> AsRef<[u8]> for CTildeArr<SZ> {
            fn as_ref(&self) -> &[u8] {
                &self.0
            }
        }

        impl<const SZ: usize> AsMut<[u8]> for CTildeArr<SZ> {
            fn as_mut(&mut self) -> &mut [u8] {
                &mut self.0
            }
        }

        impl<const SZ: usize> serde::Serialize for CTildeArr<SZ> {
            fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                self.0.as_slice().serialize(s)
            }
        }

        impl<'de, const SZ: usize> serde::Deserialize<'de> for CTildeArr<SZ> {
            fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                let v: Vec<u8> = Vec::deserialize(d)?;
                if v.len() != SZ {
                    return Err(serde::de::Error::custom(format!(
                        "CTildeArr: expected {} bytes, got {}",
                        SZ,
                        v.len()
                    )));
                }
                let mut arr = [0u8; SZ];
                arr.copy_from_slice(&v);
                Ok(CTildeArr(arr))
            }
        }
    };
}

// One invocation is enough (the const generic handles all sizes)
impl_c_tilde_serde!(0);

macro_rules! define_mldsa_level {
    (
        $name:ident,
        K = $k:literal, L = $l:literal,
        ETA = $eta:literal, TAU = $tau:literal,
        GAMMA1 = $gamma1:expr, GAMMA2 = $gamma2:expr,
        OMEGA = $omega:literal, CTILDE = $ctilde:literal
    ) => {
        #[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
        pub struct $name;

        impl MlDsaLevel for $name {
            const K: usize = $k;
            const L: usize = $l;
            const ETA: u32 = $eta;
            const TAU: usize = $tau;
            const GAMMA1: u32 = $gamma1;
            const GAMMA2: u32 = $gamma2;
            const OMEGA: usize = $omega;
            const C_TILDE_BYTES: usize = $ctilde;
            const D: u32 = 13;

            const BETA: u32 = ($tau as u32) * ($eta as u32);
            const ALPHA: u64 = 2 * ($gamma2 as u64);
            const BCC_BOUND: i64 = ($gamma2 as i64) - (($tau as i64) * ($eta as i64));
            const W1_MAX: u64 = (Q as u64 - 1) / (2 * ($gamma2 as u64));
            // FIPS 204: z is encoded in (1 + bitlen(γ₁-1)) bits
            const Z_ENCODE_BITS: u32 = if $gamma1 == (1 << 17) { 18 } else { 20 };

            type S1Vec = PolyVec<$l>;
            type S2Vec = PolyVec<$k>;
            type AMatrix = [[PolyNtt; $l]; $k];
            type CTilde = CTildeArr<$ctilde>;

            fn s1_zero() -> Self::S1Vec {
                PolyVec::<$l>::zero()
            }
            fn s2_zero() -> Self::S2Vec {
                PolyVec::<$k>::zero()
            }

            fn expand_a(rho: &[u8; 32]) -> Self::AMatrix {
                std::array::from_fn(|i| {
                    std::array::from_fn(|j| expand_a_entry(rho, i as u8, j as u8))
                })
            }

            fn mat_vec_mul(a: &Self::AMatrix, y: &Self::S1Vec) -> Self::S2Vec {
                let y_ntt = y.ntt();
                let mut w_ntt: [PolyNtt; $k] = std::array::from_fn(|_| PolyNtt { coeffs: [0; N] });
                for i in 0..$k {
                    for j in 0..$l {
                        let prod = a[i][j].pointwise_mul(&y_ntt.polys[j]);
                        for kk in 0..N {
                            w_ntt[i].coeffs[kk] = (w_ntt[i].coeffs[kk] + prod.coeffs[kk]) % Q;
                        }
                    }
                }
                PolyVec {
                    polys: std::array::from_fn(|i| w_ntt[i].intt()),
                }
            }

            fn expand_s(rho_prime: &[u8; 64]) -> (Self::S1Vec, Self::S2Vec) {
                let mut s1 = Self::s1_zero();
                let mut s2 = Self::s2_zero();
                for r in 0..($l + $k) {
                    let poly = rej_bounded_poly(rho_prime, r as u16, $eta);
                    if r < $l {
                        s1.polys[r] = poly;
                    } else {
                        s2.polys[r - $l] = poly;
                    }
                }
                (s1, s2)
            }

            fn sample_y(seed: &[u8], nonce: u16) -> Self::S1Vec {
                let polys = sample_y_generic(seed, nonce, $gamma1, $l);
                let mut result = Self::s1_zero();
                for (i, p) in polys.into_iter().enumerate() {
                    result.polys[i] = p;
                }
                result
            }

            fn c_tilde_new() -> Self::CTilde {
                CTildeArr([0u8; $ctilde])
            }
        }
    };
}

define_mldsa_level!(
    MlDsa44,
    K = 4,
    L = 4,
    ETA = 2,
    TAU = 39,
    GAMMA1 = 1 << 17,
    GAMMA2 = (Q - 1) / 88,
    OMEGA = 80,
    CTILDE = 32
);

define_mldsa_level!(
    MlDsa65,
    K = 6,
    L = 5,
    ETA = 4,
    TAU = 49,
    GAMMA1 = 1 << 19,
    GAMMA2 = (Q - 1) / 32,
    OMEGA = 55,
    CTILDE = 48
);

define_mldsa_level!(
    MlDsa87,
    K = 8,
    L = 7,
    ETA = 2,
    TAU = 60,
    GAMMA1 = 1 << 19,
    GAMMA2 = (Q - 1) / 32,
    OMEGA = 75,
    CTILDE = 64
);

/// Default level for backward compatibility
pub type DefaultLevel = MlDsa65;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mldsa44_constants() {
        assert_eq!(MlDsa44::K, 4);
        assert_eq!(MlDsa44::L, 4);
        assert_eq!(MlDsa44::ETA, 2);
        assert_eq!(MlDsa44::TAU, 39);
        assert_eq!(MlDsa44::GAMMA1, 1 << 17);
        assert_eq!(MlDsa44::GAMMA2, (Q - 1) / 88);
        assert_eq!(MlDsa44::OMEGA, 80);
        assert_eq!(MlDsa44::C_TILDE_BYTES, 32);
        assert_eq!(MlDsa44::BETA, 39 * 2);
        assert_eq!(MlDsa44::ALPHA, 2 * ((Q - 1) / 88) as u64);
        assert_eq!(MlDsa44::W1_MAX, (Q as u64 - 1) / MlDsa44::ALPHA);
    }

    #[test]
    fn test_mldsa65_constants() {
        assert_eq!(MlDsa65::K, 6);
        assert_eq!(MlDsa65::L, 5);
        assert_eq!(MlDsa65::ETA, 4);
        assert_eq!(MlDsa65::TAU, 49);
        assert_eq!(MlDsa65::GAMMA1, 1 << 19);
        assert_eq!(MlDsa65::GAMMA2, (Q - 1) / 32);
        assert_eq!(MlDsa65::OMEGA, 55);
        assert_eq!(MlDsa65::C_TILDE_BYTES, 48);
        assert_eq!(MlDsa65::BETA, 49 * 4);
        assert_eq!(MlDsa65::ALPHA, 523776);
        assert_eq!(MlDsa65::BCC_BOUND, 261692);
        assert_eq!(MlDsa65::W1_MAX, 16);
    }

    #[test]
    fn test_mldsa87_constants() {
        assert_eq!(MlDsa87::K, 8);
        assert_eq!(MlDsa87::L, 7);
        assert_eq!(MlDsa87::ETA, 2);
        assert_eq!(MlDsa87::TAU, 60);
        assert_eq!(MlDsa87::GAMMA1, 1 << 19);
        assert_eq!(MlDsa87::GAMMA2, (Q - 1) / 32);
        assert_eq!(MlDsa87::OMEGA, 75);
        assert_eq!(MlDsa87::C_TILDE_BYTES, 64);
        assert_eq!(MlDsa87::BETA, 60 * 2);
    }

    #[test]
    fn test_expand_a_mldsa65() {
        let rho = [0u8; 32];
        let a = MlDsa65::expand_a(&rho);
        // Check dimensions: K=6 rows, L=5 cols
        assert_eq!(a.len(), 6);
        assert_eq!(a[0].len(), 5);
    }

    #[test]
    fn test_expand_a_mldsa44() {
        let rho = [0u8; 32];
        let a = MlDsa44::expand_a(&rho);
        assert_eq!(a.len(), 4);
        assert_eq!(a[0].len(), 4);
    }

    #[test]
    fn test_expand_s_mldsa65() {
        let rp = [0u8; 64];
        let (s1, s2) = MlDsa65::expand_s(&rp);
        assert_eq!(s1.polys.len(), 5);
        assert_eq!(s2.polys.len(), 6);
    }

    #[test]
    fn test_sample_y_mldsa65() {
        let seed = [0u8; 32];
        let y = MlDsa65::sample_y(&seed, 0);
        assert_eq!(y.polys.len(), 5);
        for poly in &y.polys {
            for i in 0..N {
                let c = poly.coeff_centered(i).unsigned_abs();
                assert!(c <= MlDsa65::GAMMA1);
            }
        }
    }

    #[test]
    fn test_polyvec_ops_trait() {
        let v: PolyVec<5> = PolyVecOps::zero();
        assert_eq!(v.num_polys(), 5);
        let v4: PolyVec<4> = PolyVecOps::zero();
        assert_eq!(v4.num_polys(), 4);
    }
}

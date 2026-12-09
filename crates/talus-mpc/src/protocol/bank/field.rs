//! The fields the bank generation computes in: the two base fields of the material and the
//! interface they share with the check fields of [`super::extension`].
//!
//! **What.** [`Field`] is the arithmetic the generation needs from a finite field: ring
//! operations, small constants (the evaluation points `1..=n`), uniform sampling, inversion
//! of public elements, and a fixed-length byte encoding. [`Gf256`] is GF(2^8) (the Boolean
//! side of the material: AND triples and the Boolean half of a daBit) and [`Fq`] is F_q, the
//! ML-DSA field (arithmetic triples and the arithmetic half of a daBit).
//!
//! **How to use.** Generic code takes `F: Field` and calls the methods; messages are
//! [`encode_all`] / [`decode_all`] of a vector, which is the concatenation of the fixed-length
//! encodings without a length prefix.
//!
//! **How it works.** GF(2^8) uses the AES polynomial `x^8 + x^4 + x^3 + x + 1` and a
//! branch-free shift-and-add product. F_q uses the reductions of `talus_core::ring`. Sampling
//! draws exactly the values the networked run draws from the same generator, so that a run
//! with the same seed produces the same shares.

use rand::{Rng, RngCore};
use talus_core::params::Q;
use talus_core::ring::{mod_add, mod_mul, mod_sub};

/// A finite field as the bank generation uses it.
pub(super) trait Field: Copy + PartialEq + std::fmt::Debug {
    /// Bytes of one encoded element.
    const ENCODED_BYTES: usize;

    /// The additive identity.
    fn zero() -> Self;
    /// The multiplicative identity.
    fn one() -> Self;
    /// `self + other`.
    fn add(self, other: Self) -> Self;
    /// `self - other`.
    fn sub(self, other: Self) -> Self;
    /// `self * other`.
    fn mul(self, other: Self) -> Self;
    /// The element that represents the small integer `i` (the evaluation point of party `i`).
    fn from_int(i: u64) -> Self;
    /// A uniformly random element.
    fn random<R: RngCore + ?Sized>(rng: &mut R) -> Self;
    /// The inverse of a public, non-zero element (not constant time).
    fn inverse(self) -> Self;
    /// Append the encoding of `self` to `out`.
    fn encode(&self, out: &mut Vec<u8>);
    /// The element encoded by `bytes` (exactly [`Self::ENCODED_BYTES`] long); `None` if the
    /// encoding is not canonical.
    fn decode(bytes: &[u8]) -> Option<Self>;

    /// `self^exponent` by square and multiply.
    fn pow(self, mut exponent: u128) -> Self {
        let mut result = Self::one();
        let mut base = self;
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = result.mul(base);
            }
            base = base.mul(base);
            exponent >>= 1;
        }
        result
    }
}

/// The concatenated encodings of `values`.
pub(super) fn encode_all<F: Field>(values: &[F]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * F::ENCODED_BYTES);
    for v in values {
        v.encode(&mut out);
    }
    out
}

/// The values encoded by [`encode_all`]; `None` if the length is not a multiple of the
/// element size or an element is not canonical.
pub(super) fn decode_all<F: Field>(bytes: &[u8]) -> Option<Vec<F>> {
    if !bytes.len().is_multiple_of(F::ENCODED_BYTES) {
        return None;
    }
    bytes.chunks(F::ENCODED_BYTES).map(F::decode).collect()
}

/// GF(2^8) with the AES reduction polynomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Gf256(pub u8);

/// The low byte of the AES reduction polynomial `x^8 + x^4 + x^3 + x + 1`.
const AES_REDUCTION: u8 = 0x1b;
/// `x^254 = x^(-1)` in GF(2^8), whose multiplicative group has order 255.
const GF256_INVERSE_EXPONENT: u128 = 254;

/// The GF(2^8) product of `a` and `b`, without data-dependent branches.
fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut product = 0u8;
    for _ in 0..8 {
        let take = 0u8.wrapping_sub(b & 1);
        product ^= a & take;
        let carry = 0u8.wrapping_sub(a >> 7);
        a = (a << 1) ^ (AES_REDUCTION & carry);
        b >>= 1;
    }
    product
}

impl Field for Gf256 {
    const ENCODED_BYTES: usize = 1;

    fn zero() -> Self {
        Gf256(0)
    }
    fn one() -> Self {
        Gf256(1)
    }
    fn add(self, other: Self) -> Self {
        Gf256(self.0 ^ other.0)
    }
    fn sub(self, other: Self) -> Self {
        Gf256(self.0 ^ other.0)
    }
    fn mul(self, other: Self) -> Self {
        Gf256(gf256_mul(self.0, other.0))
    }
    fn from_int(i: u64) -> Self {
        Gf256(i as u8)
    }
    fn random<R: RngCore + ?Sized>(rng: &mut R) -> Self {
        Gf256(rng.gen())
    }
    fn inverse(self) -> Self {
        self.pow(GF256_INVERSE_EXPONENT)
    }
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(self.0);
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        match bytes {
            [b] => Some(Gf256(*b)),
            _ => None,
        }
    }
}

/// F_q, the ML-DSA field (FIPS 204: q = 8380417), in canonical form `[0, q)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Fq(pub u32);

impl Field for Fq {
    const ENCODED_BYTES: usize = 4;

    fn zero() -> Self {
        Fq(0)
    }
    fn one() -> Self {
        Fq(1)
    }
    fn add(self, other: Self) -> Self {
        Fq(mod_add(self.0, other.0))
    }
    fn sub(self, other: Self) -> Self {
        Fq(mod_sub(self.0, other.0))
    }
    fn mul(self, other: Self) -> Self {
        Fq(mod_mul(self.0, other.0))
    }
    fn from_int(i: u64) -> Self {
        Fq((i % u64::from(Q)) as u32)
    }
    fn random<R: RngCore + ?Sized>(rng: &mut R) -> Self {
        Fq(rng.gen_range(0..Q))
    }
    fn inverse(self) -> Self {
        self.pow(u128::from(Q - 2))
    }
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes());
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        let value = u32::from_le_bytes(bytes.try_into().ok()?);
        (value < Q).then_some(Fq(value))
    }
}

impl Fq {
    /// The element `-1 = q - 1`.
    pub(super) const MINUS_ONE: Fq = Fq(Q - 1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverses_are_inverses() {
        for v in [1u8, 2, 3, 0x53, 0xff] {
            assert_eq!(Gf256(v).mul(Gf256(v).inverse()), Gf256::one());
        }
        for v in [1u32, 2, 12345, Q - 1] {
            assert_eq!(Fq(v).mul(Fq(v).inverse()), Fq::one());
        }
    }

    #[test]
    fn the_aes_field_multiplies_as_specified() {
        // FIPS 197, section 4.2: {57} * {83} = {c1}.
        assert_eq!(Gf256(0x57).mul(Gf256(0x83)), Gf256(0xc1));
    }

    #[test]
    fn non_canonical_encodings_are_refused() {
        assert_eq!(Fq::decode(&Q.to_le_bytes()), None);
        assert_eq!(Fq::decode(&[1, 0, 0]), None);
        assert_eq!(decode_all::<Fq>(&[0; 7]), None);
        assert_eq!(
            decode_all::<Fq>(&encode_all(&[Fq(5), Fq(Q - 1)])),
            Some(vec![Fq(5), Fq(Q - 1)])
        );
    }
}

//! The check fields: large extension fields in which the bank generation verifies products
//! and bit relations with random public challenges.
//!
//! **What.** [`FqExt`] is F_{q^11}, the check field of the F_q material; [`Gf2Ext`] is
//! GF(2^240), the check field of the GF(2^8) material. Each contains its base field
//! ([`embed_fq`], [`embed_gf256`]), so a relation between base-field shares can be tested at a
//! random point of the large field, where a false relation survives with probability about
//! `degree / |field|`. [`CheckField::from_coin`] turns the bytes of a public coin into a
//! uniform element.
//!
//! **How to use.** Through the [`super::field::Field`] interface, plus the two embeddings and
//! [`CheckField::from_coin`].
//!
//! **How it works.**
//! * F_{q^11} is `F_q[x] / (x^11 - 2)`; an element is its 11 coefficients. Multiplication is
//!   schoolbook with the reduction `x^11 = 2`; the inverse is `a^(q^11 - 2)`.
//! * GF(2^240) is represented in a polynomial basis (four 64-bit words, 240 bits) with Barrett
//!   reduction by the constants `MU` and `F_LOW` of [`super::tower`]. Its byte encoding is in a
//!   second basis, the tower basis in which GF(2^8) sits as a subfield; the tables `PT` and
//!   `TP` change between the two. The embedding of GF(2^8) maps each of its 8 basis bits to
//!   the image of the corresponding tower-basis bit.
//! * Carry-less 64-bit products are computed in portable code with masks instead of branches
//!   (this crate allows no `unsafe`, so no CPU carry-less-multiply instruction); the results
//!   are the same, only slower.
//! * The Horner evaluation of the aggregate bit check (many GF(2^8) values at one fixed
//!   GF(2^240) point) goes through [`Gf2ExtHorner`] instead: precomputed rows and masked XORs,
//!   no carry-less product per value. The value is the same.

use std::sync::OnceLock;

use rand::{Rng, RngCore};
use talus_core::params::Q;
use talus_core::ring::{mod_add, mod_mul, mod_sub};

use super::field::{Field, Fq, Gf256};
use super::tower::{F_LOW, MU, PT, TP};

/// A sequential byte stream from which a public coin is read.
pub(super) trait CoinStream {
    /// Fill `out` with the next bytes of the stream.
    fn read(&mut self, out: &mut [u8]);
}

/// A check field: a [`Field`] whose elements can be derived from a public coin.
pub(super) trait CheckField: Field {
    /// A uniform element read from `stream`.
    fn from_coin(stream: &mut dyn CoinStream) -> Self;
}

/// Degree of F_{q^11} over F_q.
const FQ_EXT_DEGREE: usize = 11;
/// The constant `c` of the reduction polynomial `x^11 - c`.
const FQ_EXT_REDUCTION: u32 = 2;
/// Bytes read per coin candidate for an F_q coefficient (rejection sampling of 23-bit values).
const COIN_CANDIDATE_BYTES: usize = 3;
/// Mask of the 23 low bits of a candidate (q < 2^23).
const COIN_CANDIDATE_MASK: u32 = (1 << 23) - 1;
/// Number of 64-bit words needed for the exponent `q^11 - 2` of the inverse.
const FQ_EXT_EXPONENT_WORDS: usize = 5;

/// An element of F_{q^11} = F_q[x] / (x^11 - 2), coefficients in canonical form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FqExt(pub [u32; FQ_EXT_DEGREE]);

/// The F_q element `b` as an element of F_{q^11}.
pub(super) fn embed_fq(b: Fq) -> FqExt {
    let mut coefficients = [0u32; FQ_EXT_DEGREE];
    coefficients[0] = b.0;
    FqExt(coefficients)
}

impl FqExt {
    /// The exponent `q^11 - 2` as little-endian 64-bit words.
    fn inverse_exponent() -> [u64; FQ_EXT_EXPONENT_WORDS] {
        let mut e = [0u64; FQ_EXT_EXPONENT_WORDS];
        e[0] = 1;
        for _ in 0..FQ_EXT_DEGREE {
            let mut carry: u128 = 0;
            for word in e.iter_mut() {
                let v = u128::from(*word) * u128::from(Q) + carry;
                *word = v as u64;
                carry = v >> 64;
            }
        }
        let mut borrow = 2u64;
        for word in e.iter_mut() {
            let (v, underflow) = word.overflowing_sub(borrow);
            *word = v;
            borrow = u64::from(underflow);
        }
        e
    }
}

impl Field for FqExt {
    const ENCODED_BYTES: usize = 4 * FQ_EXT_DEGREE;

    fn zero() -> Self {
        FqExt([0; FQ_EXT_DEGREE])
    }
    fn one() -> Self {
        embed_fq(Fq(1))
    }
    fn add(self, other: Self) -> Self {
        let mut c = [0; FQ_EXT_DEGREE];
        for (i, ci) in c.iter_mut().enumerate() {
            *ci = mod_add(self.0[i], other.0[i]);
        }
        FqExt(c)
    }
    fn sub(self, other: Self) -> Self {
        let mut c = [0; FQ_EXT_DEGREE];
        for (i, ci) in c.iter_mut().enumerate() {
            *ci = mod_sub(self.0[i], other.0[i]);
        }
        FqExt(c)
    }
    fn mul(self, other: Self) -> Self {
        let mut wide = [0u32; 2 * FQ_EXT_DEGREE - 1];
        for i in 0..FQ_EXT_DEGREE {
            for j in 0..FQ_EXT_DEGREE {
                wide[i + j] = mod_add(wide[i + j], mod_mul(self.0[i], other.0[j]));
            }
        }
        let mut c = [0u32; FQ_EXT_DEGREE];
        for (i, ci) in c.iter_mut().enumerate() {
            let high = wide.get(i + FQ_EXT_DEGREE).copied().unwrap_or(0);
            *ci = mod_add(wide[i], mod_mul(FQ_EXT_REDUCTION, high));
        }
        FqExt(c)
    }
    fn from_int(i: u64) -> Self {
        embed_fq(Fq::from_int(i))
    }
    fn random<R: RngCore + ?Sized>(rng: &mut R) -> Self {
        let mut c = [0u32; FQ_EXT_DEGREE];
        for x in c.iter_mut() {
            *x = rng.gen_range(0..Q);
        }
        FqExt(c)
    }
    fn inverse(self) -> Self {
        let mut result = Self::one();
        let mut base = self;
        for word in Self::inverse_exponent() {
            for bit in 0..64 {
                if (word >> bit) & 1 == 1 {
                    result = result.mul(base);
                }
                base = base.mul(base);
            }
        }
        result
    }
    fn encode(&self, out: &mut Vec<u8>) {
        for c in &self.0 {
            out.extend_from_slice(&c.to_le_bytes());
        }
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::ENCODED_BYTES {
            return None;
        }
        let mut c = [0u32; FQ_EXT_DEGREE];
        for (i, chunk) in bytes.chunks(4).enumerate() {
            c[i] = Fq::decode(chunk)?.0;
        }
        Some(FqExt(c))
    }
}

impl CheckField for FqExt {
    /// Each coefficient by rejection sampling: three bytes, big-endian, low 23 bits, kept if
    /// below q.
    fn from_coin(stream: &mut dyn CoinStream) -> Self {
        let mut c = [0u32; FQ_EXT_DEGREE];
        let mut filled = 0;
        while filled < FQ_EXT_DEGREE {
            let mut candidate = [0u8; COIN_CANDIDATE_BYTES];
            stream.read(&mut candidate);
            let v = u32::from_be_bytes([0, candidate[0], candidate[1], candidate[2]])
                & COIN_CANDIDATE_MASK;
            if v < Q {
                c[filled] = v;
                filled += 1;
            }
        }
        FqExt(c)
    }
}

/// Bits of GF(2^240).
const GF2_EXT_BITS: usize = 240;
/// Bytes of an encoded GF(2^240) element.
const GF2_EXT_BYTES: usize = GF2_EXT_BITS / 8;
/// Mask of the used bits of the top word (240 = 3 * 64 + 48).
const TOP_WORD_MASK: u64 = (1 << 48) - 1;

/// An element of GF(2^240) in the polynomial basis (bit `i` of word `i / 64` is the
/// coefficient of `x^i`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Gf2Ext(pub [u64; 4]);

/// The carry-less product of two 64-bit words, as (low word, high word). Branch-free: each
/// bit of `b` selects `a << i` through a mask.
fn carryless_mul(a: u64, b: u64) -> (u64, u64) {
    let mut product: u128 = 0;
    for i in 0..64 {
        let select = 0u128.wrapping_sub(u128::from((b >> i) & 1));
        product ^= (u128::from(a) << i) & select;
    }
    (product as u64, (product >> 64) as u64)
}

/// The carry-less product of two 256-bit values (eight words).
fn mul_256(a: &[u64; 4], b: &[u64; 4]) -> [u64; 8] {
    let mut r = [0u64; 8];
    for i in 0..4 {
        for j in 0..4 {
            let (lo, hi) = carryless_mul(a[i], b[j]);
            r[i + j] ^= lo;
            r[i + j + 1] ^= hi;
        }
    }
    r
}

/// Bits 240 and up of a 512-bit value, as a 256-bit value.
fn shift_right_240(c: &[u64; 8]) -> [u64; 4] {
    let mut o = [0u64; 4];
    for i in 0..4 {
        o[i] = (c[3 + i] >> 48) | (c[4 + i] << 16);
    }
    o
}

/// The GF(2)-linear map with matrix rows `m` applied to `v`: bit `j` of the result is the
/// parity of `v AND m[j]`.
fn apply_basis_change(v: &[u64; 4], m: &[[u64; 4]; GF2_EXT_BITS]) -> [u64; 4] {
    let mut o = [0u64; 4];
    for (j, row) in m.iter().enumerate() {
        let ones = (v[0] & row[0]).count_ones()
            ^ (v[1] & row[1]).count_ones()
            ^ (v[2] & row[2]).count_ones()
            ^ (v[3] & row[3]).count_ones();
        o[j / 64] |= u64::from(ones & 1) << (j % 64);
    }
    o
}

/// The images of the 8 basis bits of GF(2^8) in GF(2^240) (tower-basis bit `i`, mapped to the
/// polynomial basis).
fn byte_basis() -> &'static [[u64; 4]; 8] {
    static TABLE: OnceLock<[[u64; 4]; 8]> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = [[0u64; 4]; 8];
        for (bit, image) in table.iter_mut().enumerate() {
            let mut tower = [0u64; 4];
            tower[0] = 1 << bit;
            *image = apply_basis_change(&tower, &TP);
        }
        table
    })
}

/// The GF(2^8) element `b` as an element of GF(2^240).
pub(super) fn embed_gf256(b: Gf256) -> Gf2Ext {
    let mut o = [0u64; 4];
    for (bit, image) in byte_basis().iter().enumerate() {
        let select = 0u64.wrapping_sub(u64::from((b.0 >> bit) & 1));
        for l in 0..4 {
            o[l] ^= image[l] & select;
        }
    }
    Gf2Ext(o)
}

impl Field for Gf2Ext {
    const ENCODED_BYTES: usize = GF2_EXT_BYTES;

    fn zero() -> Self {
        Gf2Ext([0; 4])
    }
    fn one() -> Self {
        embed_gf256(Gf256(1))
    }
    fn add(self, other: Self) -> Self {
        let (a, b) = (self.0, other.0);
        Gf2Ext([a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]])
    }
    fn sub(self, other: Self) -> Self {
        self.add(other)
    }
    /// Product, then Barrett reduction: `quotient = ((c >> 240) * MU) >> 240`, remainder
    /// `c - quotient * F_LOW` on the low 240 bits.
    fn mul(self, other: Self) -> Self {
        let wide = mul_256(&self.0, &other.0);
        let quotient = shift_right_240(&mul_256(&shift_right_240(&wide), &MU));
        let correction = mul_256(&quotient, &F_LOW);
        let mut r = [0u64; 4];
        for i in 0..4 {
            r[i] = wide[i] ^ correction[i];
        }
        r[3] &= TOP_WORD_MASK;
        Gf2Ext(r)
    }
    fn from_int(i: u64) -> Self {
        embed_gf256(Gf256(i as u8))
    }
    fn random<R: RngCore + ?Sized>(rng: &mut R) -> Self {
        let w0: u64 = rng.gen();
        let w1: u64 = rng.gen();
        let w2: u64 = rng.gen();
        let w3: u64 = rng.gen::<u64>() & TOP_WORD_MASK;
        Gf2Ext([w0, w1, w2, w3])
    }
    /// `a^(2^240 - 2) = a^2 * a^4 * ... * a^(2^239)`.
    fn inverse(self) -> Self {
        let mut result = Self::one();
        let mut square = self;
        for _ in 1..GF2_EXT_BITS {
            square = square.mul(square);
            result = result.mul(square);
        }
        result
    }
    fn encode(&self, out: &mut Vec<u8>) {
        let tower = apply_basis_change(&self.0, &PT);
        let bytes: Vec<u8> = tower.iter().flat_map(|w| w.to_le_bytes()).collect();
        out.extend_from_slice(&bytes[..GF2_EXT_BYTES]);
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != GF2_EXT_BYTES {
            return None;
        }
        let mut padded = [0u8; 32];
        padded[..GF2_EXT_BYTES].copy_from_slice(bytes);
        let mut tower = [0u64; 4];
        for (i, word) in tower.iter_mut().enumerate() {
            let mut le = [0u8; 8];
            le.copy_from_slice(&padded[8 * i..8 * i + 8]);
            *word = u64::from_le_bytes(le);
        }
        Some(Gf2Ext(apply_basis_change(&tower, &TP)))
    }
}

impl CheckField for Gf2Ext {
    /// The next 30 bytes of the stream, decoded (every 240-bit string is an element).
    fn from_coin(stream: &mut dyn CoinStream) -> Self {
        let mut bytes = [0u8; GF2_EXT_BYTES];
        stream.read(&mut bytes);
        Self::decode(&bytes).expect("30 bytes always decode")
    }
}

/// Bits per word of a [`Gf2Ext`].
const WORD_BITS: usize = 64;

/// Multiplication by one fixed element of GF(2^240), precomputed.
///
/// **What.** `Gf2ExtScaler::new(c).apply(z)` is `z.mul(c)`, the same value, for every element
/// `z`.
///
/// **How to use.** Build it once for the fixed factor `c` (240 ordinary products), then call
/// [`Gf2ExtScaler::apply`] for each product. It pays off when one factor is used many times, as
/// in a Horner evaluation at a public challenge.
///
/// **How it works.** Multiplication by `c` is GF(2)-linear in `z`: `z * c` is the XOR of the
/// rows `x^i * c` (reduced) over the bits `i` of `z` that are set. Each row is selected with a
/// mask, not a branch, so the time does not depend on `z`. This replaces the 48 portable
/// carry-less 64-bit products of [`Gf2Ext::mul`] by 240 masked XORs of four words, which is
/// much faster without a CPU carry-less-multiply instruction.
pub(super) struct Gf2ExtScaler {
    /// Row `i` is `x^i * c` in the polynomial basis.
    rows: Box<[[u64; 4]; GF2_EXT_BITS]>,
}

impl Gf2ExtScaler {
    /// The scaler for the factor `c`.
    pub(super) fn new(c: Gf2Ext) -> Self {
        let mut rows = Box::new([[0u64; 4]; GF2_EXT_BITS]);
        for (i, row) in rows.iter_mut().enumerate() {
            let mut monomial = [0u64; 4];
            monomial[i / WORD_BITS] = 1 << (i % WORD_BITS);
            *row = Gf2Ext(monomial).mul(c).0;
        }
        Gf2ExtScaler { rows }
    }

    /// `z * c`. Only the 240 bits of a canonical element are read (every [`Gf2Ext`] value is
    /// canonical: its top 16 bits are zero).
    pub(super) fn apply(&self, z: Gf2Ext) -> Gf2Ext {
        let mut product = [0u64; 4];
        for (&word, rows) in z.0.iter().zip(self.rows.chunks(WORD_BITS)) {
            let mut bits = word;
            for row in rows {
                let select = (bits & 1).wrapping_neg();
                bits >>= 1;
                for (out, row_word) in product.iter_mut().zip(row) {
                    *out ^= row_word & select;
                }
            }
        }
        Gf2Ext(product)
    }
}

/// Terms per block of [`Gf2ExtHorner`]. A measured tuning value: per term the evaluator does
/// 8 masked row XORs plus `240 / HORNER_BLOCK` for the block step, and its set-up costs about
/// `9 * HORNER_BLOCK + 240` ordinary products.
const HORNER_BLOCK: usize = 32;

/// Bits of a GF(2^8) element.
const BYTE_BITS: usize = 8;

/// The Horner evaluation, in GF(2^240), of a sequence of GF(2^8) values at a fixed point.
///
/// **What.** After [`Gf2ExtHorner::push`] of `e_0, ..., e_{D-1}`, [`Gf2ExtHorner::finish`]
/// returns `sum_t embed(e_t) * c^(D-1-t)`, exactly the value of the loop
/// `z = z.mul(c).add(embed_gf256(e_t))` started at zero.
///
/// **How to use.** `new(c)`, then `push` each value in order, then `finish`.
///
/// **How it works.** The values are taken in blocks of [`HORNER_BLOCK`]. A full block
/// `e_0, ..., e_{B-1}` updates `z` to `z * c^B + sum_j embed(e_j) * c^(B-1-j)`. The product by
/// `c^B` goes through a [`Gf2ExtScaler`]. Each term is a GF(2^8) value, so its product with a
/// power of `c` is the XOR of at most 8 precomputed rows `embed(bit b) * c^k`, selected with
/// masks. The rows and the scaler depend only on `c`; nothing branches on or indexes by the
/// values, so the time does not depend on them.
pub(super) struct Gf2ExtHorner {
    /// `c^k` for `k` in `0..=HORNER_BLOCK`.
    powers: Vec<Gf2Ext>,
    /// Entry `k`, row `b`: the image of GF(2^8) basis bit `b`, times `c^k`.
    term_rows: Vec<[[u64; 4]; BYTE_BITS]>,
    /// Multiplication by `c^HORNER_BLOCK`.
    block_scaler: Gf2ExtScaler,
    /// The values of the current, incomplete block.
    pending: Vec<Gf256>,
    /// The value of the completed blocks.
    value: Gf2Ext,
}

impl Gf2ExtHorner {
    /// An evaluator at the point `c`, with no values yet.
    pub(super) fn new(c: Gf2Ext) -> Self {
        let mut powers = Vec::with_capacity(HORNER_BLOCK + 1);
        powers.push(Gf2Ext::one());
        for k in 0..HORNER_BLOCK {
            powers.push(powers[k].mul(c));
        }
        let basis = byte_basis();
        let term_rows = powers[..HORNER_BLOCK]
            .iter()
            .map(|&power| basis.map(|image| Gf2Ext(image).mul(power).0))
            .collect();
        let block_scaler = Gf2ExtScaler::new(powers[HORNER_BLOCK]);
        Gf2ExtHorner {
            powers,
            term_rows,
            block_scaler,
            pending: Vec::with_capacity(HORNER_BLOCK),
            value: Gf2Ext::zero(),
        }
    }

    /// Append the next value `e`.
    pub(super) fn push(&mut self, e: Gf256) {
        self.pending.push(e);
        if self.pending.len() == HORNER_BLOCK {
            self.value = self.block_scaler.apply(self.value).add(self.pending_sum());
            self.pending.clear();
        }
    }

    /// The value of all the values pushed.
    pub(super) fn finish(self) -> Gf2Ext {
        let shift = self.powers[self.pending.len()];
        self.value.mul(shift).add(self.pending_sum())
    }

    /// `sum_j embed(e_j) * c^(L-1-j)` over the `L` pending values `e_j`.
    fn pending_sum(&self) -> Gf2Ext {
        let mut sum = [0u64; 4];
        let last = self.pending.len().saturating_sub(1);
        for (j, e) in self.pending.iter().enumerate() {
            let rows = &self.term_rows[last - j];
            for (bit, row) in rows.iter().enumerate() {
                let select = u64::from((e.0 >> bit) & 1).wrapping_neg();
                for (out, row_word) in sum.iter_mut().zip(row) {
                    *out ^= row_word & select;
                }
            }
        }
        Gf2Ext(sum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn extension_fields_are_fields() {
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        for _ in 0..4 {
            let a = FqExt::random(&mut rng);
            let b = FqExt::random(&mut rng);
            assert_eq!(a.mul(a.inverse()), FqExt::one());
            assert_eq!(a.mul(b), b.mul(a));
            let x = Gf2Ext::random(&mut rng);
            let y = Gf2Ext::random(&mut rng);
            assert_eq!(x.mul(x.inverse()), Gf2Ext::one());
            assert_eq!(x.mul(y), y.mul(x));
            assert_eq!(
                Gf2Ext::decode(&crate::protocol::bank::field::encode_all(&[x])),
                Some(x)
            );
        }
    }

    #[test]
    fn the_embeddings_are_ring_maps() {
        for (a, b) in [(3u8, 7u8), (0x57, 0x83), (0xff, 0x02)] {
            let product = embed_gf256(Gf256(a).mul(Gf256(b)));
            assert_eq!(product, embed_gf256(Gf256(a)).mul(embed_gf256(Gf256(b))));
            let sum = embed_gf256(Gf256(a).add(Gf256(b)));
            assert_eq!(sum, embed_gf256(Gf256(a)).add(embed_gf256(Gf256(b))));
        }
        let (a, b) = (Fq(1234567), Fq(Q - 5));
        assert_eq!(embed_fq(a.mul(b)), embed_fq(a).mul(embed_fq(b)));
    }

    #[test]
    fn the_scaler_is_the_product() {
        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let edge = [
            Gf2Ext::zero(),
            Gf2Ext::one(),
            Gf2Ext([u64::MAX, u64::MAX, u64::MAX, TOP_WORD_MASK]),
        ];
        for _ in 0..4 {
            let c = Gf2Ext::random(&mut rng);
            let scaler = Gf2ExtScaler::new(c);
            for z in edge {
                assert_eq!(scaler.apply(z), z.mul(c));
            }
            for _ in 0..64 {
                let z = Gf2Ext::random(&mut rng);
                assert_eq!(scaler.apply(z), z.mul(c));
            }
        }
        for c in edge {
            let z = Gf2Ext::random(&mut rng);
            assert_eq!(Gf2ExtScaler::new(c).apply(z), z.mul(c));
        }
    }

    #[test]
    fn the_blocked_horner_is_the_plain_horner() {
        // Lengths around one, two and three blocks, plus one long run of 128 blocks and 3 terms.
        let lengths = [
            0,
            1,
            HORNER_BLOCK - 1,
            HORNER_BLOCK,
            HORNER_BLOCK + 1,
            2 * HORNER_BLOCK - 1,
            2 * HORNER_BLOCK,
            2 * HORNER_BLOCK + 1,
            3 * HORNER_BLOCK - 1,
            3 * HORNER_BLOCK,
            3 * HORNER_BLOCK + 1,
            128 * HORNER_BLOCK + 3,
        ];
        let mut points = vec![
            Gf2Ext::zero(),
            Gf2Ext::one(),
            Gf2Ext([u64::MAX, u64::MAX, u64::MAX, TOP_WORD_MASK]),
        ];
        for seed in 12..16 {
            points.push(Gf2Ext::random(&mut ChaCha20Rng::seed_from_u64(seed)));
        }
        let mut rng = ChaCha20Rng::seed_from_u64(16);
        for (p, &point) in points.iter().enumerate() {
            for length in lengths {
                let patterns: [(&str, Vec<Gf256>); 3] = [
                    ("random", (0..length).map(|_| Gf256(rng.gen())).collect()),
                    ("all 0x00", vec![Gf256(0x00); length]),
                    ("all 0xFF", vec![Gf256(0xFF); length]),
                ];
                for (pattern, values) in patterns {
                    // The old loop is the reference.
                    let mut plain = Gf2Ext::zero();
                    let mut blocked = Gf2ExtHorner::new(point);
                    for &e in &values {
                        plain = plain.mul(point).add(embed_gf256(e));
                        blocked.push(e);
                    }
                    assert_eq!(
                        blocked.finish(),
                        plain,
                        "point {p}, length {length}, values {pattern}"
                    );
                }
            }
        }
    }
}

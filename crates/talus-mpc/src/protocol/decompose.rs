//! Exact FIPS 204 decomposition of the nonce commitment on shares (paper: preprocessing,
//! conversion step).
//!
//! **What.** Each party holds bit shares of a full-field mask `R` and the opened value
//! `B' = W + R mod q` for every coefficient (lane). [`convert`] computes bit shares of
//! `W = (B' - R) mod q` and of its FIPS 204 decomposition: the high part `w1` (`HighBits`) and
//! the low part `W mod alpha`. Neither `W` nor any intermediate value is opened.
//!
//! **How to use.** Build the opened value with [`public_word`] and the mask with
//! [`shared_word`], then call [`convert`] on a [`LaneCircuit`] with one lane per coefficient.
//! The circuit's multiplier decides whether this runs between the parties
//! ([`BeaverMultiplier`](super::lanes::BeaverMultiplier), which needs
//! [`super::clearance::products_per_lane`] triples per lane for decomposition plus clearance)
//! or in the clear (for sizing and tests). The two `gamma2` of FIPS 204 are supported:
//! `(q - 1) / 32` (ML-DSA-65 and ML-DSA-87, `w1` of [`HIGH_BITS`] bits) and `(q - 1) / 88`
//! (ML-DSA-44, `w1` of [`HIGH_BITS_44`] bits); [`high_bits`] and [`low_bits`] give the widths
//! of the output. Other values fail with [`ProtocolError::Unsupported`].
//!
//! **How it works.** Subtraction mod q is a 23-bit subtraction with borrow, corrected by
//! `2^23 - q` when it borrows.
//!
//! *`gamma2 = (q - 1) / 32`.* Write `W = s + 2^9 v + 2^19 u` with `s`, `v`, `u` of 9, 10 and 4
//! bits. Since `alpha = 2 gamma2 = 1023 * 2^9` and `2^19 = alpha + 2^9`,
//! `W = s + 2^9 (u + v) + alpha u`. With `e = [u + v >= 1023]` (one subtraction suffices, as
//! `u + v <= 1038`), `x = s + 2^9 (u + v - 1023 e)` is `W mod alpha` and `u + e` the quotient.
//! FIPS 204 `Decompose` centres the remainder: `r1 = u + e + [x > gamma2]`. Its special case
//! `W - r0 = q - 1` gives `r1 = 16`, which FIPS 204 maps to 0; keeping the low 4 bits of `r1`
//! does exactly that.
//!
//! *`gamma2 = (q - 1) / 88`* (paper, appendix on the conversion and clearance, lemma
//! "Decomposition at level 44"). Here `alpha = 93 * 2^11` and `1023 = 11 * 93`. Write
//! `W = s + 2^11 v + 2^21 u` with `s`, `v`, `u` of 11, 10 and 2 bits, and `t = 1024 u + v =
//! 1023 u + (u + v)`. With `e = [u + v >= 1023]` (`u + v <= 1025`), `rho = u + v - 1023 e` is
//! `t mod 1023`; ten comparisons `[rho >= 93 j]` give the one-hot `[h = j]` of
//! `h = floor(rho / 93) <= 10`, from which `93 h` is a linear combination, and
//! `r = rho - 93 h < 93`. Then `x = s + 2^11 r` is `W mod alpha` (18 bits) and
//! `W = alpha (11 (u + e) + h) + x`. With `delta = [x > gamma2]` the centred quotient is
//! `H = 11 (u + e) + h + delta <= 44`, and FIPS 204 maps `H = 44` (only on the stripe
//! `W - r0 = q - 1`) to 0. The circuit forms the one-hot of `h + delta` in `0..=11` from the ten
//! products `[h = j] delta`, takes `(h + delta) mod 11` and the carry `[h + delta = 11]` as linear
//! combinations, and returns `w1 = 11 ((u + e + carry) mod 4) + (h + delta) mod 11`, which is
//! `H mod 44 = HighBits(W)`.
//!
//! At both values the low part returned is `x`, not the centred `r0`; the clearance test
//! ([`super::clearance`]) is written for `x`.

use super::checked_open::Q;
use super::lanes::{LaneCircuit, Multiplier, Wire, Word};
use super::ProtocolError;

/// Bits of a canonical F_q element: `q = 2^23 - 2^13 + 1 < 2^23` (FIPS 204, q = 8380417).
pub const WORD_BITS: usize = 23;
/// Bits of `w1 = HighBits(W)` at `gamma2 = (q - 1) / 32`: `w1` lies in `[0, 15]` (FIPS 204,
/// `(q - 1) / alpha = 16`).
pub const HIGH_BITS: usize = 4;
/// Bits of the low part `W mod alpha < alpha = 523776 < 2^19` at `gamma2 = (q - 1) / 32`.
pub const LOW_BITS: usize = 19;
/// Bits of `w1 = HighBits(W)` at `gamma2 = (q - 1) / 88` (ML-DSA-44): `w1` lies in `[0, 43]`
/// (FIPS 204, `(q - 1) / alpha = 44`), the width of FIPS 204 `w1Encode` at that level.
pub const HIGH_BITS_44: usize = 6;
/// Bits of the low part `W mod alpha < alpha = 190464 < 2^18` at `gamma2 = (q - 1) / 88`.
pub const LOW_BITS_44: usize = 18;

/// `2^23 - q`: added back when the 23-bit subtraction `B' - R` borrows.
const MODULUS_DEFICIT: u64 = (1 << WORD_BITS) - Q;
/// `gamma2 = (q - 1) / 32` (FIPS 204, ML-DSA-65 and ML-DSA-87).
const GAMMA2_32: u64 = (Q - 1) / 32;
/// `gamma2 = (q - 1) / 88` (FIPS 204, ML-DSA-44).
const GAMMA2_88: u64 = (Q - 1) / 88;
/// Width of `s`, the low part of the split `W = s + 2^9 v + 2^19 u`.
const S_BITS: usize = 9;
/// Width of `v`.
const V_BITS: usize = 10;
/// `alpha / 2^9 = 1023` for `alpha = 2 (q - 1) / 32`: the modulus of the middle field.
const ALPHA_OVER_2_POW_9: u64 = 1023;
/// Width of `s` in the split `W = s + 2^11 v + 2^21 u` at `gamma2 = (q - 1) / 88`
/// (`alpha = 93 * 2^11`).
const S_BITS_44: usize = 11;
/// Width of `v` in that split; `u` has the remaining `23 - 21 = 2` bits.
const V_BITS_44: usize = 10;
/// `2^10 - 1 = 1023 = 11 * 93`: `t = 1024 u + v = 1023 u + (u + v)`, so `t mod 1023` needs one
/// conditional subtraction of `1023` from `u + v`.
const FOLD_MODULUS_44: u64 = 1023;
/// `alpha / 2^11 = 93` for `alpha = 2 (q - 1) / 88`.
const ALPHA_OVER_2_POW_11: u64 = 93;
/// `1023 / 93 = 11`: the blocks of `alpha` in `1023 * 2^11`, so `h = floor(rho / 93) <= 10`.
const BLOCKS_PER_FOLD_44: u64 = 11;
/// Bits of `r = rho mod 93 < 2^7`.
const R_BITS_44: usize = 7;
/// Bits of `93 h <= 930 < 2^10` (and of `rho <= 1022`).
const RHO_BITS_44: usize = 10;
/// Bits of `(h + delta) mod 11 <= 10`.
const BLOCK_INDEX_BITS_44: usize = 4;
/// Bits of `(u + e + carry) mod 4`: `w1 = 11 * that + (h + delta) mod 11 <= 43` and
/// `44 = 4 * 11` (the FIPS 204 reduction of `H = 44` to 0).
const QUOTIENT_BITS_44: usize = 2;

/// The bit shares of `w1` and of `W mod alpha`, one lane per coefficient.
#[derive(Clone, Debug)]
pub struct Decomposition {
    /// `w1 = HighBits(W)`, [`high_bits`] wires, least significant first.
    pub high: Word,
    /// `W mod alpha`, [`low_bits`] wires, least significant first.
    pub low: Word,
}

/// The bits of the public values `opened` (one per lane) as a public word of [`WORD_BITS`]
/// wires.
pub fn public_word(opened: &[u64]) -> Word {
    (0..WORD_BITS)
        .map(|i| Wire::Public(opened.iter().map(|&b| (b >> i) & 1).collect()))
        .collect()
}

/// This party's bit shares `bits[lane][i]` (bit `i` of the lane's value) as a shared word of
/// [`WORD_BITS`] wires. Fails with [`ProtocolError::Shape`] if a lane does not have
/// [`WORD_BITS`] bits.
pub fn shared_word(bits: &[Vec<u64>]) -> Result<Word, ProtocolError> {
    if bits.iter().any(|lane| lane.len() != WORD_BITS) {
        return Err(ProtocolError::Shape(format!(
            "mask bits: {WORD_BITS} bits per lane expected"
        )));
    }
    let word = (0..WORD_BITS)
        .map(|i| Wire::Shared(bits.iter().map(|lane| lane[i]).collect()))
        .collect();
    Ok(word)
}

/// Bit shares of `w1` and `W mod alpha` for `W = (opened - mask) mod q`. See the module
/// documentation. Fails with [`ProtocolError::Shape`] unless both words have [`WORD_BITS`]
/// wires, with [`ProtocolError::Unsupported`] for another `gamma2`, and otherwise as the
/// circuit's multiplier.
pub async fn convert<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    opened: &Word,
    mask: &Word,
    gamma2: u64,
) -> Result<Decomposition, ProtocolError> {
    check_gamma2(gamma2)?;
    let w = sub_mod_q(circuit, opened, mask).await?;
    decompose(circuit, &w, gamma2).await
}

/// Bit shares of `(a - r) mod q` for canonical `a`, `r` given as [`WORD_BITS`]-bit words.
pub async fn sub_mod_q<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    a: &Word,
    r: &Word,
) -> Result<Word, ProtocolError> {
    if a.len() != WORD_BITS || r.len() != WORD_BITS {
        return Err(ProtocolError::Shape(format!(
            "sub_mod_q: {WORD_BITS}-bit words expected"
        )));
    }
    let (difference, borrow) = circuit.sub_borrow(a, r).await?;
    let correction = circuit.mul_const(&vec![borrow], MODULUS_DEFICIT).await?;
    let mut w = circuit.sub_bits(&difference, &correction).await?;
    w.truncate(WORD_BITS);
    Ok(w)
}

/// FIPS 204 `Decompose` of the [`WORD_BITS`]-bit word `w` (a canonical F_q element) on
/// shares: the high bits and `w mod alpha`. See the module documentation.
pub async fn decompose<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    w: &Word,
    gamma2: u64,
) -> Result<Decomposition, ProtocolError> {
    check_gamma2(gamma2)?;
    if w.len() != WORD_BITS {
        return Err(ProtocolError::Shape(format!(
            "decompose: {WORD_BITS}-bit word expected"
        )));
    }
    if gamma2 == GAMMA2_88 {
        decompose_alpha_93(circuit, w, gamma2).await
    } else {
        decompose_alpha_1023(circuit, w, gamma2).await
    }
}

/// The width in bits of `w1 = HighBits(W)` for `gamma2`: [`HIGH_BITS`] at
/// `gamma2 = (q - 1) / 32`, [`HIGH_BITS_44`] at `(q - 1) / 88`. Fails with
/// [`ProtocolError::Unsupported`] for another `gamma2`.
pub fn high_bits(gamma2: u64) -> Result<usize, ProtocolError> {
    check_gamma2(gamma2)?;
    if gamma2 == GAMMA2_88 {
        Ok(HIGH_BITS_44)
    } else {
        Ok(HIGH_BITS)
    }
}

/// The bits of the low part `W mod alpha` for `gamma2`: [`LOW_BITS`] at
/// `gamma2 = (q - 1) / 32`, [`LOW_BITS_44`] at `(q - 1) / 88`. Fails with
/// [`ProtocolError::Unsupported`] for another `gamma2`.
pub fn low_bits(gamma2: u64) -> Result<usize, ProtocolError> {
    check_gamma2(gamma2)?;
    if gamma2 == GAMMA2_88 {
        Ok(LOW_BITS_44)
    } else {
        Ok(LOW_BITS)
    }
}

/// [`decompose`] at `gamma2 = (q - 1) / 32`, where `alpha = 1023 * 2^9` (see the module
/// documentation); `w` has [`WORD_BITS`] wires.
async fn decompose_alpha_1023<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    w: &Word,
    gamma2: u64,
) -> Result<Decomposition, ProtocolError> {
    let s = w[..S_BITS].to_vec();
    let v = w[S_BITS..S_BITS + V_BITS].to_vec();
    let u = w[S_BITS + V_BITS..].to_vec();
    let u_plus_v = circuit.add_bits(&u, &v).await?;
    let wraps = circuit.geq_const(&u_plus_v, ALPHA_OVER_2_POW_9).await?;
    let quotient = circuit.add_bits(&u, &vec![wraps.clone()]).await?;
    let wrap_amount = circuit.mul_const(&vec![wraps], ALPHA_OVER_2_POW_9).await?;
    let middle = circuit.sub_bits(&u_plus_v, &wrap_amount).await?;
    let mut low = s;
    low.extend_from_slice(&middle[..V_BITS]);
    let above_half = circuit.bit_gt(&low, gamma2).await?;
    let mut high = circuit.add_bits(&quotient, &vec![above_half]).await?;
    high.truncate(HIGH_BITS);
    Ok(Decomposition { high, low })
}

/// [`decompose`] at `gamma2 = (q - 1) / 88`, where `alpha = 93 * 2^11` (see the module
/// documentation); `w` has [`WORD_BITS`] wires. The gadgets run in a fixed order, which fixes
/// the products and rounds: [`super::clearance::products_per_lane`] counts them.
async fn decompose_alpha_93<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    w: &Word,
    gamma2: u64,
) -> Result<Decomposition, ProtocolError> {
    let s = w[..S_BITS_44].to_vec();
    let v = w[S_BITS_44..S_BITS_44 + V_BITS_44].to_vec();
    let u = w[S_BITS_44 + V_BITS_44..].to_vec();
    let u_plus_v = circuit.add_bits(&u, &v).await?;
    let wraps = circuit.geq_const(&u_plus_v, FOLD_MODULUS_44).await?;
    let wrap_amount = circuit
        .mul_const(&vec![wraps.clone()], FOLD_MODULUS_44)
        .await?;
    let rho_full = circuit.sub_bits(&u_plus_v, &wrap_amount).await?;
    let rho = rho_full[..RHO_BITS_44].to_vec();
    let block = block_indicators(circuit, &rho).await?;
    let block_start = linear_bits(circuit, &block, |j| ALPHA_OVER_2_POW_11 * j, RHO_BITS_44);
    let r_full = circuit.sub_bits(&rho, &block_start).await?;
    let mut low = s;
    low.extend_from_slice(&r_full[..R_BITS_44]);
    let above_half = circuit.bit_gt(&low, gamma2).await?;
    let shifted = shifted_block_indicators(circuit, &block, &above_half).await?;
    let carry = shifted[BLOCKS_PER_FOLD_44 as usize].clone();
    let block_index = linear_bits(
        circuit,
        &shifted[..BLOCKS_PER_FOLD_44 as usize],
        |m| m,
        BLOCK_INDEX_BITS_44,
    );
    let quotient = circuit.add_bits(&u, &vec![wraps]).await?;
    let quotient_with_carry = circuit.add_bits(&quotient, &vec![carry]).await?;
    let quotient_mod_4 = quotient_with_carry[..QUOTIENT_BITS_44].to_vec();
    let quotient_blocks = circuit
        .mul_const(&quotient_mod_4, BLOCKS_PER_FOLD_44)
        .await?;
    let mut high = circuit.add_bits(&quotient_blocks, &block_index).await?;
    high.truncate(HIGH_BITS_44);
    Ok(Decomposition { high, low })
}

/// The one-hot indicators `[h = j]`, `j = 0..=10`, of `h = floor(rho / 93)` for `rho <= 1022`:
/// from the ten comparisons `ge_j = [rho >= 93 j]` (in `j` order), `[h = 0] = 1 - ge_1`,
/// `[h = j] = ge_j - ge_{j+1}` and `[h = 10] = ge_10`.
async fn block_indicators<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    rho: &Word,
) -> Result<Vec<Wire>, ProtocolError> {
    let last = BLOCKS_PER_FOLD_44 - 1;
    let mut at_least = Vec::with_capacity(last as usize);
    for j in 1..=last {
        at_least.push(circuit.geq_const(rho, ALPHA_OVER_2_POW_11 * j).await?);
    }
    let mut block = Vec::with_capacity(BLOCKS_PER_FOLD_44 as usize);
    block.push(circuit.not(&at_least[0]));
    for pair in at_least.windows(2) {
        block.push(circuit.combine(&[(1, &pair[0]), (Q - 1, &pair[1])], 0));
    }
    block.push(at_least[at_least.len() - 1].clone());
    Ok(block)
}

/// The one-hot indicators `[h + delta = m]`, `m = 0..=11`, from the one-hot `block` of `h`
/// (`0..=10`) and the bit `delta`: the ten products `d_j = [h = j] delta`, `j <= 9`, in one
/// batch (one round), `d_10 = delta - sum d_j` (the indicators sum to 1), and
/// `[h + delta = m] = [h = m] - d_m + d_{m-1}`.
async fn shifted_block_indicators<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    block: &[Wire],
    delta: &Wire,
) -> Result<Vec<Wire>, ProtocolError> {
    let last = block.len() - 1;
    let pairs: Vec<(&Wire, &Wire)> = block[..last].iter().map(|b| (b, delta)).collect();
    let mut moved = circuit.mul_many(&pairs).await?;
    let mut rest: Vec<(u64, &Wire)> = vec![(1, delta)];
    rest.extend(moved.iter().map(|d| (Q - 1, d)));
    let moved_last = circuit.combine(&rest, 0);
    moved.push(moved_last);
    let mut shifted = Vec::with_capacity(block.len() + 1);
    for m in 0..=block.len() {
        let mut terms: Vec<(u64, &Wire)> = Vec::new();
        if m < block.len() {
            terms.push((1, &block[m]));
            terms.push((Q - 1, &moved[m]));
        }
        if m >= 1 {
            terms.push((1, &moved[m - 1]));
        }
        shifted.push(circuit.combine(&terms, 0));
    }
    Ok(shifted)
}

/// The `width` bits of `sum_j value(j) one_hot[j]` for one-hot indicators `one_hot`: bit `i` is
/// the sum of the indicators whose `value(j)` has bit `i` set (linear, no product); the public
/// constant 0 where none has.
fn linear_bits<M: Multiplier>(
    circuit: &LaneCircuit<M>,
    one_hot: &[Wire],
    value: impl Fn(u64) -> u64,
    width: usize,
) -> Word {
    (0..width)
        .map(|i| {
            let terms: Vec<(u64, &Wire)> = one_hot
                .iter()
                .enumerate()
                .filter(|(j, _)| (value(*j as u64) >> i) & 1 == 1)
                .map(|(_, wire)| (1, wire))
                .collect();
            if terms.is_empty() {
                circuit.constant(0)
            } else {
                circuit.combine(&terms, 0)
            }
        })
        .collect()
}

fn check_gamma2(gamma2: u64) -> Result<(), ProtocolError> {
    if gamma2 == GAMMA2_32 || gamma2 == GAMMA2_88 {
        Ok(())
    } else {
        Err(ProtocolError::Unsupported(format!(
            "decomposition on shares is written for gamma2 = (q - 1) / 32 and (q - 1) / 88, not {gamma2}"
        )))
    }
}

#[cfg(test)]
mod tests;

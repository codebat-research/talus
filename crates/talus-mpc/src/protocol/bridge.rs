//! The bits of `w1` from F_q shares to GF(2^8) shares, through daBits (paper: preprocessing,
//! the conversion step, before the Round-1 row is committed).
//!
//! **What.** The decomposition ([`super::decompose`]) leaves this party with F_q shares of the
//! bits of `w1`, while the Round-1 row ([`super::entry`]) is built from GF(2^8) shares of the
//! same bits. [`to_binary`] turns the one into the other.
//!
//! **How to use.** Every party of the committee calls [`to_binary`] with the same rounds and its
//! own inputs: the bits as a [`Word`] (one wire per bit position, one lane per coordinate,
//! least significant bit first, as [`super::decompose::Decomposition::high`]), one verified
//! daBit per bit ([`DaBits`]: the same random bit shared in GF(2^8) and in F_q) and one verified
//! F_q Beaver triple per bit. Both are taken in coordinate-major order: the daBit and the triple
//! of bit `i` of lane `j` are number `bits * j + i`. The result holds, per lane, this party's
//! GF(2^8) shares of the bits, in the same order. It fails with [`ProtocolError::Shape`] if the
//! counts do not match, with [`ProtocolError::Unsupported`] for a committee whose checked
//! openings cannot detect a wrong share or whose ids do not fit GF(2^8), with
//! [`ProtocolError::CheckFailed`] when an opening is inconsistent
//! (`stage=qbridge_mul reason=[...]`, `stage=qbridge_delta_open reason=[...]`) or an opened
//! value is not a bit (`stage=qbridge: delta not a bit`), and with
//! [`ProtocolError::Transport`] on a transport failure.
//!
//! **How it works.** For a shared bit `x` and a daBit `r`, `d = x XOR r = x + r - 2 x r` in F_q.
//! One Beaver product gives the shares of `x r`; the shares of `d` are then local, and `d` is
//! opened with a checked opening. Because `r` is a uniform bit independent of `x`, `d` reveals
//! nothing about `x`. Finally `x = r XOR d`, and XOR with the public bit `d` is local on the
//! GF(2^8) shares of `r`. Faults are injected only through the context's `FaultInjector`: the
//! shares of `d` a party is about to send, at `FaultPoint::BitGeneration` (as
//! `FaultTarget::FieldAt` with the round of the opening).

use super::bank::params::MAX_COMMITTEE_SIZE;
use super::checked_open::{beaver_products, open_checked, staged, Triple, Q};
use super::lanes::Word;
use super::{require_checked_openings, tamper, Ctx, ProtocolError};
use crate::boolean::BitShare;
use crate::transport::{Round, Transport};

/// The rounds of the bridge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BridgeRounds {
    /// The Beaver products `x r` (one checked opening of the masked differences).
    pub products: Round,
    /// The checked opening of `d = x XOR r`.
    pub deltas: Round,
}

impl BridgeRounds {
    /// The rounds of the networked signing run (the harness's round numbers).
    pub const NETWORKED_RUN: BridgeRounds = BridgeRounds {
        products: 1_470_000_000,
        deltas: 1_470_000_001,
    };
}

/// This party's shares of a batch of daBits: entry `m` of both slices belongs to daBit `m`.
#[derive(Clone, Copy, Debug)]
pub struct DaBits<'a> {
    /// The GF(2^8) shares of the bits.
    pub binary: &'a [u8],
    /// The F_q shares of the same bits.
    pub field: &'a [u32],
}

/// This party's GF(2^8) shares of the bits of `bits` (see the module documentation).
pub async fn to_binary<T: Transport>(
    ctx: Ctx<'_, T>,
    bits: &Word,
    dabits: DaBits<'_>,
    triples: &[Triple],
    rounds: BridgeRounds,
) -> Result<Vec<Vec<BitShare>>, ProtocolError> {
    require_checked_openings(ctx)?;
    let point = evaluation_point(ctx)?;
    let field_bits = coordinate_major(bits)?;
    check_counts(field_bits.len(), dabits, triples)?;
    let masks: Vec<u64> = dabits.field.iter().map(|&r| u64::from(r) % Q).collect();
    let products = beaver_products(ctx, rounds.products, &field_bits, &masks, triples)
        .await
        .map_err(|e| staged("qbridge_mul", e))?;
    let mut deltas = xor_shares(&field_bits, &masks, &products);
    tamper!(
        ctx,
        BitGeneration,
        FieldAt {
            round: rounds.deltas,
            values: &mut deltas
        }
    );
    let sent: Vec<u32> = deltas.iter().map(|&d| d as u32).collect();
    let opened = open_checked(ctx, rounds.deltas, &sent)
        .await
        .map_err(|e| staged("qbridge_delta_open", e))?;
    if opened.iter().any(|&d| d > 1) {
        return Err(ProtocolError::CheckFailed(
            "stage=qbridge: delta not a bit".into(),
        ));
    }
    let width = bits.len();
    Ok(binary_shares(point, dabits.binary, &opened, width))
}

/// This party's GF(2^8) evaluation point: its id as one byte.
fn evaluation_point<T: Transport>(ctx: Ctx<'_, T>) -> Result<u8, ProtocolError> {
    let n = ctx.committee_size();
    if n > MAX_COMMITTEE_SIZE {
        return Err(ProtocolError::Unsupported(format!(
            "committee of {n} parties: the GF(2^8) evaluation points allow at most {MAX_COMMITTEE_SIZE}"
        )));
    }
    u8::try_from(ctx.my_id())
        .map_err(|_| ProtocolError::Unsupported(format!("party id {}", ctx.my_id())))
}

/// The values of `bits`, lane by lane: bit `i` of lane `j` at index `bits.len() * j + i`.
fn coordinate_major(bits: &Word) -> Result<Vec<u64>, ProtocolError> {
    let lanes = bits.first().map(|w| w.values().len()).unwrap_or(0);
    if lanes == 0 || bits.iter().any(|w| w.values().len() != lanes) {
        return Err(ProtocolError::Shape(
            "bridge: a non-empty word of equal lanes expected".into(),
        ));
    }
    let values = (0..lanes)
        .flat_map(|j| bits.iter().map(move |wire| wire.lane(j)))
        .collect();
    Ok(values)
}

/// Refuses inputs whose daBit or triple count differs from the number of bits.
fn check_counts(count: usize, dabits: DaBits<'_>, triples: &[Triple]) -> Result<(), ProtocolError> {
    let matches =
        dabits.binary.len() == count && dabits.field.len() == count && triples.len() == count;
    if !matches {
        return Err(ProtocolError::Shape(format!(
            "bridge: {count} bits need {count} daBits and {count} triples ({} + {} daBit shares, {} triples given)",
            dabits.binary.len(),
            dabits.field.len(),
            triples.len()
        )));
    }
    Ok(())
}

/// Shares of `x XOR r = x + r - 2 x r` from shares of `x`, `r` and `x r`.
fn xor_shares(x: &[u64], r: &[u64], products: &[u64]) -> Vec<u64> {
    x.iter()
        .zip(r)
        .zip(products)
        .map(|((&xi, &ri), &pi)| (xi + ri + 2 * (Q - pi)) % Q)
        .collect()
}

/// This party's GF(2^8) shares `r XOR d`, regrouped `width` bits per lane.
fn binary_shares(point: u8, binary: &[u8], opened: &[u64], width: usize) -> Vec<Vec<BitShare>> {
    let shares: Vec<BitShare> = binary
        .iter()
        .zip(opened)
        .map(|(&r, &d)| BitShare {
            x: point,
            value: r ^ d as u8,
        })
        .collect();
    shares.chunks(width).map(<[BitShare]>::to_vec).collect()
}

#[cfg(test)]
mod tests;

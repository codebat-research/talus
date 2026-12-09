//! Checked opening of F_q shares, and Beaver products built on it.
//!
//! **What.** [`open_checked`] reconstructs a vector of F_q values from every party's shares and
//! aborts if the shares do not lie on one polynomial of degree `threshold - 1`.
//! [`beaver_products`] multiplies two shared vectors lane by lane with one Beaver triple per
//! lane and one checked opening.
//!
//! **How to use.** Every party calls the function with the same `round` and its own shares, in
//! the same order. The output is public (the opened values) or this party's share of the
//! products.
//!
//! **How it works.** A party broadcasts its share vector and collects one from every peer. The
//! vectors are packed into polynomials of `N` coefficients (zero padding is the same at every
//! party) and opened with [`open_coeffs_checked`], which
//! interpolates from the first `threshold` shares (ordered by party id) and checks every
//! further share against the result. A Beaver product opens `d = x - a` and `e = y - b` and
//! computes `c + e a + d b + d e`; the public term `d e` is added by every party, which is a
//! sharing of `d e` by the constant polynomial.
//!
//! The message of a round is a `Vec<u32>` encoded as bincode 1 does it with default options
//! (a little-endian `u64` length, then each value as a little-endian `u32`).
//!
//! Every checked opening offers the shares it is about to send to the fault injector at
//! `FaultPoint::ConversionOpening`. The point belongs to this function, not to one protocol
//! step: it fires at every opening made here, whichever circuit calls it (decomposition,
//! clearance, the accept bit, and any other circuit on [`super::lanes::LaneCircuit`], such as
//! a range check of mask words). A test that targets one step installs its injector only in
//! that step's context.

use talus_core::params::N;

use super::{tamper, Ctx, ProtocolError};
use crate::dkg::{open_coeffs_checked, PartyShare};
use crate::transport::{Round, Transport};
use talus_core::sharing::PartyId;

/// The FIPS 204 modulus q, as `u64` for lane arithmetic.
pub const Q: u64 = talus_core::params::Q as u64;

/// One party's shares `(a, b, c)` of a Beaver triple with `c = a b` in F_q.
pub type Triple = (u32, u32, u32);

/// Bytes of the length prefix of an encoded vector (bincode 1: `u64`).
const LENGTH_PREFIX_BYTES: usize = 8;
/// Bytes of one encoded value (`u32`).
const VALUE_BYTES: usize = 4;

/// Encode `values` as bincode 1 encodes a `Vec<u32>`.
pub fn encode_values(values: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(LENGTH_PREFIX_BYTES + VALUE_BYTES * values.len());
    out.extend_from_slice(&(values.len() as u64).to_le_bytes());
    for v in values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Decode a payload written by [`encode_values`]; `None` if the layout does not match.
pub fn decode_values(bytes: &[u8]) -> Option<Vec<u32>> {
    let prefix: [u8; LENGTH_PREFIX_BYTES] = bytes.get(..LENGTH_PREFIX_BYTES)?.try_into().ok()?;
    let count = usize::try_from(u64::from_le_bytes(prefix)).ok()?;
    let body = &bytes[LENGTH_PREFIX_BYTES..];
    if body.len() != count.checked_mul(VALUE_BYTES)? {
        return None;
    }
    let (chunks, _) = body.as_chunks::<VALUE_BYTES>();
    let values = chunks.iter().map(|&c| u32::from_le_bytes(c)).collect();
    Some(values)
}

/// Open the shared vector whose share at this party is `mine`, in `round`.
///
/// Returns the opened values (each below q for honest shares). Fails with
/// [`ProtocolError::Malformed`] if a peer's payload has the wrong layout or length, with
/// [`ProtocolError::InconsistentOpening`] if the shares are inconsistent, and with
/// [`ProtocolError::Transport`] on a transport failure.
pub async fn open_checked<T: Transport>(
    ctx: Ctx<'_, T>,
    round: Round,
    mine: &[u32],
) -> Result<Vec<u64>, ProtocolError> {
    let sent = offered_shares(ctx, mine);
    ctx.net().broadcast(round, encode_values(&sent)).await?;
    let received = ctx.net().recv_round(round, ctx.net().peers()).await?;
    let mut shares = vec![packed_share(ctx.my_id(), &sent)];
    for (from, payload) in received {
        let values = decode_values(&payload).ok_or(ProtocolError::Malformed { round, from })?;
        if values.len() != mine.len() {
            return Err(ProtocolError::Malformed { round, from });
        }
        shares.push(packed_share(from, &values));
    }
    shares.sort_by_key(|s| s.party_id);
    let opened = open_coeffs_checked(&shares, ctx.threshold()).map_err(|e| {
        ProtocolError::InconsistentOpening {
            round,
            reason: format!("{e:?}"),
        }
    })?;
    let values = (0..mine.len())
        .map(|w| opened[w / N][w % N] as u64)
        .collect();
    Ok(values)
}

/// An opening error as the networked run reports it: `stage={stage} reason=[{reason}]` for an
/// inconsistent opening; any other error unchanged.
pub(crate) fn staged(stage: &str, e: ProtocolError) -> ProtocolError {
    match e {
        ProtocolError::InconsistentOpening { reason, .. } => {
            ProtocolError::CheckFailed(format!("stage={stage} reason=[{reason}]"))
        }
        other => other,
    }
}

/// The shares this party sends: `mine`, after the fault injector has seen them.
fn offered_shares<T: Transport>(ctx: Ctx<'_, T>, mine: &[u32]) -> Vec<u32> {
    let mut values: Vec<u64> = mine.iter().map(|&v| u64::from(v)).collect();
    tamper!(ctx, ConversionOpening, Field, values);
    values.iter().map(|&v| v as u32).collect()
}

/// `values` as party `party`'s share of polynomials of `N` coefficients, zero-padded.
fn packed_share(party: PartyId, values: &[u32]) -> PartyShare {
    let poly_count = values.len().div_ceil(N).max(1);
    let mut polys = vec![[0u32; N]; poly_count];
    for (w, &x) in values.iter().enumerate() {
        polys[w / N][w % N] = x;
    }
    PartyShare {
        party_id: party,
        polys,
    }
}

/// This party's shares of the lane-wise products `x_j y_j`, from its shares `xs`, `ys` and one
/// triple per lane, with one checked opening in `round`.
///
/// Fails with [`ProtocolError::Shape`] unless the three inputs have the same length, and
/// otherwise as [`open_checked`].
pub async fn beaver_products<T: Transport>(
    ctx: Ctx<'_, T>,
    round: Round,
    xs: &[u64],
    ys: &[u64],
    triples: &[Triple],
) -> Result<Vec<u64>, ProtocolError> {
    let m = xs.len();
    if ys.len() != m || triples.len() != m {
        return Err(ProtocolError::Shape(
            "Beaver products: inputs and triples differ in length".into(),
        ));
    }
    let masked = masked_differences(xs, ys, triples);
    let opened = open_checked(ctx, round, &masked).await?;
    let products = (0..m)
        .map(|j| {
            let d = opened[j] % Q;
            let e = opened[m + j] % Q;
            product_share(triples[j], d, e)
        })
        .collect();
    Ok(products)
}

/// The vector `[x_0 - a_0, ..., x_{m-1} - a_{m-1}, y_0 - b_0, ..., y_{m-1} - b_{m-1}]` (mod q)
/// that a Beaver product opens.
fn masked_differences(xs: &[u64], ys: &[u64], triples: &[Triple]) -> Vec<u32> {
    let d = xs
        .iter()
        .zip(triples)
        .map(|(&x, t)| ((x + Q - t.0 as u64) % Q) as u32);
    let e = ys
        .iter()
        .zip(triples)
        .map(|(&y, t)| ((y + Q - t.1 as u64) % Q) as u32);
    d.chain(e).collect()
}

/// This party's share of `x y` from its triple shares and the opened `d = x - a`, `e = y - b`.
fn product_share(triple: Triple, d: u64, e: u64) -> u64 {
    let (a, b, c) = (triple.0 as u64, triple.1 as u64, triple.2 as u64);
    (c + e * a % Q + d * b % Q + d * e % Q) % Q
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoding_has_the_bincode_layout() {
        let bytes = encode_values(&[1, 0x0102_0304]);
        assert_eq!(bytes, [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 3, 2, 1]);
        assert_eq!(decode_values(&bytes), Some(vec![1, 0x0102_0304]));
        assert_eq!(decode_values(&encode_values(&[])), Some(vec![]));
    }

    #[test]
    fn malformed_payloads_do_not_decode() {
        let bytes = encode_values(&[7, 8]);
        assert_eq!(decode_values(&bytes[..bytes.len() - 1]), None);
        assert_eq!(decode_values(&bytes[..3]), None);
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(decode_values(&long), None);
    }
}

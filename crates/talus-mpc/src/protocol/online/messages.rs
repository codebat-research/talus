//! The messages of the online rounds and their encoding.
//!
//! **What.** [`SigningRequest`] (coordinator to the signing set; round 1 and the repeat
//! request), [`RowReveal`] (member to member, round 1) and [`PartialResponse`] (member to the
//! coordinator, round 2), with `encode` and `decode`.
//!
//! **How to use.** A round encodes before it sends and decodes what it receives; a payload
//! that does not decode is a malformed message.
//!
//! **How it works.** The layout is the one bincode 1 writes with default options, so the
//! networked run's payloads stay the same: a fixed-size byte array as its bytes, a vector as a
//! little-endian `u64` length followed by its elements, a `u32` as four little-endian bytes.
//! `mu` (64 bytes) is carried as two 32-byte halves, as the networked run does.

use super::super::checked_open::{decode_values, encode_values};
use crate::nonce_ledger::Sid;
use talus_core::sharing::PartyId;

/// Bytes of `mu`, the FIPS 204 message representative.
pub const MU_BYTES: usize = 64;
/// Bytes of a session id, a salt or a half of `mu`.
const ARRAY_BYTES: usize = 32;
/// Bytes of a length prefix (bincode 1: `u64`).
const LENGTH_BYTES: usize = 8;
/// Bytes of an encoded party id (`u32`).
const ID_BYTES: usize = 4;

/// The coordinator's signing request for one entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigningRequest {
    /// The session id of the entry.
    pub sid: Sid,
    /// The signing set the request names.
    pub quorum: Vec<PartyId>,
    /// The message to sign.
    pub message: Vec<u8>,
}

/// A member's Round-1 reveal: its committed row and the salt of its leaf, tagged with the
/// session id and the member's own `mu`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowReveal {
    /// The session id of the entry.
    pub sid: Sid,
    /// The sender's `mu`.
    pub mu: [u8; MU_BYTES],
    /// The committed row, with its context prefix.
    pub row: Vec<u8>,
    /// The salt of the sender's leaf.
    pub salt: [u8; ARRAY_BYTES],
}

impl SigningRequest {
    /// The payload.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.sid);
        put_length(&mut out, self.quorum.len());
        for id in &self.quorum {
            out.extend_from_slice(&id.to_le_bytes());
        }
        put_length(&mut out, self.message.len());
        out.extend_from_slice(&self.message);
        out
    }

    /// The request in `payload`, or `None` if the layout does not match.
    pub fn decode(payload: &[u8]) -> Option<Self> {
        let mut reader = Reader(payload);
        let sid = reader.array()?;
        let count = reader.length()?;
        let ids = reader.take(count.checked_mul(ID_BYTES)?)?;
        let (chunks, _) = ids.as_chunks::<ID_BYTES>();
        let quorum = chunks.iter().map(|&c| PartyId::from_le_bytes(c)).collect();
        let length = reader.length()?;
        let message = reader.take(length)?.to_vec();
        reader.finish(Self {
            sid,
            quorum,
            message,
        })
    }
}

impl RowReveal {
    /// The payload.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.sid);
        out.extend_from_slice(&self.mu);
        put_length(&mut out, self.row.len());
        out.extend_from_slice(&self.row);
        out.extend_from_slice(&self.salt);
        out
    }

    /// The reveal in `payload`, or `None` if the layout does not match.
    pub fn decode(payload: &[u8]) -> Option<Self> {
        let mut reader = Reader(payload);
        let sid = reader.array()?;
        let low: [u8; ARRAY_BYTES] = reader.array()?;
        let high: [u8; ARRAY_BYTES] = reader.array()?;
        let length = reader.length()?;
        let row = reader.take(length)?.to_vec();
        let salt = reader.array()?;
        let mut mu = [0u8; MU_BYTES];
        mu[..ARRAY_BYTES].copy_from_slice(&low);
        mu[ARRAY_BYTES..].copy_from_slice(&high);
        reader.finish(Self { sid, mu, row, salt })
    }
}

/// The bincode 1 tag of an absent optional value.
const OPTION_NONE: u8 = 0;
/// The bincode 1 tag of a present optional value.
const OPTION_SOME: u8 = 1;

/// A member's round-2 message to the coordinator: its partial response `z_i` (the coefficients
/// of the `L` polynomials, in order), or `None` when its round 1 did not accept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialResponse(pub Option<Vec<u32>>);

impl PartialResponse {
    /// The payload: bincode 1's `Option<Vec<u32>>` (a tag byte, then the vector if present).
    pub fn encode(&self) -> Vec<u8> {
        match &self.0 {
            None => vec![OPTION_NONE],
            Some(values) => {
                let mut out = vec![OPTION_SOME];
                out.extend_from_slice(&encode_values(values));
                out
            }
        }
    }

    /// The message in `payload`, or `None` if the layout does not match.
    pub fn decode(payload: &[u8]) -> Option<Self> {
        let (&tag, rest) = payload.split_first()?;
        match tag {
            OPTION_NONE if rest.is_empty() => Some(Self(None)),
            OPTION_SOME => Some(Self(Some(decode_values(rest)?))),
            _ => None,
        }
    }
}

/// Appends a bincode 1 length prefix.
fn put_length(out: &mut Vec<u8>, length: usize) {
    out.extend_from_slice(&(length as u64).to_le_bytes());
}

/// Reads a payload front to back.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        if count > self.0.len() {
            return None;
        }
        let (head, rest) = self.0.split_at(count);
        self.0 = rest;
        Some(head)
    }

    fn array(&mut self) -> Option<[u8; ARRAY_BYTES]> {
        self.take(ARRAY_BYTES)?.try_into().ok()
    }

    fn length(&mut self) -> Option<usize> {
        let bytes: [u8; LENGTH_BYTES] = self.take(LENGTH_BYTES)?.try_into().ok()?;
        usize::try_from(u64::from_le_bytes(bytes)).ok()
    }

    /// `value` if the whole payload was read.
    fn finish<V>(self, value: V) -> Option<V> {
        self.0.is_empty().then_some(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_round_trip_and_reject_trailing_bytes() {
        let request = SigningRequest {
            sid: [7; 32],
            quorum: vec![1, 2, 3],
            message: b"hi".to_vec(),
        };
        let bytes = request.encode();
        assert_eq!(bytes.len(), 32 + 8 + 12 + 8 + 2);
        assert_eq!(SigningRequest::decode(&bytes), Some(request));
        let mut mu = [0u8; MU_BYTES];
        mu[40] = 9;
        let reveal = RowReveal {
            sid: [1; 32],
            mu,
            row: vec![5; 40],
            salt: [2; 32],
        };
        let mut bytes = reveal.encode();
        assert_eq!(bytes.len(), 32 + 64 + 8 + 40 + 32);
        assert_eq!(RowReveal::decode(&bytes), Some(reveal));
        bytes.push(0);
        assert_eq!(RowReveal::decode(&bytes), None);
    }

    #[test]
    fn partial_responses_have_the_bincode_option_layout() {
        assert_eq!(PartialResponse(None).encode(), [0]);
        let some = PartialResponse(Some(vec![1, 2]));
        let bytes = some.encode();
        assert_eq!(bytes, [1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]);
        assert_eq!(PartialResponse::decode(&bytes), Some(some));
        assert_eq!(PartialResponse::decode(&[0]), Some(PartialResponse(None)));
        assert_eq!(PartialResponse::decode(&[0, 0]), None);
        assert_eq!(PartialResponse::decode(&[2]), None);
        assert_eq!(PartialResponse::decode(&[]), None);
    }
}

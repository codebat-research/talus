//! The VALID vote that ends every verified batch of material.
//!
//! **What.** After a batch's checks, each party sends every peer a digest of everything the
//! checks depended on (coins, claims, opened check values), or an empty message if one of its
//! own checks failed. The batch is usable only if every member's message equals the party's
//! own digest: one failed check anywhere, or two parties that saw different messages, makes
//! every party discard the batch.
//!
//! **How to use.** Feed the components with [`Manifest::update`] in the protocol's fixed order,
//! then [`Manifest::digest`] with the batch context, and exchange it with
//! [`super::flights::Flights::exchange_same`]; [`all_agree`] decides.
//!
//! **How it works.** `Test` encoding: SHA3-256 of the concatenated components. `Paper`
//! encoding: each component is framed with its length, and the digest is
//! `SHAKE256("TALUS-bank-valid-digest\0" || ctx_B || len(M) || M)` with a 32-byte context
//! derived from the batch context.

use sha3::{Digest, Sha3_256};

use super::encoding::{derive_context, shake, DIGEST_BYTES};
use super::{Encoding, HashCounts};

/// Domain tag of the batch-context derivation (paper encoding).
const PAPER_CONTEXT_TAG: &[u8] = b"TALUS-v1-bank-context-derivation\x00";
/// Domain tag of the digest (paper encoding).
const PAPER_DIGEST_TAG: &[u8] = b"TALUS-bank-valid-digest\x00";

/// The components of one VALID digest.
pub(super) struct Manifest {
    encoding: Encoding,
    buf: Vec<u8>,
}

impl Manifest {
    pub(super) fn new(encoding: Encoding) -> Self {
        Self {
            encoding,
            buf: Vec::new(),
        }
    }

    /// Append one component.
    pub(super) fn update(&mut self, component: &[u8]) {
        if self.encoding == Encoding::Paper {
            self.buf
                .extend_from_slice(&(component.len() as u64).to_le_bytes());
        }
        self.buf.extend_from_slice(component);
    }

    /// The digest of the components for the batch `batch_context`.
    pub(super) fn digest(&self, batch_context: &str, counts: &mut HashCounts) -> Vec<u8> {
        match self.encoding {
            Encoding::Test => Sha3_256::digest(&self.buf).to_vec(),
            Encoding::Paper => {
                let ctx_b = derive_context(PAPER_CONTEXT_TAG, &[batch_context], counts);
                let mut input = PAPER_DIGEST_TAG.to_vec();
                input.extend_from_slice(&ctx_b);
                input.extend_from_slice(&(self.buf.len() as u64).to_le_bytes());
                input.extend_from_slice(&self.buf);
                counts.valid_digests += 1;
                shake(&input, DIGEST_BYTES)
            }
        }
    }
}

/// The VALID message of a party whose own checks `passed`.
pub(super) fn vote(digest: &[u8], passed: bool) -> Vec<u8> {
    if passed {
        digest.to_vec()
    } else {
        Vec::new()
    }
}

/// Whether every member's VALID message equals `digest`.
pub(super) fn all_agree(votes: &[Vec<u8>], digest: &[u8]) -> bool {
    votes.iter().all(|v| v == digest)
}

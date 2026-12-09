//! Hash helpers of the paper encoding (SHAKE256) and the hash-evaluation counters.
//!
//! **What.** Under [`Encoding::Paper`](super::Encoding::Paper) the coins, the supplier
//! permutations and the VALID digest use SHAKE256 with the paper's context encodings. This
//! module holds the shared pieces: a fixed-length SHAKE256 output, an output stream, and the
//! derivation of a 32-byte context from context strings. Every evaluation is counted in
//! [`HashCounts`] so that a run can report its hash queries.
//!
//! **How to use.** Call the helpers with the run's counters.
//!
//! **How it works.** A context string is bound as its little-endian `u64` length followed by
//! its bytes, which makes the concatenation of several strings injective.

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

use super::extension::CoinStream;
use super::HashCounts;

/// Bytes of a derived context and of a commitment.
pub(super) const DIGEST_BYTES: usize = 32;

/// The first `n` bytes of SHAKE256(`input`).
pub(super) fn shake(input: &[u8], n: usize) -> Vec<u8> {
    let mut h = Shake256::default();
    h.update(input);
    let mut out = vec![0u8; n];
    h.finalize_xof().read(&mut out);
    out
}

/// The SHAKE256 output stream of `input`, read sequentially.
pub(super) struct ShakeStream(<Shake256 as ExtendableOutput>::Reader);

impl ShakeStream {
    pub(super) fn new(input: &[u8]) -> Self {
        let mut h = Shake256::default();
        h.update(input);
        Self(h.finalize_xof())
    }
}

impl CoinStream for ShakeStream {
    fn read(&mut self, out: &mut [u8]) {
        self.0.read(out);
    }
}

/// `tag`, then each of `parts` as its length (little-endian `u64`) and bytes.
fn framed(tag: &[u8], parts: &[&str]) -> Vec<u8> {
    let mut input = tag.to_vec();
    for part in parts {
        input.extend_from_slice(&(part.len() as u64).to_le_bytes());
        input.extend_from_slice(part.as_bytes());
    }
    input
}

/// A 32-byte context from the strings `parts` under `tag` (one counted SHAKE256 evaluation).
pub(super) fn derive_context(
    tag: &[u8],
    parts: &[&str],
    counts: &mut HashCounts,
) -> [u8; DIGEST_BYTES] {
    counts.context += 1;
    let digest = shake(&framed(tag, parts), DIGEST_BYTES);
    let mut out = [0u8; DIGEST_BYTES];
    out.copy_from_slice(&digest);
    out
}

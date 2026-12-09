//! Public permutations of each daBit supplier's raw bits, derived from the shuffle coin.
//!
//! **What.** After the suppliers have dealt their raw bits and the shares are stored, a public
//! coin fixes one permutation per supplier. The permutation decides which raw bits are
//! audited (opened), which are bucket representatives and which are witnesses; since it is
//! fixed after the dealing, a supplier cannot place bad bits where they escape the checks.
//!
//! **How to use.** [`permutations`] with the coin of label `dabit|shuffle`, the number of
//! suppliers and the number of raw bits per supplier.
//!
//! **How it works.** `Test` encoding: for supplier `s`, ChaCha20 keyed with
//! `SHA3-256("perm|" || coin || s)` drives a Fisher-Yates shuffle (`gen_range(0..=i)`).
//! `Paper` encoding: the SHAKE256 stream of the shuffle coin's expansion input, after its
//! first 30 bytes (which gave the coin itself), drives one Fisher-Yates shuffle per supplier
//! in turn; each index is drawn by rejection from the fewest bytes that cover it.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha3::{Digest, Sha3_256};

use super::super::ProtocolError;
use super::encoding::ShakeStream;
use super::extension::CoinStream;
use super::{Encoding, HashCounts};

/// Domain tag of the per-supplier key (test encoding).
const TEST_PERMUTATION_TAG: &[u8] = b"perm|";
/// Bytes of the expansion stream used by the shuffle coin itself (one GF(2^240) element).
const COIN_PREFIX_BYTES: usize = 30;

/// One permutation of `0..size` per supplier `0..suppliers`. `coin` is the encoded shuffle
/// coin; `expansion_input` its SHAKE256 input (paper encoding only). Fails with
/// [`ProtocolError::Shape`] if the paper encoding has no expansion input.
pub(super) fn permutations(
    encoding: Encoding,
    coin: &[u8],
    expansion_input: Option<&[u8]>,
    suppliers: usize,
    size: usize,
    counts: &mut HashCounts,
) -> Result<Vec<Vec<usize>>, ProtocolError> {
    match encoding {
        Encoding::Test => Ok((0..suppliers)
            .map(|s| keyed_shuffle(coin, s, size))
            .collect()),
        Encoding::Paper => {
            let input = expansion_input
                .ok_or_else(|| ProtocolError::Shape("missing shuffle expansion stream".into()))?;
            counts.permutation_reevaluations += 1;
            let mut stream = ShakeStream::new(input);
            let mut prefix = [0u8; COIN_PREFIX_BYTES];
            stream.read(&mut prefix);
            Ok((0..suppliers)
                .map(|_| stream_shuffle(&mut stream, size))
                .collect())
        }
    }
}

/// Fisher-Yates driven by ChaCha20 keyed from the coin and the supplier index.
fn keyed_shuffle(coin: &[u8], supplier: usize, size: usize) -> Vec<usize> {
    let mut h = Sha3_256::new();
    h.update(TEST_PERMUTATION_TAG);
    h.update(coin);
    h.update((supplier as u64).to_le_bytes());
    let key: [u8; 32] = h.finalize().into();
    let mut rng = ChaCha20Rng::from_seed(key);
    let mut p: Vec<usize> = (0..size).collect();
    for i in (1..size).rev() {
        let j = rng.gen_range(0..=i);
        p.swap(i, j);
    }
    p
}

/// Fisher-Yates driven directly by a byte stream: index `j <= i` is the first candidate, read
/// little-endian from `ceil(bits(i) / 8)` bytes and masked to `bits(i)` bits, that is `<= i`.
fn stream_shuffle(stream: &mut dyn CoinStream, size: usize) -> Vec<usize> {
    let mut p: Vec<usize> = (0..size).collect();
    for i in (1..size).rev() {
        let top = i as u64;
        let bits = 64 - top.leading_zeros();
        let byte_count = bits.div_ceil(8) as usize;
        let mask = u64::MAX >> (64 - bits);
        let j = loop {
            let mut b = [0u8; 8];
            stream.read(&mut b[..byte_count]);
            let candidate = u64::from_le_bytes(b) & mask;
            if candidate <= top {
                break candidate as usize;
            }
        };
        p.swap(i, j);
    }
    p
}

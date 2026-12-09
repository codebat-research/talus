//! Public coins: commit-then-open randomness that no party can bias alone.
//!
//! **What.** [`Flights::coin`] produces one uniform element of a check field that every party
//! learns. Each party commits to a fresh 32-byte seed, all commitments are exchanged, then all
//! seeds; every opening is checked against its commitment, and the coin is expanded from all
//! seeds together. The commitments and seeds are appended to a log that enters the run's VALID
//! digest.
//!
//! **How to use.** Call it only after every value the coin is meant to challenge is fixed
//! (stored or sent): the coin is unpredictable before the openings and public after them.
//! `label` separates the coins of one run.
//!
//! **How it works.** Two encodings ([`Encoding`]):
//! * `Test`: commitment `SHA3-256("v593|coin-com|" || ctx || label || sender || seed)` with
//!   length-prefixed strings, expansion `SHA3-256("v593|coin-expand|" || ctx || label ||
//!   seed_1 || ... || seed_n)`, then the stream of `SHA3-256(base || counter)` blocks.
//! * `Paper`: a 32-byte context from (run context, label); commitment
//!   `SHAKE256("TALUS-coin-commitment\0" || ctx_B || sender || seed)`, expansion input
//!   `"TALUS-coin-expansion\0" || ctx_B || seed_1 || ... || seed_n`, read as a SHAKE256 stream.
//!
//! The element is read from the stream by [`CheckField::from_coin`].

use rand::{CryptoRng, Rng, RngCore};
use sha3::{Digest, Sha3_256};

use super::super::ProtocolError;
use super::encoding::{derive_context, shake, ShakeStream, DIGEST_BYTES};
use super::extension::{CheckField, CoinStream};
use super::flights::Flights;
use super::Encoding;
use crate::transport::Transport;

/// Bytes of a coin seed.
const SEED_BYTES: usize = 32;
/// Domain tag of a commitment (test encoding).
const TEST_COMMIT_TAG: &[u8] = b"v593|coin-com|";
/// Domain tag of the expansion (test encoding).
const TEST_EXPAND_TAG: &[u8] = b"v593|coin-expand|";
/// Domain tag of the context derivation (paper encoding).
const PAPER_CONTEXT_TAG: &[u8] = b"TALUS-v1-coin-context-derivation\x00";
/// Domain tag of a commitment (paper encoding).
const PAPER_COMMIT_TAG: &[u8] = b"TALUS-coin-commitment\x00";
/// Domain tag of the expansion (paper encoding).
const PAPER_EXPAND_TAG: &[u8] = b"TALUS-coin-expansion\x00";
/// The label of the coin from which the daBit supplier permutations are derived.
pub(super) const SHUFFLE_LABEL: &str = "dabit|shuffle";

/// The stream of `SHA3-256(base || counter)` blocks, counter big-endian from 0 (test encoding).
struct CounterStream {
    base: [u8; 32],
    counter: u32,
    buffer: Vec<u8>,
    offset: usize,
}

impl CoinStream for CounterStream {
    fn read(&mut self, out: &mut [u8]) {
        while self.buffer.len() - self.offset < out.len() {
            let mut h = Sha3_256::new();
            h.update(self.base);
            h.update(self.counter.to_be_bytes());
            self.counter += 1;
            self.buffer.extend_from_slice(&h.finalize());
        }
        out.copy_from_slice(&self.buffer[self.offset..self.offset + out.len()]);
        self.offset += out.len();
    }
}

/// `bytes` with its length as a little-endian `u64` in front.
fn length_framed(h: &mut Sha3_256, bytes: &[u8]) {
    h.update((bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

impl<T: Transport> Flights<'_, T> {
    /// A public coin in `K`, labelled `label`; commitments and seeds are appended to `log`.
    /// Fails with [`ProtocolError::CheckFailed`] if an opening does not match its commitment
    /// or a commitment is missing, and on transport failures.
    pub(super) async fn coin<K: CheckField, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        label: &str,
        log: &mut Vec<u8>,
    ) -> Result<K, ProtocolError> {
        let seed: [u8; SEED_BYTES] = rng.gen();
        match self.encoding {
            Encoding::Test => self.test_coin(&seed, label, log).await,
            Encoding::Paper => self.paper_coin(&seed, label, log).await,
        }
    }

    async fn test_coin<K: CheckField>(
        &mut self,
        seed: &[u8],
        label: &str,
        log: &mut Vec<u8>,
    ) -> Result<K, ProtocolError> {
        let context = self.context.clone();
        let commit = |sender: u32, s: &[u8]| -> Vec<u8> {
            let mut h = Sha3_256::new();
            h.update(TEST_COMMIT_TAG);
            length_framed(&mut h, context.as_bytes());
            length_framed(&mut h, label.as_bytes());
            h.update(sender.to_le_bytes());
            h.update(s);
            h.finalize().to_vec()
        };
        let commitments = self.exchange_same(commit(self.ctx.my_id(), seed)).await?;
        let seeds = self.exchange_same(seed.to_vec()).await?;
        let mut h = Sha3_256::new();
        h.update(TEST_EXPAND_TAG);
        length_framed(&mut h, context.as_bytes());
        length_framed(&mut h, label.as_bytes());
        for (i, (com, s)) in commitments.iter().zip(&seeds).enumerate() {
            if commit(i as u32 + 1, s) != *com {
                return Err(ProtocolError::CheckFailed(
                    "opening does not match commitment".into(),
                ));
            }
            log.extend_from_slice(com);
            log.extend_from_slice(s);
            h.update(s);
        }
        let mut stream = CounterStream {
            base: h.finalize().into(),
            counter: 0,
            buffer: Vec::new(),
            offset: 0,
        };
        Ok(K::from_coin(&mut stream))
    }

    async fn paper_coin<K: CheckField>(
        &mut self,
        seed: &[u8],
        label: &str,
        log: &mut Vec<u8>,
    ) -> Result<K, ProtocolError> {
        let ctx_b = derive_context(
            PAPER_CONTEXT_TAG,
            &[&self.context, label],
            &mut self.hash_counts,
        );
        let commit_input = |sender: u32, s: &[u8]| -> Result<Vec<u8>, ProtocolError> {
            if s.len() != SEED_BYTES {
                return Err(ProtocolError::CheckFailed("coin opening length".into()));
            }
            let mut input = PAPER_COMMIT_TAG.to_vec();
            input.extend_from_slice(&ctx_b);
            input.extend_from_slice(&sender.to_le_bytes());
            input.extend_from_slice(s);
            Ok(input)
        };
        let own = shake(&commit_input(self.ctx.my_id(), seed)?, DIGEST_BYTES);
        self.hash_counts.commitments += 1;
        let commitments = self.exchange_same(own).await?;
        if commitments.iter().any(|c| c.len() != DIGEST_BYTES) {
            return Err(ProtocolError::CheckFailed(
                "all 32-byte commitments required before reveal".into(),
            ));
        }
        let seeds = self.exchange_same(seed.to_vec()).await?;
        let mut input = PAPER_EXPAND_TAG.to_vec();
        input.extend_from_slice(&ctx_b);
        for (i, (com, s)) in commitments.iter().zip(&seeds).enumerate() {
            let expected = shake(&commit_input(i as u32 + 1, s)?, DIGEST_BYTES);
            self.hash_counts.commitments += 1;
            if expected != *com {
                return Err(ProtocolError::CheckFailed(
                    "opening does not match commitment".into(),
                ));
            }
            log.extend_from_slice(com);
            log.extend_from_slice(s);
            input.extend_from_slice(s);
        }
        if label == SHUFFLE_LABEL {
            self.shuffle_input = Some(input.clone());
        }
        self.hash_counts.expansions += 1;
        let mut stream = ShakeStream::new(&input);
        Ok(K::from_coin(&mut stream))
    }
}

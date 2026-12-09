//! The parameters of the full-field masks, each with its source.
//!
//! **What.** The bit width of a mask word, the number of candidates per coordinate, the stop
//! of the refill loop, the round layout, and the number of Beaver products one range check of
//! a candidate costs.
//!
//! **How to use.** [`MaskRounds::NETWORKED_RUN`] gives the rounds of the networked signing run;
//! [`range_products_per_word`] the triples one candidate's range check consumes (the caller
//! sizes its bank with it).
//!
//! **How it works.** A mask `R` must be uniform on `[0, q)`. It is built from `MASK_BITS`
//! random bits, the bit length of `q - 1`, and kept only if `R <= q - 1` (rejection sampling).
//! A candidate is rejected with probability `(2^23 - q) / 2^23 < 0.001` at q = 8 380 417, so
//! with two candidates a coordinate needs a refill with probability below `10^-6`.

use super::super::checked_open::Q;
use super::super::lanes::{ClearMultiplier, LaneCircuit, Wire, Word};
use super::super::ProtocolError;
use crate::transport::Round;

/// Bits of a mask word: the bit length of `q - 1` (23 for q = 8 380 417, FIPS 204).
pub const MASK_BITS: usize = (u64::BITS - (Q - 1).leading_zeros()) as usize;

/// Candidates drawn per coordinate and selection round; the first in range is kept. Source:
/// the networked run measured for the paper (two candidates; see the module documentation for
/// the refill probability).
pub const CANDIDATES_PER_COORDINATE: usize = 2;

/// Selection rounds after which the masks give up. Source: the networked run's stop ("8 rounds
/// is a test stop, not a cap"); a coordinate reaches it with probability below `10^-48`.
pub const SELECTION_ROUND_STOP: u64 = 8;

/// The rounds of the masks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskRounds {
    /// The first round of the random bits. Each square costs two rounds (the Beaver opening,
    /// then the opening of the square), counted up from here across all calls of one run.
    pub squares: Round,
    /// The first round of the range check of selection round 0.
    pub range: Round,
    /// The distance between the range-check rounds of consecutive selection rounds.
    pub range_stride: Round,
    /// The offset of the flag opening from the first range-check round of its selection round.
    pub flag_offset: Round,
}

impl MaskRounds {
    /// The rounds of the networked signing run (the harness's round numbers). The square
    /// openings would need 50 million openings to reach the range rounds.
    pub const NETWORKED_RUN: MaskRounds = MaskRounds {
        squares: 1_500_000_000,
        range: 1_600_000_000,
        range_stride: 1_000_000,
        flag_offset: 500_000,
    };

    /// The first round of the range check of selection round `round`.
    pub fn range_round(&self, round: u64) -> Round {
        self.range + round * self.range_stride
    }

    /// The round of the flag opening of selection round `round`.
    pub fn flag_round(&self, round: u64) -> Round {
        self.range_round(round) + self.flag_offset
    }
}

/// Beaver products of the range check `[R > q - 1]` of one candidate: the comparator of
/// `protocol::bits` on a word of [`MASK_BITS`] bits, counted by running it in the clear (22
/// at q = 8 380 417: one product per bit from the top bit down to the lowest zero of `q - 1`,
/// which is bit 0, and the first of them, by the constant 1, is free).
pub fn range_products_per_word() -> Result<usize, ProtocolError> {
    let word: Word = (0..MASK_BITS).map(|_| Wire::Shared(vec![0])).collect();
    let mut circuit = LaneCircuit::new(ClearMultiplier, 1, 0);
    super::super::lanes::run_ready(circuit.bit_gt(&word, Q - 1))?;
    Ok(circuit.products())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_measured_configuration_gives_the_harness_values() {
        assert_eq!(MASK_BITS, 23);
        assert_eq!(CANDIDATES_PER_COORDINATE, 2);
        assert_eq!(range_products_per_word().expect("sizing"), 22);
        let rounds = MaskRounds::NETWORKED_RUN;
        assert_eq!(rounds.range_round(1), 1_601_000_000);
        assert_eq!(rounds.flag_round(0), 1_600_500_000);
    }
}

//! The parameters of nonce generation and of its range check, each with its source.
//!
//! **What.** The per-member bound of a contribution, the bit width of the range check, the
//! rule that picks the checked coefficients, the round layout, and the number of Beaver
//! triples the check consumes.
//!
//! **How to use.** [`NonceParams::for_level`] gives the bound and the coefficient count for a
//! parameter set and a committee size; [`check_lanes`] the checked coefficients;
//! [`NonceRounds::NETWORKED_RUN`] the rounds of the networked signing run;
//! [`range_check_triples`] the triples to reserve in the bank.
//!
//! **How it works.** The bound and the width are rules in the committee size `n`, which give the
//! values of the networked runs measured for the paper at ML-DSA-65 with `(n, T) = (5, 3)`:
//! `b = 104 857` and `w = 18`. The range check itself is exact (bits are checked as bits, the
//! link and the comparison are exact), so it has no statistical soundness parameter of its
//! own; its soundness rests on the verified Beaver triples it consumes (`super::super::bank`).

use super::super::checked_open::Q;
use super::super::ProtocolError;
use crate::transport::Round;
use talus_core::level::MlDsaLevel;
use talus_core::params::N;

/// Stride of the rule that picks the checked coefficients: lane `j` is coefficient
/// `(j * CHECK_LANE_STRIDE + CHECK_LANE_OFFSET) mod L N`. Source: the networked run (the
/// harness's `lanes_n`), independent of the committee. 61 is prime and does not divide `L N`
/// (a multiple of 256) for any parameter set, so the lanes are distinct; with as many lanes as
/// coefficients (the measured configuration) every coefficient is checked once.
pub const CHECK_LANE_STRIDE: usize = 61;

/// Offset of the lane rule. Source: as [`CHECK_LANE_STRIDE`].
pub const CHECK_LANE_OFFSET: usize = 7;

/// The parameters of one nonce generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonceParams {
    /// Coefficients of the nonce vector `y` (`L * N`).
    pub coefficients: usize,
    /// Per-member bound `b`: each contribution coefficient lies in `[-(b - 1), b]`.
    pub bound: u64,
}

impl NonceParams {
    /// The parameters for the parameter set `L` and a committee of `committee_size` members:
    /// `L * N` coefficients and `b = floor(gamma1 / n)`, so that the sum of the `n`
    /// contributions lies in `[-(gamma1 - n), gamma1]`. Source: the paper's nonce
    /// distribution; at ML-DSA-65 and `n = 5`, `b = 104 857` (the measured run). At
    /// `n = 2T - 1`, the only committees the protocol validates, this is the paper's
    /// `b = floor(gamma1 / (2T - 1))`. Fails with [`ProtocolError::Unsupported`] for an empty
    /// committee or if `b < 1`.
    pub fn for_level<L: MlDsaLevel>(committee_size: usize) -> Result<Self, ProtocolError> {
        if committee_size == 0 {
            return Err(ProtocolError::Unsupported(
                "empty committee: no nonce bound".into(),
            ));
        }
        let n = committee_size as u64;
        let bound = u64::from(L::GAMMA1) / n;
        if bound < 1 {
            return Err(ProtocolError::Unsupported(format!(
                "committee of {committee_size}: gamma1 / n < 1"
            )));
        }
        Ok(Self {
            coefficients: L::L * N,
            bound,
        })
    }

    /// The public comparison constant `2b - 1`: an honest `sigma = g + b - 1` lies in
    /// `[0, 2b - 1]`.
    pub fn sigma_max(&self) -> u64 {
        2 * self.bound - 1
    }

    /// Bits of each dealt `sigma`: the bit length of `2b - 1` (18 at ML-DSA-65, `n = 5`).
    pub fn sigma_width(&self) -> usize {
        (u64::BITS - self.sigma_max().leading_zeros()) as usize
    }

    /// Beaver products of the comparison of one word: `width - 2` (16 at ML-DSA-65, `n = 5`).
    pub fn comparator_products(&self) -> usize {
        self.sigma_width().saturating_sub(2)
    }

    /// Checks that the bound fits the field and the comparator: `2^width < q`, `width >= 3`.
    pub(super) fn validate(&self) -> Result<(), ProtocolError> {
        let width = self.sigma_width();
        if width < 3 || (1u64 << width) >= Q {
            return Err(ProtocolError::Unsupported(format!(
                "nonce bound {} (sigma width {width})",
                self.bound
            )));
        }
        Ok(())
    }
}

/// The first `count` checked coefficients by the lane rule ([`CHECK_LANE_STRIDE`],
/// [`CHECK_LANE_OFFSET`]). Fails with [`ProtocolError::Shape`] unless
/// `1 <= count <= coefficients`, and with [`ProtocolError::Unsupported`] if the stride divides
/// the coefficient count (the lanes would repeat).
pub fn check_lanes(count: usize, coefficients: usize) -> Result<Vec<usize>, ProtocolError> {
    if count == 0 || count > coefficients {
        return Err(ProtocolError::Shape(format!(
            "{count} checked lanes of {coefficients} coefficients"
        )));
    }
    if coefficients.is_multiple_of(CHECK_LANE_STRIDE) {
        return Err(ProtocolError::Unsupported(format!(
            "{coefficients} coefficients: the lane stride {CHECK_LANE_STRIDE} divides it"
        )));
    }
    let lanes = (0..count)
        .map(|j| (j * CHECK_LANE_STRIDE + CHECK_LANE_OFFSET) % coefficients)
        .collect();
    Ok(lanes)
}

/// The F_q Beaver triples one range check consumes for `words` words (checked lanes times
/// committee size): `width` per word for the bitness products and `width - 2` per word for
/// the comparison. At ML-DSA-65, `n = 5`: `34` per word.
pub fn range_check_triples(params: &NonceParams, words: usize) -> usize {
    words * params.sigma_width() + words * params.comparator_products()
}

/// The rounds of one nonce generation and range check. All parties use the same layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonceRounds {
    /// The dealing of the contributions' shares.
    pub contribution: Round,
    /// The dealing of the bit shares of `sigma`.
    pub bits: Round,
    /// The Beaver opening of the bitness products.
    pub bitness: Round,
    /// The exact opening of the bitness and link residues.
    pub residues: Round,
    /// The comparator's `k`-th product (from 1) runs in round `comparator_base + k`.
    pub comparator_base: Round,
    /// The opening of the comparison flags.
    pub flags: Round,
}

impl NonceRounds {
    /// The layout of the networked signing run (the frozen harness's round numbers).
    pub const NETWORKED_RUN: NonceRounds = NonceRounds {
        contribution: 10,
        bits: 11,
        bitness: 800_000,
        residues: 800_001,
        comparator_base: 800_010,
        flags: 800_040,
    };

    /// The round of the comparator's `k`-th product, `k` from 1.
    pub fn comparator(&self, k: usize) -> Round {
        self.comparator_base + k as u64
    }

    /// Checks that the comparator rounds for `params` do not reach the other rounds.
    pub(super) fn validate(&self, params: &NonceParams) -> Result<(), ProtocolError> {
        let last = self.comparator(params.comparator_products());
        let fixed = [
            self.contribution,
            self.bits,
            self.bitness,
            self.residues,
            self.flags,
        ];
        let first = self.comparator(1);
        if fixed.iter().any(|&r| (first..=last).contains(&r)) {
            return Err(ProtocolError::Shape(format!(
                "comparator rounds {first}..={last} overlap the other nonce rounds"
            )));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};

    #[test]
    fn the_measured_configuration_gives_the_harness_values() {
        let p = NonceParams::for_level::<MlDsa65>(5).expect("params");
        assert_eq!(p.coefficients, 1280);
        assert_eq!(p.bound, 104_857);
        assert_eq!(p.sigma_width(), 18);
        assert_eq!(p.comparator_products(), 16);
        assert_eq!(range_check_triples(&p, 25), 25 * 34);
        let lanes = check_lanes(3, 1280).expect("lanes");
        assert_eq!(lanes, vec![7, 68, 129]);
        assert_eq!(NonceRounds::NETWORKED_RUN.comparator(1), 800_011);
        assert_eq!(NonceRounds::NETWORKED_RUN.comparator(16), 800_026);
        NonceRounds::NETWORKED_RUN.validate(&p).expect("rounds");
    }

    #[test]
    fn every_lane_is_checked_once_with_all_lanes() {
        for coefficients in [MlDsa44::L * N, MlDsa65::L * N, MlDsa87::L * N] {
            let mut lanes = check_lanes(coefficients, coefficients).expect("lanes");
            lanes.sort_unstable();
            assert_eq!(lanes, (0..coefficients).collect::<Vec<_>>());
        }
        assert!(check_lanes(0, 1280).is_err());
        assert!(check_lanes(1281, 1280).is_err());
    }

    #[test]
    fn an_empty_committee_has_no_bound() {
        assert!(matches!(
            NonceParams::for_level::<MlDsa65>(0),
            Err(ProtocolError::Unsupported(_))
        ));
        assert_eq!(
            NonceParams::for_level::<MlDsa65>(1).map(|p| p.bound),
            Ok(1 << 19)
        );
    }

    /// The bound, width and comparator size at the derived committees (`n = 2T - 1`,
    /// ML-DSA-65).
    #[test]
    fn the_derived_committees_give_the_derived_bounds() {
        for (n, bound, width, products) in [
            (3, 174_762, 19, 17),
            (5, 104_857, 18, 16),
            (9, 58_254, 17, 15),
            (19, 27_594, 16, 14),
        ] {
            let p = NonceParams::for_level::<MlDsa65>(n).expect("params");
            assert_eq!(
                (p.bound, p.sigma_width(), p.comparator_products()),
                (bound, width, products),
                "n = {n}"
            );
            p.validate().expect("valid");
            // the pooled sum of n range-checked contributions stays in the FIPS 204 range
            let gamma1 = u64::from(MlDsa65::GAMMA1);
            assert!(
                n as u64 * bound <= gamma1 && n as u64 * (bound - 1) < gamma1,
                "n = {n}"
            );
        }
    }

    /// The bound, width, comparator size and F_q triples per word at ML-DSA-44 and ML-DSA-87 at
    /// the committees `n = 2T - 1`, `T = 2, 3, 5, 10`: `b = floor(gamma1 / n)`
    /// with `gamma1 = 2^17` and `2^19`, width the bit length of `2b - 1`, `width - 2` products,
    /// `2 width - 2` triples per word. ML-DSA-87 has ML-DSA-65's `gamma1`, so its values.
    #[test]
    fn the_derived_committees_give_the_derived_bounds_at_ml_dsa_44_and_87() {
        fn check<L: MlDsaLevel>(coefficients: usize, rows: &[(usize, u64, usize, usize, usize)]) {
            for &(n, bound, width, products, per_word) in rows {
                let p = NonceParams::for_level::<L>(n).expect("params");
                assert_eq!(p.coefficients, coefficients);
                assert_eq!(
                    (p.bound, p.sigma_width(), p.comparator_products()),
                    (bound, width, products),
                    "n = {n}"
                );
                assert_eq!(range_check_triples(&p, 1), per_word, "n = {n}");
                p.validate().expect("valid");
                NonceRounds::NETWORKED_RUN.validate(&p).expect("rounds");
                let gamma1 = u64::from(L::GAMMA1);
                assert!(
                    n as u64 * bound <= gamma1 && n as u64 * (bound - 1) < gamma1,
                    "n = {n}"
                );
            }
        }
        check::<MlDsa44>(
            1024,
            &[
                (3, 43_690, 17, 15, 32),
                (5, 26_214, 16, 14, 30),
                (9, 14_563, 15, 13, 28),
                (19, 6_898, 14, 12, 26),
            ],
        );
        check::<MlDsa87>(
            1792,
            &[
                (3, 174_762, 19, 17, 36),
                (5, 104_857, 18, 16, 34),
                (9, 58_254, 17, 15, 32),
                (19, 27_594, 16, 14, 30),
            ],
        );
    }

    #[test]
    fn the_width_covers_the_range_for_other_committees() {
        for n in [2, 3, 7, 19, 255] {
            for p in [
                NonceParams::for_level::<MlDsa44>(n).expect("params"),
                NonceParams::for_level::<MlDsa87>(n).expect("params"),
            ] {
                p.validate().expect("valid");
                assert!(p.sigma_max() < 1 << p.sigma_width());
                assert!(p.sigma_max() >= 1 << (p.sigma_width() - 1));
            }
        }
    }
}

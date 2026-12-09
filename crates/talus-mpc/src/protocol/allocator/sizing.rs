//! Bank sizing: how much verified material the main bank of one signing attempt holds.
//!
//! **What.** [`MainBank::plan`] gives the GF(2^8) triples, daBits and F_q triples (with the
//! part kept as a reserve) and the bucket parameters of the daBit check for one attempt, from
//! the number of coordinates, the nonce check and the mask path of the run. Every count is
//! exactly what the run's steps ask the [`super::Allocator`] for, so the main bank is used up
//! except for the reserve.
//!
//! **How to use.** Call it before generating the main bank (`bank::generate`)
//! and pass its counts in the `BankRequest`; split off [`MainBank::reserve_fq_triples`] from
//! the end of the F_q triples as a separate reserve bank. It fails only if the parameters of
//! the circuits cannot be evaluated ([`ProtocolError`]).
//!
//! **How it works.** Each term is one consuming step, with its per-unit count named below and
//! its source given. On the measured path (`--qmask`, full-field masks, nonce range check
//! over F_q): the nonce range check, two candidates of [`MASK_BITS`] random bits per coordinate
//! (a source triple and a square triple per bit), the range check of each candidate, the
//! decomposition and clearance per coordinate, the accept tree, and the bridge of `w1` (one
//! daBit and one product per bit of `w1`), plus the reserve. The test variants (nonce checks
//! `masked` and `dp`, daBit-direct masks) consume GF(2^8) triples and daBits instead.

use super::super::bank::params::NONCE_CHECK_BUCKET_SIZE;
use super::super::bank::BucketParams;
use super::super::clearance;
use super::super::decompose::high_bits;
use super::super::masks::{self, CANDIDATES_PER_COORDINATE, MASK_BITS};
use super::super::nonce::{self, NonceParams};
use super::super::ProtocolError;

/// F_q triples per shared random bit of a mask: the source triple whose `a` is the bit's value
/// and the triple of its square. Source: `protocol::masks` (random bits), as the networked run.
pub const FQ_TRIPLES_PER_RANDOM_BIT: usize = 2;

/// Mask coordinates whose refill the reserve covers, on top of the reserve bits. Source: the
/// networked run's sizing (two refilled coordinates).
pub const RESERVE_REFILL_COORDINATES: usize = 2;

/// GF(2^8) triples per bit of a comparator `[x > c]` on bit shares (`bit_gt_batch` of the
/// test variants). Source: the frozen harness (`3 * width`, `RANGE_PER_WORD = 69` for 23 bits).
pub const GF_RANGE_TRIPLES_PER_BIT: usize = 3;

/// GF(2^8) triples of the range check of one mask word of the test variants:
/// [`GF_RANGE_TRIPLES_PER_BIT`] times [`MASK_BITS`] (69; the frozen harness's
/// `RANGE_PER_WORD`).
pub const GF_RANGE_TRIPLES_PER_MASK_WORD: usize = GF_RANGE_TRIPLES_PER_BIT * MASK_BITS;

/// GF(2^8) triples per coordinate of the GF(2^8) decomposition of the test variants. Source:
/// the frozen harness's sizing.
pub const GF_CONVERSION_TRIPLES_PER_LANE: usize = 242;

/// GF(2^8) triples per coordinate of the GF(2^8) clearance of the test variants. Source: the
/// frozen harness's sizing (`BCC_N`).
pub const GF_CLEARANCE_TRIPLES_PER_LANE: usize = 137;

/// The nonce input check of the run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonceCheck {
    /// The range check over F_q of `protocol::nonce` (`--ncheck nq`, the measured path).
    FieldRange,
    /// A test variant on GF(2^8) bit shares (`--ncheck masked`, `dp`).
    TestVariant,
}

/// What the sizing depends on.
#[derive(Clone, Copy, Debug)]
pub struct SizingInput<'a> {
    /// Coordinates of the commitment (`k`, 1536 for the full ML-DSA-65 shape).
    pub coordinates: usize,
    /// Nonce coefficients the input check covers per dealer (`kn`).
    pub checked_lanes: usize,
    /// The committee size `n` (every member deals a nonce contribution).
    pub committee_size: usize,
    /// The threshold `T`: the number of daBit suppliers, which sets the bucket size of the
    /// bridge daBits (`BucketParams::bridge`).
    pub threshold: usize,
    /// The nonce parameters of the level and committee.
    pub nonce: &'a NonceParams,
    /// The nonce input check.
    pub nonce_check: NonceCheck,
    /// Whether the masks are the full-field masks of `protocol::masks` (`--qmask`).
    pub full_field_masks: bool,
    /// Random bits held in the reserve (`--qres`; 0 for no reserve).
    pub reserve_bits: usize,
    /// `gamma2` of the level.
    pub gamma2: u64,
    /// `beta` of the level.
    pub beta: u64,
}

/// The main bank of one attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MainBank {
    /// GF(2^8) triples.
    pub gf_triples: usize,
    /// daBits.
    pub dabits: usize,
    /// F_q triples, the reserve included.
    pub fq_triples: usize,
    /// The last F_q triples, kept as the reserve bank (0 without full-field masks).
    pub reserve_fq_triples: usize,
    /// The bucket parameters of the daBit check.
    pub buckets: BucketParams,
    /// Beaver products of the range check of one mask candidate (0 without full-field masks).
    pub range_products_per_word: usize,
    /// Beaver products of the decomposition and clearance of one coordinate (0 without
    /// full-field masks).
    pub products_per_lane: usize,
}

impl MainBank {
    /// The main bank for `input`; see the module documentation.
    pub fn plan(input: &SizingInput<'_>) -> Result<MainBank, ProtocolError> {
        if input.full_field_masks {
            Self::full_field(input)
        } else {
            Ok(Self::test_variants(input))
        }
    }

    /// The measured path: full-field masks, conversion over F_q.
    fn full_field(input: &SizingInput<'_>) -> Result<MainBank, ProtocolError> {
        let k = input.coordinates;
        let range_products_per_word = masks::range_products_per_word()?;
        let products_per_lane = clearance::products_per_lane(input.gamma2, input.beta)?;
        let reserve_fq_triples = reserve(input.reserve_bits, range_products_per_word);
        let mask_bits = CANDIDATES_PER_COORDINATE * k * MASK_BITS;
        let w1_bits = high_bits(input.gamma2)? * k;
        let fq_triples = nonce_check_fq_triples(input)
            + FQ_TRIPLES_PER_RANDOM_BIT * mask_bits
            + CANDIDATES_PER_COORDINATE * k * range_products_per_word
            + k * products_per_lane
            + clearance::tree_triples(k)
            + w1_bits
            + reserve_fq_triples;
        Ok(MainBank {
            gf_triples: 0,
            dabits: w1_bits,
            fq_triples,
            reserve_fq_triples,
            buckets: BucketParams::bridge(input.threshold, w1_bits)?,
            range_products_per_word,
            products_per_lane,
        })
    }

    /// The test variants: daBit-direct masks and the GF(2^8) conversion; the nonce check over
    /// F_q or on GF(2^8) bit shares.
    fn test_variants(input: &SizingInput<'_>) -> MainBank {
        let k = input.coordinates;
        let words = input.checked_lanes * input.committee_size;
        let mask_dabits = CANDIDATES_PER_COORDINATE * k * MASK_BITS;
        let field_range = input.nonce_check == NonceCheck::FieldRange;
        let (dabits, nonce_gf, buckets) = if field_range {
            let buckets = BucketParams::with_default_audit(NONCE_CHECK_BUCKET_SIZE, mask_dabits);
            (mask_dabits, 0, buckets)
        } else {
            // the dealt words `sigma` of the test nonce checks have the width of the nonce bound
            // (`NonceParams::sigma_width`: 18 at ML-DSA-65, n = 5, the frozen harness's value)
            let sigma_bits = input.nonce.sigma_width();
            let dabits = words * sigma_bits + mask_dabits;
            let nonce_gf = words * GF_RANGE_TRIPLES_PER_BIT * sigma_bits;
            (dabits, nonce_gf, BucketParams::default_for(dabits))
        };
        let gf_triples = nonce_gf
            + CANDIDATES_PER_COORDINATE * k * GF_RANGE_TRIPLES_PER_MASK_WORD
            + k * (GF_CONVERSION_TRIPLES_PER_LANE + GF_CLEARANCE_TRIPLES_PER_LANE)
            + clearance::tree_triples(k);
        MainBank {
            gf_triples,
            dabits,
            fq_triples: nonce_check_fq_triples(input),
            reserve_fq_triples: 0,
            buckets,
            range_products_per_word: 0,
            products_per_lane: 0,
        }
    }
}

/// F_q triples of the nonce range check over F_q (none for the test variants).
fn nonce_check_fq_triples(input: &SizingInput<'_>) -> usize {
    match input.nonce_check {
        NonceCheck::FieldRange => {
            let words = input.checked_lanes * input.committee_size;
            nonce::range_check_triples(input.nonce, words)
        }
        NonceCheck::TestVariant => 0,
    }
}

/// F_q triples of the reserve: [`FQ_TRIPLES_PER_RANDOM_BIT`] per reserve bit, plus the random
/// bits and range checks of the candidates of [`RESERVE_REFILL_COORDINATES`] coordinates; none
/// without reserve bits.
fn reserve(reserve_bits: usize, range_products_per_word: usize) -> usize {
    if reserve_bits == 0 {
        return 0;
    }
    let candidate_bits = CANDIDATES_PER_COORDINATE * MASK_BITS;
    let per_coordinate = FQ_TRIPLES_PER_RANDOM_BIT * candidate_bits
        + CANDIDATES_PER_COORDINATE * range_products_per_word;
    FQ_TRIPLES_PER_RANDOM_BIT * reserve_bits + RESERVE_REFILL_COORDINATES * per_coordinate
}

//! The parameters of the bank generation, each with its source and the committee it was set
//! for.
//!
//! **What.** Batch sizes, the fan-in of the product check, the bucket sizes and audit counts
//! of the daBit check, and the rules that pick the daBit suppliers and the number of outputs
//! per extraction batch.
//!
//! **How to use.** [`BucketParams`] values are passed to `generate`; the constants
//! and rules here are the values the networked signing run uses.
//!
//! **How it works.** Every fixed value is the one of the networked runs measured for the
//! paper, at ML-DSA-65 with the committee `(n, T) = (5, 3)`. Where the value depends on the
//! committee the dependence is written as a rule (`T` outputs per extraction batch, the first
//! `T` parties as suppliers, the bucket size of a refill or bridge batch as a function of `T`,
//! [`super::bucket_bound`]), which reproduces the measured value at `(5, 3)`. The bucket sizes
//! of the test variants ([`DEFAULT_BUCKET_SIZE`], [`NONCE_CHECK_BUCKET_SIZE`]) stay fixed at
//! their `(5, 3)` values; they are not used by a production run.

use super::super::ProtocolError;
use super::bucket_bound::{bucket_size, BatchKind};
use talus_core::sharing::PartyId;

/// The largest committee the generation accepts. The GF(2^8) side evaluates the sharing of
/// party `i` at the field element with byte value `i`, so the ids must be distinct nonzero
/// bytes: `n <= 255`. From `n = 256` on the points collide and reconstruction silently breaks.
/// Source: the size of GF(2^8); independent of `T`; the same bound as every context's
/// ([`crate::protocol::committee::MAX_COMMITTEE_SIZE`]).
pub const MAX_COMMITTEE_SIZE: usize = crate::protocol::committee::MAX_COMMITTEE_SIZE;

/// Fan-in of each compression layer of the batched product check (groups folded into one per
/// layer). Source: the networked run (`KC`), at `(5, 3)`. The check's soundness depends on the
/// size of the check field, not on the committee.
pub const PRODUCT_CHECK_FAN_IN: usize = 3;

/// The largest number of triples verified as one factory instance; larger requests are split
/// into instances of at most this size, each with its own coins and VALID vote. Source:
/// measured tuning value of the networked run (`FCH`, memory per instance), at `(5, 3)`.
pub const FACTORY_INSTANCE_MAX: usize = 131_072;

/// The bucket parameters of one daBit batch: each output daBit is checked against
/// `bucket_size - 1` witnesses from the same supplier, after `audited` raw bits per supplier
/// have been opened by their own-point audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BucketParams {
    /// Raw bits per bucket (`g`): one representative and `g - 1` witnesses.
    pub bucket_size: usize,
    /// Raw bits per supplier opened by the audit (`O`).
    pub audited: usize,
}

/// Numerator and denominator of the default audit count `O = 3 M / 2` for `M` daBits.
/// Source: the networked run (`gen_bank`: "g = 15, O = 1.5M"), at `(5, 3)`, three suppliers.
pub const AUDIT_PER_DABIT: (usize, usize) = (3, 2);

/// Default bucket size when the caller gives none (the test variants `--ncheck masked`, `dp`).
/// Source: the networked run (`gen_bank`, "g = 15"), at `(5, 3)`, three suppliers. Fixed: not
/// re-derived per committee (it serves only the test variants).
pub const DEFAULT_BUCKET_SIZE: usize = 15;

/// Bucket size of the main bank for the native-q nonce check without F_q masks (a test
/// variant). Source: the networked run (`main`, "g = 17"), at `(5, 3)`, three suppliers. Fixed:
/// not re-derived per committee (test-only).
pub const NONCE_CHECK_BUCKET_SIZE: usize = 17;

/// DaBits of one refill batch: 2 candidates of 23 bits. Source: the networked run
/// (`refill_bank`, "M = 46"), at `(5, 3)`; independent of the committee.
pub const REFILL_DABITS: usize = super::bucket_bound::MEASURED_REFILL.dabits;

impl BucketParams {
    /// Bucket size `bucket_size` and the default audit count `3 M / 2` for `dabits = M`.
    pub fn with_default_audit(bucket_size: usize, dabits: usize) -> Self {
        let (num, den) = AUDIT_PER_DABIT;
        Self {
            bucket_size,
            audited: num * dabits / den,
        }
    }

    /// The defaults of [`DEFAULT_BUCKET_SIZE`] and `3 M / 2`.
    pub fn default_for(dabits: usize) -> Self {
        Self::with_default_audit(DEFAULT_BUCKET_SIZE, dabits)
    }

    /// The parameters of a refill batch ([`REFILL_DABITS`] daBits) for a committee with
    /// threshold `threshold`: the bucket size of [`bucket_size`] for [`BatchKind::Refill`] and
    /// the default audit count (69). At `T = 3`: `g = 206`, the measured value. Fails with
    /// [`ProtocolError::Unsupported`] if the rule has no bucket size for `threshold`.
    pub fn refill(threshold: usize) -> Result<Self, ProtocolError> {
        let g = rule_bucket_size(BatchKind::Refill, threshold)?;
        Ok(Self::with_default_audit(g, REFILL_DABITS))
    }

    /// The parameters of the bridge daBits of `w1` (`dabits` of them) in the main bank of the
    /// measured path, for a committee with threshold `threshold`: the bucket size of
    /// [`bucket_size`] for [`BatchKind::Bridge`] and the default audit count. At `T = 3`:
    /// `g = 23`, the measured value. Fails as [`BucketParams::refill`].
    pub fn bridge(threshold: usize, dabits: usize) -> Result<Self, ProtocolError> {
        let g = rule_bucket_size(BatchKind::Bridge, threshold)?;
        Ok(Self::with_default_audit(g, dabits))
    }
}

/// [`bucket_size`] or [`ProtocolError::Unsupported`].
fn rule_bucket_size(kind: BatchKind, threshold: usize) -> Result<usize, ProtocolError> {
    bucket_size(kind, threshold).ok_or_else(|| {
        ProtocolError::Unsupported(format!(
            "no daBit bucket size for {kind:?} batches at T = {threshold}"
        ))
    })
}

/// The daBit suppliers of a committee: its `threshold` smallest ids.
///
/// Rule: with at most `threshold - 1` corrupt parties, at least one of `threshold` suppliers is
/// honest, so the XOR of one bit from each supplier is uniform and unknown to the adversary.
/// At `(5, 3)` this is parties 1, 2 and 3, the suppliers of the measured runs.
pub fn dabit_suppliers(committee: &[PartyId], threshold: usize) -> Vec<PartyId> {
    let mut ids = committee.to_vec();
    ids.sort_unstable();
    ids.truncate(threshold);
    ids
}

/// Outputs of one extraction batch: `threshold`. With `n` dealers of whom at most
/// `threshold - 1` are corrupt, `n - threshold + 1 >= threshold` outputs are uniform when
/// `n >= 2 threshold - 1`. At `(5, 3)` this is the 3 of the measured runs.
pub fn outputs_per_batch(threshold: usize) -> usize {
    threshold
}

/// The number of extraction batches that give at least `count` outputs, `outputs` per batch.
pub(super) fn batches_for(count: usize, outputs: usize) -> usize {
    count.div_ceil(outputs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::manual_div_ceil)] // the networked run's own expressions, for comparison
    fn the_rules_reproduce_the_measured_values_at_5_3() {
        assert_eq!(dabit_suppliers(&[4, 2, 5, 1, 3], 3), vec![1, 2, 3]);
        assert_eq!(outputs_per_batch(3), 3);
        for m in [1usize, 2, 3, 4, 100, 131_072] {
            // The networked run's counts: (2m + 2) / 3 and (m + 2) / 3.
            let (random_batches, double_batches) = ((2 * m + 2) / 3, (m + 2) / 3);
            assert_eq!(batches_for(2 * m, 3), random_batches);
            assert_eq!(batches_for(m, 3), double_batches);
        }
        assert_eq!(
            BucketParams::refill(3),
            Ok(BucketParams {
                bucket_size: 206,
                audited: 69
            })
        );
        assert_eq!(
            BucketParams::bridge(3, 6144),
            Ok(BucketParams {
                bucket_size: 23,
                audited: 9216
            })
        );
        assert_eq!(
            BucketParams::default_for(6144),
            BucketParams {
                bucket_size: 15,
                audited: 9216
            }
        );
    }
}

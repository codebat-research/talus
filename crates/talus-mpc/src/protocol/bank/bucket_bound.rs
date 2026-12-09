//! The bucket size of a daBit batch as a function of the number of suppliers `T`.
//!
//! **What.** [`bucket_size`] gives the bucket size `g` of a daBit batch kind ([`BatchKind`]) for
//! a committee with `T` daBit suppliers. The rule is: the smallest `g >= 2` whose bound over the
//! `T` suppliers is at most the bound the same batch achieves in the measured committee
//! `(n, T) = (5, 3)`. So no committee gets a weaker batch than the measured one, and at `T = 3`
//! the rule gives the measured value (206 for a refill batch, 23 for the bridge batch).
//!
//! **How to use.** Call [`bucket_size`] with the batch kind and the threshold; pair it with the
//! default audit count (`super::BucketParams::with_default_audit`). Every member must use the
//! same `T`, which the context guarantees.
//!
//! **How it works.** One supplier that deals `k` bad raw bits gets a bad output past the check
//! with probability at most
//!
//! ```text
//! f_M(k) = M C(R - k, O) C(k, g) / ( C(R, O) C(gM, g) ),   R = O + g M,
//! ```
//!
//! for `M` daBits, `O` audited raw bits and buckets of `g` (none of the `k` is audited, and some
//! bucket is all bad). This is the per-supplier bucket lemma of the daBit check: a cut-and-choose
//! audit of `O` of the `R` raw bits followed by bucketing of the rest into groups of `g`, where a
//! supplier's bad output needs all `g` raw bits of one bucket to be bad and none of its bad bits
//! to be audited (the frozen harness states it at `(5, 3)` as
//! `exact 3 max_k f_M(k) < 2^-216, maximiser k = 7150`).
//! An output is bad only if some supplier's representative is bad, so a union over the `T`
//! suppliers bounds a batch by `T max_k f_M(k)` (only the at most `T - 1` corrupt suppliers can
//! deal bad bits, so `T - 1` would be a valid sharper factor; it is not used). The target of a
//! batch kind is `3 max_k f_M(k)` at its measured `(M, O, g)`, evaluated at the measured batch
//! size `M` (the full ML-DSA-65 shape) whatever the batch's own size: at ML-DSA-44 the bridge
//! batch is that batch (`6 * 1024 = 6144`), at ML-DSA-87 (`4 * 2048 = 8192`) the sizes are
//! ML-DSA-65's, which meet the target at its own size with room (evaluating the rule at the own
//! size would give one less at `T = 2..=10`). The target is the same absolute value at every
//! level; it is a statistical term, not scaled to a NIST category.
//!
//! `f_M` increases in `k` while `g R - O - (O + g) k >= 0` (the ratio `f(k + 1) / f(k)` is
//! `(gM - k)(k + 1) / ((R - k)(k + 1 - g))`), so its maximum is at
//! `k = ceil((g R - O) / (O + g))`. The comparison is made in natural logarithms, with
//! `ln f = ln M + sum_{i < k} ln(1 - O / (R - i)) + sum_{i < g} ln((k - i) / (gM - i))`, which has
//! no cancellation. At `T = 3` both sides are the same computation, so the measured `g` passes
//! exactly. Every value in the test table below was also checked in exact rational arithmetic;
//! the smallest margin there is 0.0009 bits, far above the rounding of the sums.

/// A kind of daBit batch, with the parameters it was measured with at `(5, 3)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchKind {
    /// A refill batch of the daBit-direct masks (`protocol::allocator::refill`).
    Refill,
    /// The bridge daBits of `w1` in the main bank of the measured path (`--qmask`).
    Bridge,
}

/// The measured parameters of a batch kind: `M` daBits, `O` audited raw bits per supplier, and
/// the bucket size `g`, all at `(n, T) = (5, 3)` and ML-DSA-65.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeasuredBatch {
    /// DaBits of the batch (`M`).
    pub dabits: usize,
    /// Audited raw bits per supplier (`O = 3M / 2`).
    pub audited: usize,
    /// Bucket size (`g`).
    pub bucket_size: usize,
}

/// The suppliers of the measured committee: `T = 3`. Source: the networked run at `(5, 3)`; the
/// targets below are `MEASURED_SUPPLIERS max_k f_M(k)`.
pub const MEASURED_SUPPLIERS: usize = 3;

/// The smallest bucket size the bank accepts (one representative and one witness). Source:
/// `protocol/bank/dabits.rs`, which refuses `g < 2`.
pub const MIN_BUCKET_SIZE: usize = 2;

/// The largest bucket size: it is written as one byte in the claim header. Source:
/// `protocol/bank/dabits.rs` (the header field and the check `2..=255`).
pub const MAX_BUCKET_SIZE: usize = 255;

/// A refill batch as measured: 46 daBits (two candidates of 23 bits), `O = 69`, `g = 206`.
/// Source: the networked run (`refill_bank`, `REFILL_G`): `3 max_k f_46(k) = 2^-216.367`.
pub const MEASURED_REFILL: MeasuredBatch = MeasuredBatch {
    dabits: 46,
    audited: 69,
    bucket_size: 206,
};

/// The bridge batch as measured: the bits of `w1` at ML-DSA-65, `4 * 1536 = 6144` daBits,
/// `O = 9216`, `g = 23`. Source: the networked run (`main`, the bucket size 23 of the
/// bridge daBits):
/// `3 max_k f_6144(k) = 2^-217.874`.
pub const MEASURED_BRIDGE: MeasuredBatch = MeasuredBatch {
    dabits: 6144,
    audited: 9216,
    bucket_size: 23,
};

impl BatchKind {
    /// The measured parameters of this kind.
    pub fn measured(self) -> MeasuredBatch {
        match self {
            BatchKind::Refill => MEASURED_REFILL,
            BatchKind::Bridge => MEASURED_BRIDGE,
        }
    }
}

/// The bucket size of a batch of `kind` for a committee with `suppliers` daBit suppliers (the
/// threshold `T`): the smallest `g >= 2` with `T max_k f_M(k; g, O) <= 3 max_k f_M(k; g_3, O)`,
/// where `(M, O, g_3)` are the measured parameters of `kind`. Gives the measured `g_3` at
/// `T = 3`. Returns `None` for `suppliers = 0` or if no `g <= 255` meets the target (not the
/// case for any `T <= 255`).
pub fn bucket_size(kind: BatchKind, suppliers: usize) -> Option<usize> {
    if suppliers == 0 {
        return None;
    }
    let measured = kind.measured();
    let target = ln_union_bound(&measured, measured.bucket_size, MEASURED_SUPPLIERS);
    let meets = |g: usize| ln_union_bound(&measured, g, suppliers) <= target;
    let mut g = measured.bucket_size;
    while g > MIN_BUCKET_SIZE && meets(g - 1) {
        g -= 1;
    }
    while !meets(g) {
        g += 1;
        if g > MAX_BUCKET_SIZE {
            return None;
        }
    }
    Some(g)
}

/// `ln(suppliers * max_k f_M(k))` for the batch's `M` and `O` and buckets of `g`.
fn ln_union_bound(batch: &MeasuredBatch, g: usize, suppliers: usize) -> f64 {
    (suppliers as f64).ln() + ln_max_f(batch.dabits, g, batch.audited)
}

/// `ln max_k f_M(k)` (see the module documentation).
fn ln_max_f(dabits: usize, g: usize, audited: usize) -> f64 {
    let k = maximiser(dabits, g, audited);
    ln_f(dabits, g, audited, k)
}

/// The first maximiser of `f_M(k)`: `ceil((g R - O) / (O + g))`, clamped to `g..=gM`.
fn maximiser(dabits: usize, g: usize, audited: usize) -> usize {
    let raw = audited + g * dabits;
    let numerator = g * raw - audited;
    let denominator = audited + g;
    numerator.div_ceil(denominator).clamp(g, g * dabits)
}

/// `ln f_M(k)` for `g <= k <= gM`.
fn ln_f(dabits: usize, g: usize, audited: usize, k: usize) -> f64 {
    let raw = (audited + g * dabits) as f64;
    let audited = audited as f64;
    let none_audited: f64 = (0..k).map(|i| (-audited / (raw - i as f64)).ln_1p()).sum();
    let bucket_cells = (g * dabits) as f64;
    let all_bad_bucket: f64 = (0..g)
        .map(|i| ((k - i) as f64 / (bucket_cells - i as f64)).ln())
        .sum();
    (dabits as f64).ln() + none_audited + all_bad_bucket
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The values of the rule, as computed independently in exact rational arithmetic.
    #[test]
    fn the_rule_reproduces_the_exact_table() {
        let refill = [
            (2, 205),
            (3, 206),
            (4, 207),
            (5, 208),
            (10, 211),
            (22, 213),
            (29, 214),
            (32, 215),
            (64, 217),
            (128, 220),
        ];
        for (t, g) in refill {
            assert_eq!(bucket_size(BatchKind::Refill, t), Some(g), "refill T = {t}");
        }
        let bridge = [
            (2, 23),
            (3, 23),
            (4, 24),
            (5, 24),
            (10, 24),
            (32, 24),
            (128, 24),
        ];
        for (t, g) in bridge {
            assert_eq!(bucket_size(BatchKind::Bridge, t), Some(g), "bridge T = {t}");
        }
    }

    #[test]
    fn the_measured_committee_gives_the_measured_values() {
        assert_eq!(
            bucket_size(BatchKind::Refill, MEASURED_SUPPLIERS),
            Some(206)
        );
        assert_eq!(bucket_size(BatchKind::Bridge, MEASURED_SUPPLIERS), Some(23));
    }

    #[test]
    fn the_maximiser_and_the_bound_match_the_harness_comment() {
        // `exact 3 max_k f_M(k) < 2^-216, maximiser k = 7150` (frozen harness, refill batch).
        assert_eq!(maximiser(46, 206, 69), 7150);
        let bits = ln_union_bound(&MEASURED_REFILL, 206, 3) / std::f64::consts::LN_2;
        assert!((bits + 216.367_24).abs() < 1e-4, "{bits}");
        let bits = ln_union_bound(&MEASURED_BRIDGE, 23, 3) / std::f64::consts::LN_2;
        assert!((bits + 217.874_09).abs() < 1e-4, "{bits}");
    }

    #[test]
    fn the_maximiser_is_a_local_maximum() {
        for (m, g, o) in [
            (46, 206, 69),
            (6144, 23, 9216),
            (6144, 24, 9216),
            (46, 2, 69),
        ] {
            let k = maximiser(m, g, o);
            let at = ln_f(m, g, o, k);
            assert!(
                at >= ln_f(m, g, o, k - 1) && at >= ln_f(m, g, o, k + 1),
                "({m},{g},{o})"
            );
        }
    }

    /// The bridge batch of ML-DSA-87 has `4 * 2048 = 8192` daBits and `O = 12288`. The rule is
    /// evaluated at the measured batch (`M = 6144`) whatever the batch size, so ML-DSA-87 gets
    /// the ML-DSA-65 bucket sizes. At its own size that batch meets the target with room
    /// (`3 max_k f = 2^-226.995` at `g = 23`); the smallest sizes that would meet it there are
    /// one less at these `T`.
    #[test]
    fn the_ml_dsa_87_bridge_batch_meets_the_target_at_its_own_size() {
        let own = MeasuredBatch {
            dabits: 8192,
            audited: 12288,
            bucket_size: 23,
        };
        let target = ln_union_bound(&MEASURED_BRIDGE, MEASURED_BRIDGE.bucket_size, 3);
        for (t, rule, smallest_at_own_size) in [
            (2, 23, 22),
            (3, 23, 22),
            (4, 24, 23),
            (5, 24, 23),
            (10, 24, 23),
        ] {
            assert_eq!(bucket_size(BatchKind::Bridge, t), Some(rule), "T = {t}");
            assert!(ln_union_bound(&own, rule, t) <= target, "T = {t}");
            let smallest = smallest_at_own_size;
            assert!(ln_union_bound(&own, smallest, t) <= target, "T = {t}");
            assert!(ln_union_bound(&own, smallest - 1, t) > target, "T = {t}");
        }
        let bits = ln_union_bound(&own, 23, 3) / std::f64::consts::LN_2;
        assert!((bits + 226.995).abs() < 1e-3, "{bits}");
    }

    #[test]
    fn no_suppliers_is_refused() {
        assert_eq!(bucket_size(BatchKind::Refill, 0), None);
    }
}

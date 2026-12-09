//! The committees `(level, n, T)` the networked protocol accepts.
//!
//! **What.** Three rules. [`check_shape`] is the one every networked step relies on: `T >= 2`,
//! `n >= 2T - 1` and `n <= 255`. [`check_analysed_shape`] admits only `n = 2T - 1`, the
//! committees the paper's analysis covers. [`check_validated`] admits only the parameter sets
//! and committees whose security parameters have been derived, [`VALIDATED_SHAPES`]: ML-DSA-65
//! with `(n, T) = (3, 2), (5, 3), (9, 5), (19, 10)`. [`Ctx::new`](super::Ctx::new) applies all
//! three, so no step runs for a committee that fails one, and the level-generic steps refuse a
//! parameter set other than the context's ([`Ctx::require_level`](super::Ctx::require_level)).
//!
//! **How to use.** Library callers do not call them themselves: building a context does. Call
//! them directly to refuse a configuration before any network is set up. A test that runs the
//! steps at a committee or level whose parameters are not derived builds its contexts with
//! `Ctx::unvalidated` (feature `unvalidated-params`, test builds only): the shape rule still
//! holds there, and the run says nothing about security.
//!
//! **How it works.** Each bound has one source:
//!
//! * `T >= 2`: with `T = 1` a sharing has degree 0, so every share equals the secret;
//! * `n >= 2T - 1`: a checked opening interpolates from `T` shares and checks the other `n - T`
//!   against the result, so a share off the polynomial (or a sharing of too high a degree) is
//!   detected only if `n - T >= T - 1`. This is also the honest-majority setting of the paper;
//! * `n <= 255`: the GF(2^8) side of the protocol evaluates party `i`'s sharing at the field
//!   element with byte value `i`, so the ids must be distinct nonzero bytes;
//! * `n = 2T - 1`: the paper's theorem covers a committee of exactly `2T - 1` members, with the
//!   nonce bound `b = floor(gamma1 / (2T - 1))` and a hiding assumption with `T` honest
//!   contributions. For `n > 2T - 1` both differ and no analysis covers them.
//!
//! The parameters that depend on the committee are derived per `T` and `n`:
//! the daBit bucket sizes of the refill and bridge batches (`protocol/bank/bucket_bound.rs`), the
//! batch counts (`T` outputs per extraction), the nonce bound `b = floor(gamma1 / n)` and the
//! sizes that follow from it. Only `(5, 3)` has measured evidence; the other validated committees
//! are validated by that derivation and by functional runs. ML-DSA-44 and ML-DSA-87 are not
//! enabled in this version; enabling them needs per-level security parameters that are not yet
//! validated. The code paths are level-generic (the decomposition at `gamma2 = (q - 1) / 88`
//! with 6 bits of `w1`, the bridge, the nonce bound and the bank sized per level, the per-key
//! ledger cap of the level), and tests reach them only through the test-only override
//! (feature `unvalidated-params`); such a run checks the code and says nothing about security.

use super::ProtocolError;
use talus_core::level::MlDsaLevel;

/// The smallest threshold a networked step accepts. Source: with `T = 1` a sharing has degree 0,
/// so every share equals the secret.
pub const MIN_THRESHOLD: usize = 2;

/// The largest committee a networked step accepts. Source: the size of GF(2^8), whose nonzero
/// elements are the evaluation points of the parties' Boolean shares (`i as u8` for party `i`);
/// from `n = 256` on the points collide. A larger committee needs a larger binary field.
pub const MAX_COMMITTEE_SIZE: usize = 255;

/// An ML-DSA parameter set (FIPS 204), as the committee gate names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// ML-DSA-44.
    MlDsa44,
    /// ML-DSA-65.
    MlDsa65,
    /// ML-DSA-87.
    MlDsa87,
}

impl Level {
    /// The level of the parameter set `L`, told apart by its matrix dimensions `(k, l)`: (4, 4),
    /// (6, 5) and (8, 7) (FIPS 204, Table 1). Fails with [`ProtocolError::Unsupported`] for any
    /// other dimensions.
    pub fn of<L: MlDsaLevel>() -> Result<Level, ProtocolError> {
        match (L::K, L::L) {
            (4, 4) => Ok(Level::MlDsa44),
            (6, 5) => Ok(Level::MlDsa65),
            (8, 7) => Ok(Level::MlDsa87),
            (k, l) => Err(ProtocolError::Unsupported(format!(
                "parameter set with (k, l) = ({k}, {l})"
            ))),
        }
    }

    /// The name of the parameter set (`ML-DSA-65`), as hashed into the entry context.
    pub fn name(self) -> &'static str {
        match self {
            Level::MlDsa44 => "ML-DSA-44",
            Level::MlDsa65 => "ML-DSA-65",
            Level::MlDsa87 => "ML-DSA-87",
        }
    }
}

/// The parameter sets and committees `(level, n, T)` whose security parameters are derived:
/// ML-DSA-65 with `n = 2T - 1` for `T = 2, 3, 5, 10`. Source: `(5, 3)` is the networked run of
/// the paper (measured); the others are validated by the derivation of their parameters
/// (bucket sizes, batch counts, nonce bound and sizes per committee) and by functional runs,
/// not by measurements.
pub const VALIDATED_SHAPES: &[(Level, usize, usize)] = &[
    (Level::MlDsa65, 3, 2),
    (Level::MlDsa65, 5, 3),
    (Level::MlDsa65, 9, 5),
    (Level::MlDsa65, 19, 10),
];

/// Refuses a committee of `n` parties with threshold `t` that the protocol cannot run.
///
/// **What.** `Ok` if `t >= MIN_THRESHOLD`, `n >= 2t - 1` and `n <= MAX_COMMITTEE_SIZE`; otherwise
/// [`ProtocolError::Unsupported`] naming the bound that fails.
///
/// **How to use.** [`Ctx::new`](super::Ctx::new) calls it; call it directly to check a
/// configuration before the network is set up. It is validation only.
///
/// **How it works.** See the module documentation for the source of each bound. `n >= 2t - 1`
/// is tested as `t <= ceil(n / 2)`, which cannot overflow; it also implies `t <= n`.
pub fn check_shape(n: usize, t: usize) -> Result<(), ProtocolError> {
    if n > MAX_COMMITTEE_SIZE {
        return Err(ProtocolError::Unsupported(format!(
            "committee of {n} parties: the GF(2^8) evaluation points allow at most {MAX_COMMITTEE_SIZE}"
        )));
    }
    if t < MIN_THRESHOLD || t > n.div_ceil(2) {
        return Err(ProtocolError::Unsupported(format!(
            "(n, T) = ({n}, {t}): need T >= {MIN_THRESHOLD} and n >= 2T - 1"
        )));
    }
    Ok(())
}

/// Refuses a committee the paper's analysis does not cover: `n != 2T - 1`.
///
/// **What.** `Ok` if `n = 2t - 1` (for a shape that passes [`check_shape`]); otherwise
/// [`ProtocolError::Unsupported`].
///
/// **How to use.** [`Ctx::new`](super::Ctx::new) calls it after [`check_shape`]; call it
/// directly to refuse a configuration up front. Only test code can step around it, through
/// `Ctx::unvalidated` (feature `unvalidated-params`).
///
/// **How it works.** The paper's theorem fixes a committee of `2T - 1` members (module
/// documentation). Written as `n + 1 == 2t` with checked arithmetic, so it cannot overflow.
pub fn check_analysed_shape(n: usize, t: usize) -> Result<(), ProtocolError> {
    let analysed = n
        .checked_add(1)
        .is_some_and(|m| t.checked_mul(2) == Some(m));
    if analysed {
        return Ok(());
    }
    Err(ProtocolError::Unsupported(format!(
        "(n, T) = ({n}, {t}): the analysis covers only n = 2T - 1"
    )))
}

/// Refuses a parameter set and committee whose security parameters have not been derived.
///
/// **What.** `Ok` if `(level, n, t)` is one of [`VALIDATED_SHAPES`]; otherwise
/// [`ProtocolError::Unsupported`] naming the validated committees.
///
/// **How to use.** [`Ctx::new`](super::Ctx::new) calls it after [`check_shape`] and
/// [`check_analysed_shape`]; call it directly to refuse a configuration up front. Only test code
/// can step around it, through `Ctx::unvalidated` (feature `unvalidated-params`).
///
/// **How it works.** A lookup in [`VALIDATED_SHAPES`]. It guards against running a level or a
/// committee silently with parameters derived for another one.
pub fn check_validated(level: Level, n: usize, t: usize) -> Result<(), ProtocolError> {
    if VALIDATED_SHAPES.contains(&(level, n, t)) {
        return Ok(());
    }
    Err(ProtocolError::Unsupported(format!(
        "{} with (n, T) = ({n}, {t}): the security parameters are derived only for (level, n, T) in {VALIDATED_SHAPES:?}",
        level.name()
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_shape_rule_accepts_exactly_the_honest_majority_committees() {
        for (n, t) in [(3, 2), (4, 2), (5, 3), (7, 4), (255, 128), (255, 2)] {
            assert_eq!(check_shape(n, t), Ok(()), "({n},{t})");
        }
        for (n, t) in [
            (1, 1),
            (3, 1),
            (3, 3),
            (4, 3),
            (5, 5),
            (6, 4),
            (5, 0),
            (2, 2),
        ] {
            let refused = check_shape(n, t);
            assert!(
                matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("need T >= 2 and n >= 2T - 1")),
                "({n},{t}): {refused:?}"
            );
        }
        let refused = check_shape(256, 3);
        assert!(
            matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("GF(2^8)")),
            "{refused:?}"
        );
    }

    #[test]
    fn the_shape_rule_does_not_overflow() {
        // 2t - 1 wraps to 1 for this t; the rule must still refuse it
        let t = usize::MAX / 2 + 1;
        let refused = check_shape(255, t);
        assert!(
            matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("need T >= 2")),
            "{refused:?}"
        );
        assert!(check_shape(255, 129).is_err() && check_shape(255, 128).is_ok());
    }

    #[test]
    fn the_analysed_shape_does_not_overflow() {
        assert!(check_analysed_shape(255, usize::MAX / 2 + 1).is_err());
        assert!(check_analysed_shape(usize::MAX, usize::MAX / 2 + 1).is_err());
    }

    #[test]
    fn only_n_equal_to_2t_minus_1_is_analysed() {
        for (n, t) in [(3, 2), (5, 3), (9, 5), (19, 10), (255, 128)] {
            assert_eq!(check_analysed_shape(n, t), Ok(()), "({n},{t})");
        }
        for (n, t) in [(4, 2), (6, 3), (7, 3), (255, 2), (5, 2)] {
            let refused = check_analysed_shape(n, t);
            assert!(
                matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("only n = 2T - 1")),
                "({n},{t}): {refused:?}"
            );
        }
    }

    #[test]
    fn only_the_derived_committees_are_validated() {
        for (n, t) in [(3, 2), (5, 3), (9, 5), (19, 10)] {
            assert_eq!(check_validated(Level::MlDsa65, n, t), Ok(()), "({n},{t})");
            for level in [Level::MlDsa44, Level::MlDsa87] {
                let refused = check_validated(level, n, t);
                assert!(
                    matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("derived only for")),
                    "{level:?} ({n},{t})"
                );
            }
        }
        for (n, t) in [(7, 4), (5, 2), (6, 3), (4, 2), (11, 6)] {
            let refused = check_validated(Level::MlDsa65, n, t);
            assert!(
                matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("derived only for")),
                "({n},{t}): {refused:?}"
            );
        }
    }

    #[test]
    fn the_levels_are_told_apart() {
        use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};
        assert_eq!(Level::of::<MlDsa44>(), Ok(Level::MlDsa44));
        assert_eq!(Level::of::<MlDsa65>(), Ok(Level::MlDsa65));
        assert_eq!(Level::of::<MlDsa87>(), Ok(Level::MlDsa87));
        assert_eq!(Level::MlDsa65.name(), "ML-DSA-65");
    }

    #[test]
    fn contexts_refuse_committees_that_are_not_validated() {
        let net = crate::transport::InProcessNetwork::new(7);
        let end = net.endpoint(1);
        let refused = crate::protocol::Ctx::new(&end, 4, Level::MlDsa65).map(|_| ());
        assert!(
            matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("derived only for")),
            "{refused:?}"
        );
        assert!(crate::protocol::Ctx::unvalidated(&end, 4).is_ok());
        assert!(
            crate::protocol::Ctx::unvalidated(&end, 5).is_err(),
            "the shape rule holds without validation"
        );
        // n > 2T - 1: refused by Ctx::new, admitted by the test-only override
        let refused = crate::protocol::Ctx::new(&end, 3, Level::MlDsa65).map(|_| ());
        assert!(
            matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("only n = 2T - 1")),
            "{refused:?}"
        );
        assert!(crate::protocol::Ctx::unvalidated(&end, 3).is_ok());
        for (n, t) in [(3, 2), (5, 3), (9, 5), (19, 10)] {
            let net = crate::transport::InProcessNetwork::new(n);
            let end = net.endpoint(1);
            assert!(
                crate::protocol::Ctx::new(&end, t, Level::MlDsa65).is_ok(),
                "({n},{t})"
            );
            let refused = crate::protocol::Ctx::new(&end, t, Level::MlDsa87).map(|_| ());
            assert!(
                matches!(&refused, Err(ProtocolError::Unsupported(why)) if why.contains("ML-DSA-87")),
                "{refused:?}"
            );
        }
    }

    #[test]
    fn a_context_refuses_a_step_at_another_level() {
        use talus_core::level::{MlDsa44, MlDsa65};
        let net = crate::transport::InProcessNetwork::new(5);
        let end = net.endpoint(1);
        let ctx = crate::protocol::Ctx::new(&end, 3, Level::MlDsa65).expect("context");
        assert_eq!(ctx.require_level::<MlDsa65>(), Ok(()));
        assert!(matches!(
            ctx.require_level::<MlDsa44>(),
            Err(ProtocolError::Unsupported(_))
        ));
        let any_level = crate::protocol::Ctx::unvalidated(&end, 3).expect("context");
        assert_eq!(any_level.require_level::<MlDsa44>(), Ok(()));
    }
}

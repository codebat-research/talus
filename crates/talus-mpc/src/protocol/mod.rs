//! The networked protocol, one module per protocol step.
//!
//! **What.** Each module implements one step of the protocol for one party: it computes this
//! party's share of the step's output and exchanges messages with the other parties through a
//! [`Transport`]. The steps and where each one sits in the protocol are listed in
//! `docs/ARCHITECTURE.md`:
//!
//! * [`decompose`]: exact FIPS 204 `Decompose` of the masked opening on bit shares;
//! * [`clearance`]: the per-coordinate clearance bit and the aggregate accept bit;
//! * [`bank`]: generation of verified Beaver triples and daBits (preprocessing material);
//! * [`allocator`]: one-use allocation of that material to the steps that consume it, the
//!   sizing of the main bank and the refill rule;
//! * [`nonce`]: dealing of the members' nonce contributions and their range check;
//! * [`masks`]: the full-field masks `R` (random F_q bits, in-range selection);
//! * [`masked_opening`]: `W = A y` on shares and the masked opening of `B' = W + R`;
//! * [`bridge`]: the bits of `w1` from F_q shares to GF(2^8) shares, through daBits;
//! * [`entry`]: the Round-1 row of `w1` bits, its leaf and the commitment echo;
//! * [`online`]: the online rounds (round 1: request, preflight, ledger, reveal,
//!   reconstruction of `w1`; round 2: challenge, partial responses, aggregation into a FIPS 204
//!   signature; the repeat request refused by the ledger).
//!
//! [`committee`] holds the rule on the committee shape that every context enforces.
//!
//! They are built from three helpers: [`checked_open`] (checked opening of F_q shares and Beaver
//! products), [`lanes`] (a lane-wise arithmetic circuit over F_q shares) and [`bits`] (bit
//! arithmetic on such circuits).
//!
//! **How to use.** Build a [`Ctx`] from this party's transport endpoint and the threshold, then
//! call the step functions in protocol order. Every party of the committee runs the same calls
//! with the same public inputs and its own shares. Tests that inject faults build the context
//! with `Ctx::with_faults` (only with the `fault-injection` feature).
//!
//! **How it works.** A protocol function never names a network type: it serialises its messages
//! itself and hands bytes to the [`Transport`]. Round numbers are chosen by the caller, so a
//! step can be placed anywhere in a larger run. Faults are injected only through the
//! `FaultInjector` (`crate::testing`) held by the context; without the
//! `fault-injection` feature the context has no injector and the hooks compile to nothing.

pub mod allocator;
pub mod bank;
pub mod bits;
pub mod bridge;
pub mod checked_open;
pub mod clearance;
pub mod committee;
pub mod decompose;
pub mod entry;
pub mod lanes;
pub mod masked_opening;
pub mod masks;
pub mod nonce;
pub mod online;

use crate::transport::{Round, Transport, TransportError};
use talus_core::sharing::PartyId;

#[cfg(any(test, feature = "fault-injection"))]
use crate::testing::{FaultInjector, NoFaults};

/// Why a protocol step failed. Every error aborts the step; none of them identifies a
/// misbehaving party by itself.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProtocolError {
    /// The transport failed (timeout, closed link, unknown peer).
    Transport(TransportError),
    /// The payload of `round` from party `from` does not have the expected layout or length.
    Malformed { round: Round, from: PartyId },
    /// A checked opening found shares that do not lie on one polynomial of the threshold's
    /// degree; `reason` is the opening's own error.
    InconsistentOpening { round: Round, reason: String },
    /// An opened value that must be a bit is not one.
    NotABit { round: Round },
    /// The circuit needs more Beaver triples than were allocated to it.
    TriplesExhausted { needed: usize, available: usize },
    /// The circuit finished without using every allocated triple (the allocation and the
    /// circuit disagree).
    TriplesLeft { used: usize, allocated: usize },
    /// An input has the wrong shape (lane count, word width, bound).
    Shape(String),
    /// A parameter this step does not support (threshold, committee, parameter set).
    Unsupported(String),
    /// A check of the step rejected what other parties sent (a claim, a chunk, a vote, an
    /// opening of generated material); the text names the check and where it failed.
    CheckFailed(String),
    /// The caller's source of preprocessing material refused a request (exhausted, replayed or
    /// wrongly bound slice); the text is the source's own.
    TriplesUnavailable(String),
}

impl std::fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Transport(e) => write!(f, "transport: {e}"),
            Self::Malformed { round, from } => {
                write!(f, "malformed payload in round {round} from party {from}")
            }
            Self::InconsistentOpening { round, reason } => {
                write!(f, "checked opening failed at round {round}: {reason}")
            }
            Self::NotABit { round } => write!(f, "value opened in round {round} is not a bit"),
            Self::TriplesExhausted { needed, available } => {
                write!(
                    f,
                    "triple slice exhausted ({needed} needed, {available} allocated)"
                )
            }
            Self::TriplesLeft { used, allocated } => {
                write!(
                    f,
                    "triple slice not exactly consumed ({used} used of {allocated})"
                )
            }
            Self::Shape(what) => write!(f, "shape: {what}"),
            Self::Unsupported(what) => write!(f, "unsupported: {what}"),
            Self::CheckFailed(why) => write!(f, "{why}"),
            Self::TriplesUnavailable(why) => write!(f, "{why}"),
        }
    }
}

impl std::error::Error for ProtocolError {}

impl From<TransportError> for ProtocolError {
    fn from(e: TransportError) -> Self {
        Self::Transport(e)
    }
}

/// The injector of a context built without [`Ctx::with_faults`].
#[cfg(any(test, feature = "fault-injection"))]
static NO_FAULTS: NoFaults = NoFaults;

/// What a protocol step needs from its surroundings: this party's transport endpoint, the
/// threshold, and (only with the `fault-injection` feature) the fault injector.
///
/// **How to use.** `Ctx::new(&endpoint, threshold, level)` once per party and run; the context
/// is `Copy`, so pass it by value. The committee is this party plus `endpoint.peers()`; its
/// size is not fixed anywhere in the protocol code. Building the context is the single gate on
/// the committee: no step runs for a committee that fails the shape rule
/// ([`committee::check_shape`]), that the analysis does not cover
/// ([`committee::check_analysed_shape`]: `n = 2T - 1`) or whose parameters are not derived at
/// `level` ([`committee::check_validated`]); the steps that depend on the parameter set refuse
/// any other ([`Ctx::require_level`]).
///
/// **How it works.** Sharings have degree `threshold - 1`, so `threshold` shares determine a
/// value and every further share is checked against it at a checked opening; the shape rule
/// `n >= 2T - 1` guarantees at least `T - 1` further shares.
pub struct Ctx<'a, T> {
    net: &'a T,
    threshold: usize,
    /// The parameter set the committee is validated for; `None` only for the test-only
    /// constructors, which validate no level.
    level: Option<committee::Level>,
    #[cfg(any(test, feature = "fault-injection"))]
    faults: &'a (dyn FaultInjector + Sync),
}

impl<T> Clone for Ctx<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Ctx<'_, T> {}

impl<'a, T: Transport> Ctx<'a, T> {
    /// The context of the party behind `net` for sharings with `threshold`, at the parameter
    /// set `level`. Fails with [`ProtocolError::Unsupported`] unless the committee of
    /// `n = net.peers().len() + 1` parties passes [`committee::check_shape`] (`T >= 2`,
    /// `n >= 2T - 1`, `n <= 255`), [`committee::check_analysed_shape`] (`n = 2T - 1`) and
    /// [`committee::check_validated`] (its security parameters are derived at `level`).
    pub fn new(
        net: &'a T,
        threshold: usize,
        level: committee::Level,
    ) -> Result<Self, ProtocolError> {
        let n = net.peers().len() + 1;
        committee::check_shape(n, threshold)?;
        committee::check_analysed_shape(n, threshold)?;
        committee::check_validated(level, n, threshold)?;
        let mut ctx = Self::unchecked(net, threshold);
        ctx.level = Some(level);
        Ok(ctx)
    }

    /// TEST-ONLY: the context of [`Ctx::new`] without the checks that the analysis covers the
    /// committee (`n = 2T - 1`) and that its security parameters are derived, for any level.
    /// The shape rule still holds. A run says nothing about the security of that committee:
    /// use it to test function, never to sign. Exists only in this crate's unit tests and with
    /// the feature `unvalidated-params`, which no production build enables.
    #[cfg(any(test, feature = "unvalidated-params"))]
    pub fn unvalidated(net: &'a T, threshold: usize) -> Result<Self, ProtocolError> {
        let n = net.peers().len() + 1;
        committee::check_shape(n, threshold)?;
        Ok(Self::unchecked(net, threshold))
    }

    /// A context for any `threshold`, without the shape check: for unit tests that show that a
    /// step's own refusal still works behind the gate of [`Ctx::new`]. Test builds of this
    /// crate only.
    #[cfg(test)]
    pub(crate) fn any_shape(net: &'a T, threshold: usize) -> Self {
        Self::unchecked(net, threshold)
    }

    fn unchecked(net: &'a T, threshold: usize) -> Self {
        Self {
            net,
            threshold,
            level: None,
            #[cfg(any(test, feature = "fault-injection"))]
            faults: &NO_FAULTS,
        }
    }

    /// The same context with `faults` as its fault injector. Test builds only.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn with_faults(mut self, faults: &'a (dyn FaultInjector + Sync)) -> Self {
        self.faults = faults;
        self
    }

    /// This party's transport endpoint.
    pub fn net(&self) -> &'a T {
        self.net
    }

    /// The number of shares that determine a shared value.
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// The parameter set the context was validated for (`None` for a test-only context).
    pub fn level(&self) -> Option<committee::Level> {
        self.level
    }

    /// Refuses a step at the parameter set `L` unless it is the context's.
    ///
    /// **What.** `Ok` if the context was built by [`Ctx::new`] for the level of `L`, or by a
    /// test-only constructor (which validates no level); otherwise
    /// [`ProtocolError::Unsupported`].
    ///
    /// **How to use.** Every step that is generic over the parameter set calls it before it
    /// sends anything (the entry, online rounds 1 and 2). It is validation only.
    ///
    /// **How it works.** Compares [`committee::Level::of`] for `L` with the context's level.
    pub fn require_level<L: talus_core::level::MlDsaLevel>(&self) -> Result<(), ProtocolError> {
        let Some(level) = self.level else {
            return Ok(());
        };
        let wanted = committee::Level::of::<L>()?;
        if wanted != level {
            return Err(ProtocolError::Unsupported(format!(
                "a {} step in a context validated for {}",
                wanted.name(),
                level.name()
            )));
        }
        Ok(())
    }

    /// This party's id.
    pub fn my_id(&self) -> PartyId {
        self.net.my_id()
    }

    /// The number of parties in the committee, this party included.
    pub fn committee_size(&self) -> usize {
        self.net.peers().len() + 1
    }

    /// The committee's ids, this party's included, in ascending order.
    pub fn committee(&self) -> Vec<PartyId> {
        let mut ids = self.net.peers().to_vec();
        ids.push(self.my_id());
        ids.sort_unstable();
        ids
    }
}

pub use committee::MIN_THRESHOLD;

/// Refuses a committee whose checked openings could not detect a wrong share.
///
/// **What.** Fails with [`ProtocolError::Unsupported`] unless `T >= MIN_THRESHOLD` and
/// `n >= 2T - 1`, where `n` is the committee size and `T` the threshold of `ctx`.
///
/// **How to use.** A step whose soundness rests on checked openings
/// ([`checked_open::open_checked`]) calls it before it sends anything. Every context built by
/// [`Ctx::new`] already passes it; the step's own call keeps the step safe on its own. It is
/// validation only: it changes no arithmetic and no message.
///
/// **How it works.** A checked opening interpolates from `T` shares and checks the other
/// `n - T` against the result. A share off the polynomial (or a sharing of too high a degree)
/// is detected only if `n - T >= T - 1`, i.e. `n >= 2T - 1`, which is also the honest-majority
/// setting of the paper. `protocol::bank` applies the same rule in its own check.
pub fn require_checked_openings<T: Transport>(ctx: Ctx<'_, T>) -> Result<(), ProtocolError> {
    let n = ctx.committee_size();
    let t = ctx.threshold();
    // n >= 2t - 1, written without the subtraction, which would wrap for a huge t
    if t < MIN_THRESHOLD || t > n.div_ceil(2) {
        return Err(ProtocolError::Unsupported(format!(
            "(n, T) = ({n}, {t}): need T >= {MIN_THRESHOLD} and n >= 2T - 1"
        )));
    }
    Ok(())
}

/// Offer `$var` to the context's fault injector at `FaultPoint::$point` as
/// `FaultTarget::$shape` (or, in the second form, the struct variant `FaultTarget::$shape`
/// with the given fields). Without the `fault-injection` feature this only evaluates the
/// borrows, so the call site compiles the same way in both builds.
macro_rules! tamper {
    ($ctx:expr, $point:ident, $shape:ident, $var:ident) => {{
        #[cfg(any(test, feature = "fault-injection"))]
        $ctx.faults.tamper(
            $crate::testing::FaultPoint::$point,
            $ctx.my_id(),
            $crate::testing::FaultTarget::$shape(&mut $var),
        );
        #[cfg(not(any(test, feature = "fault-injection")))]
        let _ = (&$ctx, &mut $var);
    }};
    ($ctx:expr, $point:ident, $shape:ident { $($field:ident : $value:expr),* $(,)? }) => {{
        #[cfg(any(test, feature = "fault-injection"))]
        $ctx.faults.tamper(
            $crate::testing::FaultPoint::$point,
            $ctx.my_id(),
            $crate::testing::FaultTarget::$shape { $($field: $value),* },
        );
        #[cfg(not(any(test, feature = "fault-injection")))]
        let _ = (&$ctx, $($value),*);
    }};
}
pub(crate) use tamper;

/// Whether the context's fault injector forces the rarely taken branch at `FaultPoint::$point`
/// for this party (a branch fixture, `FaultInjector::force_branch`). Always `false` without the
/// `fault-injection` feature.
macro_rules! branch_forced {
    ($ctx:expr, $point:ident) => {{
        #[cfg(any(test, feature = "fault-injection"))]
        let forced = $ctx
            .faults
            .force_branch($crate::testing::FaultPoint::$point, $ctx.my_id());
        #[cfg(not(any(test, feature = "fault-injection")))]
        let forced = {
            let _ = &$ctx;
            false
        };
        forced
    }};
}
pub(crate) use branch_forced;

#[cfg(test)]
pub(crate) mod test_support;

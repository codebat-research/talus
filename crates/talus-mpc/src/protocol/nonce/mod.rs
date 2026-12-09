//! Nonce generation and its range check (paper: protocol, nonce generation; preprocessing,
//! the range check of the nonce contributions).
//!
//! **What.** Every member of the committee contributes a share of the signing nonce `y`:
//! `deal_contribution` samples nothing itself; it Shamir-shares this member's contribution
//! (from `sample_contribution`) with every member and returns this member's share of the
//! pooled nonce (the sum of all contributions) together with the shares received from each
//! dealer. `range_check` then checks, before the nonce is used, that every dealer's
//! contribution lies in its range `[-(b - 1), b]` on the checked coefficients: each dealer deals
//! the bits of `sigma = g + b - 1`, the committee checks that they are bits, that they
//! recompose to the dealt contribution, and that `sigma <= 2b - 1`.
//!
//! **How to use.** Every member calls, in this order and with the same public inputs:
//! 1. [`NonceParams::for_level`] for the parameter set and committee size;
//! 2. `sample_contribution` with its private generator;
//! 3. `deal_contribution` with its [`Ctx`], the same generator, the contribution and the
//!    round of the dealing ([`NonceRounds`]);
//! 4. `range_check` with every coefficient as a lane (`check_lanes(L N, L N)`), the dealt
//!    nonce, a fresh private generator for the bit sharings, a [`TripleSource`] that hands out
//!    verified F_q Beaver triples (sizes: [`range_check_triples`]) and the rounds.
//!
//! The pooled share may be used only in the form `range_check` returns with
//! [`Verdict::Accept`], a [`CheckedNonce`]; `range_check` refuses lanes that do not cover
//! every coefficient exactly once, since a check on part of the coefficients proves nothing
//! about the others. A [`Verdict::Reject`] names the check that failed; a `ProtocolError` is a
//! failure of the run (transport, malformed message, missing triples, lanes that are not full
//! coverage).
//!
//! **How it works.** The contribution is shared with a random polynomial of degree `T - 1`
//! per coefficient (`dealing.rs`). The range check (`range_check.rs`) runs on `n` words per
//! checked coefficient, one per dealer. Each dealer shares the `w` bits of its `sigma` over
//! F_q, `w` the bit length of `2b - 1` ([`NonceParams::sigma_width`]). One batch of Beaver
//! products gives `beta (beta - 1)` for every bit; those residues and the link residues
//! `(g + b - 1) - sum 2^i beta_i` are opened exactly (one checked opening) and must all be
//! zero. Opening them reveals nothing for an honest dealer (they are zero). The comparison
//! `sigma > 2b - 1` against the public constant runs as a prefix product of bit equalities
//! (`w - 2` Beaver rounds); only the comparison flag of each word is opened. The protocol
//! code contains no fault branches: the contribution, its shares and the dealt bits are
//! offered to the context's `FaultInjector` (`FaultPoint::{NonceContribution, NonceShares,
//! NonceBits}`), and every checked opening offers its shares at
//! `FaultPoint::ConversionOpening` (`checked_open`).

mod dealing;
pub mod params;
mod range_check;

pub use dealing::DealtNonce;
pub use params::{check_lanes, range_check_triples, NonceParams, NonceRounds};
pub use range_check::{CheckedNonce, RangeCheckInput, Rejection, TripleSource, Verdict};
// The steps that take the caller's random generator: public only in a test build (see
// `test_pub!` in the crate root); a production caller runs them through
// `preprocessing::MemberSteps`, which draws from the operating system.
#[cfg(any(test, feature = "test-deterministic"))]
pub use dealing::{deal_contribution, sample_contribution};
#[cfg(not(any(test, feature = "test-deterministic")))]
pub(crate) use dealing::{deal_contribution, sample_contribution};
#[cfg(any(test, feature = "test-deterministic"))]
pub use range_check::range_check;
#[cfg(not(any(test, feature = "test-deterministic")))]
pub(crate) use range_check::range_check;
#[cfg(any(test, feature = "fault-injection", feature = "unvalidated-params"))]
pub use range_check::range_check_partial;

use super::{require_checked_openings, Ctx, ProtocolError};
use crate::transport::Transport;
use talus_core::sharing::PartyId;

/// The committee in ascending id order, after checking that the ids are `1..=n` (the
/// evaluation point of party `i`'s share is `i`, and the words of the range check are indexed
/// by dealer `i - 1`) and that `T >= 2` and `n >= 2T - 1` ([`require_checked_openings`]: the
/// residue and flag openings detect a wrong share only then).
fn committee<T: Transport>(ctx: Ctx<'_, T>) -> Result<Vec<PartyId>, ProtocolError> {
    require_checked_openings(ctx)?;
    let n = ctx.committee_size();
    let mut ids: Vec<PartyId> = ctx.net().peers().to_vec();
    ids.push(ctx.my_id());
    ids.sort_unstable();
    let expected: Vec<PartyId> = (1..=n as PartyId).collect();
    if ids != expected {
        return Err(ProtocolError::Unsupported(format!(
            "committee ids {ids:?} (need 1..={n})"
        )));
    }
    Ok(ids)
}

/// The peers of this party in ascending id order (the order of the sends).
fn sorted_peers<T: Transport>(ctx: Ctx<'_, T>) -> Vec<PartyId> {
    let mut peers = ctx.net().peers().to_vec();
    peers.sort_unstable();
    peers
}

#[cfg(test)]
mod tests;

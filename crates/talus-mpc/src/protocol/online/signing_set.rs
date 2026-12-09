//! The signing set of an online round: the check every online step applies to it.
//!
//! **What.** [`check`] refuses a signing set `S` that the online rounds cannot use: one with a
//! zero id, a repeated id or ids out of ascending order, a size other than `T`, a member
//! outside the committee, or (where a coordinator is given) one without the coordinator.
//!
//! **How to use.** Every online step calls it before it sends anything, with the signing set
//! of its input, the committee's ids, the threshold `T` and the coordinator, if the step has
//! one. It fails with [`ProtocolError::Unsupported`]; it changes no message and no result for
//! an accepted set.
//!
//! **How it works.** The shares of the key and of the nonce lie on polynomials of degree
//! `T - 1` over the committee's ids, so `S` needs at least `T` distinct committee members for
//! the Lagrange combination at 0 to give the secret value. It has exactly `T`: the paper's
//! signing quorum, the one its analysis and the measured runs use (a larger `S` is not
//! analysed, and the durable ledger bounds a quorum by `T`). A zero id would be the evaluation
//! point of the secret itself. Requiring ascending order rules out repeated ids and gives every
//! member the same encoding of `S` (it is part of the signing request and of the ledger's
//! binding).

use talus_core::sharing::PartyId;

use super::super::ProtocolError;

/// Refuses a signing set that is not an ascending set of exactly `threshold` nonzero members
/// of `committee` containing `coordinator` (if given); see the module documentation.
pub fn check(
    signing_set: &[PartyId],
    committee: &[PartyId],
    threshold: usize,
    coordinator: Option<PartyId>,
) -> Result<(), ProtocolError> {
    let nonzero = !signing_set.contains(&0);
    let ascending = signing_set.windows(2).all(|w| w[0] < w[1]);
    let members = signing_set.iter().all(|j| committee.contains(j));
    let quorum_size = signing_set.len() == threshold;
    let has_coordinator = coordinator.is_none_or(|c| signing_set.contains(&c));
    if nonzero && ascending && members && quorum_size && has_coordinator {
        return Ok(());
    }
    let coordinator_text = match coordinator {
        Some(c) => format!(" with coordinator {c}"),
        None => String::new(),
    };
    let coordinator_rule = if coordinator.is_some() {
        " including the coordinator"
    } else {
        ""
    };
    Err(ProtocolError::Unsupported(format!(
        "signing set {signing_set:?}{coordinator_text}: need exactly T = {threshold} ascending committee members{coordinator_rule}"
    )))
}

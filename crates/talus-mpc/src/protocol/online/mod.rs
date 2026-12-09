//! The online rounds of signing (paper: protocol, online signing).
//!
//! **What.** [`round1`]: the signing request, the preflight, the one-use ledger, the reveal of
//! the committed rows and the reconstruction of `w1`. [`round2`]: the challenge, the partial
//! responses and, at the coordinator, their [`aggregate`] into a FIPS 204 signature.
//! [`repeat`]: a second request for a consumed entry, which the ledger refuses.
//! [`signing_set`]: the check of the signing set that every online step applies.
//!
//! **How to use.** At every member of the committee, after the entry
//! (`super::entry::commit_entry`): [`round1::run`], then [`round2::run`] with round 1's outcome,
//! then [`repeat::run`] where the run checks the one-use rule; see their documentation.
//!
//! **How it works.** The messages of the rounds and their encoding are in `messages.rs`, the
//! acceptance rules for reveals in `reveal.rs`, each round in the module of its name.

pub mod aggregate;
mod messages;
pub mod repeat;
mod reveal;
pub mod round1;
pub mod round2;
pub mod signing_set;

pub use aggregate::{AggregateInput, AggregateOutcome};
pub use messages::{PartialResponse, RowReveal, SigningRequest, MU_BYTES};
pub use repeat::{RepeatInput, RepeatLedger, RepeatOutcome, RepeatRounds};
pub use reveal::RevealReject;
pub use round1::{
    message_digest, EntryLedger, Round1Input, Round1Outcome, Round1Result, Round1Rounds,
};
pub use round2::{Round2Input, Round2Outcome, Round2Result, Round2Rounds};

#[cfg(test)]
mod tests;

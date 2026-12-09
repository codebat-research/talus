//! The repeat request: a second signing request for an entry that round 1 has consumed is
//! refused by the one-use ledger, before any reveal or response (paper: protocol, one use of
//! each preprocessed nonce).
//!
//! **What.** [`run`] has the coordinator send a new request (another message) for the same
//! session id to the signing set, and every member of the set offer it to its one-use ledger.
//! A member reports [`RepeatOutcome::RefusedReplay`] when the ledger refuses the entry as
//! already consumed, and [`RepeatOutcome::Unexpected`] for any other answer.
//!
//! **How to use.** After round 2 (or after a preflight rejection, once the caller has consumed
//! the entry itself), every member of the committee calls [`run`] with the entry's session id,
//! the signing set bound to it, the coordinator, the message of the new request, the round and
//! its [`RepeatLedger`]. Members outside the signing set take no part. It fails with
//! [`ProtocolError::Unsupported`] if the signing set does not pass [`super::signing_set::check`]
//! against the committee of `ctx` (checked at every party before anything is sent), with
//! [`ProtocolError::Malformed`] if the request does not decode, or on a transport failure.
//!
//! **How it works.** The request has the layout of the round-1 request ([`SigningRequest`]).
//! The ledger decides from the session id alone, so the new message makes no difference: an
//! entry can be revealed, and its nonce used in a response, at most once. Nothing else happens
//! in this step; no row and no response is sent.

use talus_core::sharing::PartyId;

use super::super::{Ctx, ProtocolError};
use super::messages::SigningRequest;
use super::signing_set;
use crate::nonce_ledger::{LedgerReject, Sid};
use crate::transport::{Round, Transport};

/// The rounds of the repeat request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepeatRounds {
    /// The coordinator sends the repeat request.
    pub request: Round,
}

impl RepeatRounds {
    /// The rounds of the networked signing run (the harness's round number).
    pub const NETWORKED_RUN: RepeatRounds = RepeatRounds {
        request: 5_000_000_030,
    };
}

/// The inputs of the repeat request at one member.
pub struct RepeatInput<'a> {
    /// The session id of the consumed entry.
    pub sid: Sid,
    /// The signing set bound to the entry, in ascending id order.
    pub signing_set: &'a [PartyId],
    /// The coordinator, a member of the signing set.
    pub coordinator: PartyId,
    /// The message of the repeat request.
    pub message: &'a [u8],
    /// The rounds.
    pub rounds: RepeatRounds,
}

/// A member's one-use ledger, as the repeat request sees it.
pub trait RepeatLedger {
    /// Offers the entry `sid`, bound to the signing set `bound`, for a request naming
    /// `request_quorum`. `Err(LedgerReject::Replay)` means the entry was consumed before.
    fn consume_again(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        request_quorum: &[PartyId],
    ) -> Result<(), LedgerReject>;
}

/// How the repeat request ended at one member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RepeatOutcome {
    /// The member is not in the signing set and took no part.
    NotInSigningSet,
    /// The ledger refused the entry as consumed.
    RefusedReplay,
    /// The ledger answered otherwise (its answer, as text).
    Unexpected(String),
}

impl std::fmt::Display for RepeatOutcome {
    /// The networked run's text.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotInSigningSet => write!(f, "n/a"),
            Self::RefusedReplay => write!(f, "REFUSED-REPLAY"),
            Self::Unexpected(answer) => write!(f, "UNEXPECTED-{answer}"),
        }
    }
}

/// Runs the repeat request at this member (see the module documentation).
pub async fn run<T: Transport, G: RepeatLedger + ?Sized>(
    ctx: Ctx<'_, T>,
    input: &RepeatInput<'_>,
    ledger: &mut G,
) -> Result<RepeatOutcome, ProtocolError> {
    signing_set::check(
        input.signing_set,
        &ctx.committee(),
        ctx.threshold(),
        Some(input.coordinator),
    )?;
    let me = ctx.my_id();
    let request = SigningRequest {
        sid: input.sid,
        quorum: input.signing_set.to_vec(),
        message: input.message.to_vec(),
    };
    if me == input.coordinator {
        send_request(ctx, input, &request).await?;
    }
    if !input.signing_set.contains(&me) {
        return Ok(RepeatOutcome::NotInSigningSet);
    }
    let received = if me == input.coordinator {
        request
    } else {
        receive_request(ctx, input).await?
    };
    let answer = ledger.consume_again(&received.sid, input.signing_set, &received.quorum);
    let outcome = match answer {
        Err(LedgerReject::Replay) => RepeatOutcome::RefusedReplay,
        other => RepeatOutcome::Unexpected(format!("{other:?}")),
    };
    Ok(outcome)
}

/// The coordinator sends the request to the other members of `S`.
async fn send_request<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &RepeatInput<'_>,
    request: &SigningRequest,
) -> Result<(), ProtocolError> {
    let me = ctx.my_id();
    let payload = request.encode();
    for &j in input.signing_set.iter().filter(|&&j| j != me) {
        ctx.net()
            .send_to(input.rounds.request, j, payload.clone())
            .await?;
    }
    Ok(())
}

/// The request from the coordinator.
async fn receive_request<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &RepeatInput<'_>,
) -> Result<SigningRequest, ProtocolError> {
    let round = input.rounds.request;
    let from = input.coordinator;
    let mut received = ctx.net().recv_round(round, &[from]).await?;
    let payload = received
        .remove(&from)
        .ok_or(ProtocolError::Malformed { round, from })?;
    SigningRequest::decode(&payload).ok_or(ProtocolError::Malformed { round, from })
}

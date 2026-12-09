//! Online round 2: the challenge, the partial responses and their aggregation at the
//! coordinator (paper: protocol, online round 2).
//!
//! **What.** [`run`] runs round 2 of one entry at one member. A member whose round 1 accepted
//! computes the challenge `c~ = H(mu, w1)` and its partial response `z_i = y_i + c s1_i` and
//! sends it to the coordinator; the coordinator combines the responses of the whole signing set
//! `S` into the signature ([`super::aggregate`]).
//!
//! **How to use.** After [`super::round1::run`], every member of the committee calls [`run`]
//! with the outcome of its round 1, the signing set and coordinator of round 1, the message of
//! its own signing call, the public key, its key share, its share of the entry's nonce `y` and
//! the rounds. The result carries the challenge (if this member computed one) and a
//! [`Round2Outcome`]; [`Round2Outcome::report`] gives the outcome text of the networked run.
//! It fails with [`ProtocolError::Unsupported`] if the signing set does not pass
//! [`super::signing_set::check`] against the committee of `ctx` (checked at every party before
//! anything is sent), with [`ProtocolError::Malformed`] if a response does not decode or does not
//! have `L N` coefficients, as [`super::aggregate::aggregate`], or on a transport failure.
//!
//! **How it works.** Only the members of `S` whose preflight passed take part. Each of them
//! except the coordinator sends exactly one message to the coordinator: its response, or `None`
//! when its round 1 did not accept `w1` (so the coordinator never waits for a member that has
//! nothing to send). A member computes `c~` and `z_i` only from a `w1` its own round 1
//! accepted. The coordinator combines only when it holds a response from every member of `S`,
//! its own included; otherwise the attempt ends without a signature. The response is the
//! sum, coefficient by coefficient mod q, of the nonce share and `c s1_i` (`sign.rs:
//! compute_partial_response_mpc`). Faults are injected only through the context's
//! `FaultInjector`: the encoded response a member sends (`FaultPoint::Round2Response`).

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::mldsa::sample_challenge_poly;
use talus_core::sharing::PartyId;
use talus_core::types::{compute_challenge_hash, ThresholdPublicKey};

use super::super::{tamper, Ctx, ProtocolError};
use super::aggregate::{aggregate, AggregateInput, AggregateOutcome};
use super::messages::PartialResponse;
use super::round1::Round1Outcome;
use super::signing_set;
use crate::keygen::MpcSignerState;
use crate::sign::compute_partial_response_mpc;
use crate::transport::{Round, Transport};
use talus_core::params::N;

/// The rounds of online round 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Round2Rounds {
    /// The members send their responses to the coordinator.
    pub responses: Round,
}

impl Round2Rounds {
    /// The rounds of the networked signing run (the harness's round number).
    pub const NETWORKED_RUN: Round2Rounds = Round2Rounds {
        responses: 5_000_000_020,
    };
}

/// The inputs of round 2 at one member.
pub struct Round2Input<'a, L: MlDsaLevel> {
    /// The signing set of round 1, in ascending id order.
    pub signing_set: &'a [PartyId],
    /// The coordinator of round 1, a member of the signing set.
    pub coordinator: PartyId,
    /// The message of this member's own signing call.
    pub message: &'a [u8],
    /// The public key.
    pub public_key: &'a ThresholdPublicKey<L>,
    /// This member's key share (`s1_i`).
    pub key_share: &'a MpcSignerState<L>,
    /// This member's share of the entry's nonce `y`.
    pub nonce_share: &'a L::S1Vec,
    /// The rounds.
    pub rounds: Round2Rounds,
}

/// How round 2 ended at one member.
#[derive(Clone, Debug)]
pub enum Round2Outcome<L: MlDsaLevel> {
    /// The member took no part: it is not in the signing set, or its preflight refused the
    /// request.
    NotRun,
    /// The member had no accepted `w1` and sent `None` (a member), or holds no response of its
    /// own (the coordinator).
    NoResponse,
    /// The member sent its response to the coordinator.
    ResponseSent,
    /// The coordinator has its own response but not one from every member of `S`.
    MissingResponses,
    /// The coordinator combined the responses.
    Aggregated(AggregateOutcome<L>),
}

impl<L: MlDsaLevel> Round2Outcome<L> {
    /// The networked run's outcome text of this round, or `None` where the text of round 1
    /// stands (no part taken, nothing to respond).
    pub fn report(&self) -> Option<String> {
        match self {
            Self::NotRun | Self::NoResponse => None,
            Self::ResponseSent => Some("ROUND2-SENT".into()),
            Self::MissingResponses => Some("ROUND2-MISSING-RESPONSES".into()),
            Self::Aggregated(outcome) => Some(outcome.to_string()),
        }
    }
}

/// The result of round 2 at one member.
#[derive(Clone, Debug)]
pub struct Round2Result<L: MlDsaLevel> {
    /// The challenge `c~`, if this member computed it.
    pub challenge: Option<L::CTilde>,
    /// How the round ended.
    pub outcome: Round2Outcome<L>,
}

/// The challenge `c~ = H(mu, w1)` for `message` under `public_key` (FIPS 204, empty context).
pub fn challenge<L: MlDsaLevel>(
    w1: &L::S2Vec,
    message: &[u8],
    public_key: &ThresholdPublicKey<L>,
) -> L::CTilde {
    compute_challenge_hash::<L>(w1, message, public_key)
}

/// This member's partial response `z_i = y_i + c s1_i`, its coefficients in order.
pub fn partial_response<L: MlDsaLevel>(
    key_share: &MpcSignerState<L>,
    nonce_share: &L::S1Vec,
    challenge: &L::CTilde,
) -> Vec<u32> {
    let c = sample_challenge_poly(challenge.as_ref(), L::TAU);
    let z = compute_partial_response_mpc::<L>(key_share, nonce_share, &c);
    (0..L::L).flat_map(|l| z.poly(l).coeffs.to_vec()).collect()
}

/// Runs round 2 at this member (see the module documentation).
pub async fn run<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round2Input<'_, L>,
    round1: &Round1Outcome<L::S2Vec>,
) -> Result<Round2Result<L>, ProtocolError> {
    ctx.require_level::<L>()?;
    signing_set::check(
        input.signing_set,
        &ctx.committee(),
        ctx.threshold(),
        Some(input.coordinator),
    )?;
    if matches!(
        round1,
        Round1Outcome::NotInSigningSet | Round1Outcome::PreflightRejected(_)
    ) {
        return Ok(Round2Result {
            challenge: None,
            outcome: Round2Outcome::NotRun,
        });
    }
    let w1 = match round1 {
        Round1Outcome::Accepted(w1) => Some(w1),
        _ => None,
    };
    let challenge = w1.map(|w1| challenge::<L>(w1, input.message, input.public_key));
    let response = challenge
        .as_ref()
        .map(|c| partial_response::<L>(input.key_share, input.nonce_share, c));
    let outcome = if ctx.my_id() == input.coordinator {
        let accepted = w1.zip(challenge.as_ref());
        collect::<L, T>(ctx, input, response, accepted).await?
    } else {
        send_response(ctx, input, response).await?
    };
    Ok(Round2Result { challenge, outcome })
}

/// A member sends its response (or `None`) to the coordinator.
async fn send_response<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round2Input<'_, L>,
    response: Option<Vec<u32>>,
) -> Result<Round2Outcome<L>, ProtocolError> {
    let sent = response.is_some();
    let mut payload = PartialResponse(response).encode();
    tamper!(ctx, Round2Response, Bytes, payload);
    ctx.net()
        .send_to(input.rounds.responses, input.coordinator, payload)
        .await?;
    let outcome = if sent {
        Round2Outcome::ResponseSent
    } else {
        Round2Outcome::NoResponse
    };
    Ok(outcome)
}

/// The coordinator receives the other members' responses and, if every member of `S`
/// responded, aggregates them. `accepted` is its own `w1` and challenge, if its round 1 accepted.
async fn collect<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round2Input<'_, L>,
    own: Option<Vec<u32>>,
    accepted: Option<(&L::S2Vec, &L::CTilde)>,
) -> Result<Round2Outcome<L>, ProtocolError> {
    let me = ctx.my_id();
    let mut responses: Vec<(PartyId, Vec<u32>)> = own.into_iter().map(|z| (me, z)).collect();
    responses.extend(receive_responses::<L, T>(ctx, input).await?);
    let Some((w1, challenge)) = accepted else {
        return Ok(Round2Outcome::NoResponse);
    };
    if responses.len() != input.signing_set.len() {
        return Ok(Round2Outcome::MissingResponses);
    }
    let committee = ctx.committee();
    let aggregate_input = AggregateInput {
        signing_set: input.signing_set,
        committee: &committee,
        threshold: ctx.threshold(),
        public_key: input.public_key,
        message: input.message,
        w1,
        challenge,
    };
    let outcome = aggregate::<L>(&aggregate_input, &responses)?;
    Ok(Round2Outcome::Aggregated(outcome))
}

/// The responses the other members of `S` sent (members that sent `None` are left out).
async fn receive_responses<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round2Input<'_, L>,
) -> Result<Vec<(PartyId, Vec<u32>)>, ProtocolError> {
    let round = input.rounds.responses;
    let me = ctx.my_id();
    let others: Vec<PartyId> = input
        .signing_set
        .iter()
        .copied()
        .filter(|&j| j != me)
        .collect();
    let received = ctx.net().recv_round(round, &others).await?;
    let mut responses = Vec::new();
    for (from, payload) in received {
        let message =
            PartialResponse::decode(&payload).ok_or(ProtocolError::Malformed { round, from })?;
        let Some(values) = message.0 else { continue };
        if values.len() != L::L * N {
            return Err(ProtocolError::Malformed { round, from });
        }
        responses.push((from, values));
    }
    Ok(responses)
}

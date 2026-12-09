//! Online round 1: the signing request, the preflight, the one-use ledger, the reveal of the
//! committed rows, and the reconstruction of `w1` (paper: protocol, online round 1).
//!
//! **What.** [`run`] runs round 1 of one entry at one member. The coordinator sends the
//! signing request to the signing set `S`. Each member of `S` checks the request against its
//! own view (preflight), consumes the entry in its one-use ledger, reveals its committed row to
//! the other members of `S`, checks every reveal against the committed leaves, and, when all of
//! `S` revealed valid rows, reconstructs and decodes `w1`. Members outside `S` take no part.
//!
//! **How to use.** After [`super::super::entry::commit_entry`], every member of the committee
//! calls [`run`] with the entry, the signing set bound to it, the coordinator (a member of
//! `S`), the message from its own signing call, the encoded public key, the rounds and its
//! [`EntryLedger`]. The result says what happened ([`Round1Outcome`]); only
//! [`Round1Outcome::Accepted`] gives a `w1` from which round 2 may compute the challenge. A
//! [`ProtocolError`] is a failure of the run: a malformed message, a ledger that refuses a fresh
//! entry, an own reveal that fails its own checks, rows that do not verify against the
//! aggregate, or a transport failure.
//!
//! **How it works.** The preflight runs before the ledger and before any row leaves the
//! member, and compares the request's session id, signing set and message with the member's
//! own: a coordinator cannot make a member reveal under another message or set. The ledger
//! consumes the entry before the first reveal, so an entry is revealed at most once. Each
//! reveal is tagged with the session id and the sender's `mu` (`H(H(pk), 0, 0, M)`, FIPS 204
//! with an empty context) and accepted by the rules of `reveal.rs` ([`RevealReject`] lists
//! them). The row positions are interpolated over `S` in GF(2^8) and decoded by
//! `w1_row_decode::decode_reconstructed_w1_bits`, which rejects non-bits and non-canonical
//! coefficients. Faults are injected only through the context's `FaultInjector`: the encoded
//! request at the coordinator (`FaultPoint::SigningRequest`) and the encoded reveal a member
//! sends (`FaultPoint::Round1Reveal`).

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

use super::super::entry::{Entry, HASH_BYTES, ROW_BITS_PER_COORDINATE};
use super::super::{tamper, Ctx, ProtocolError};
use super::messages::{RowReveal, SigningRequest, MU_BYTES};
use super::reveal::{Committed, RevealReject, RevealSet, RevealedRow};
use super::signing_set;
use crate::boolean::{bopen, BitShare};
use crate::nonce_ledger::Sid;
use crate::transport::{Round, Transport};
use crate::w1_row_decode::{decode_reconstructed_w1_bits, W1DecodeError};
use crate::w1_subset_verify::verify_w1_subset;
use talus_core::level::MlDsaLevel;
use talus_core::sharing::PartyId;

/// The bytes FIPS 204 puts between `tr` and the message for an empty context string: the
/// domain byte 0 (pure signing) and the context length 0.
const EMPTY_CONTEXT_PREFIX: [u8; 2] = [0, 0];

/// The rounds of online round 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Round1Rounds {
    /// The coordinator sends the request.
    pub request: Round,
    /// The members of `S` send their reveals.
    pub reveals: Round,
}

impl Round1Rounds {
    /// The rounds of the networked signing run (the harness's round numbers).
    pub const NETWORKED_RUN: Round1Rounds = Round1Rounds {
        request: 5_000_000_010,
        reveals: 5_000_000_011,
    };
}

/// A member's one-use record of consumed entries.
pub trait EntryLedger {
    /// Consumes the entry `sid`, bound to the signing set `bound`, for a request naming
    /// `request_quorum`, with this member's `mu`. An error (the ledger's own text) means the
    /// entry must not be revealed; it ends the round with [`ProtocolError::CheckFailed`].
    fn consume(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        request_quorum: &[PartyId],
        mu: &[u8; MU_BYTES],
    ) -> Result<(), String>;
}

/// The inputs of round 1 at one member.
pub struct Round1Input<'a> {
    /// This member's committed entry.
    pub entry: &'a Entry,
    /// The signing set bound to the entry, in ascending id order.
    pub signing_set: &'a [PartyId],
    /// The coordinator, a member of the signing set.
    pub coordinator: PartyId,
    /// The message of this member's own signing call.
    pub message: &'a [u8],
    /// The encoded public key.
    pub public_key: &'a [u8],
    /// The rounds.
    pub rounds: Round1Rounds,
}

/// How round 1 ended at one member.
#[derive(Clone, Debug, PartialEq)]
pub enum Round1Outcome<W> {
    /// The member is not in the signing set and took no part.
    NotInSigningSet,
    /// The preflight refused the request (`sid`, `quorum` or `message`); nothing was consumed
    /// or sent.
    PreflightRejected(&'static str),
    /// A reveal did not open its sender's leaf; the session ended.
    LeafAbort {
        /// The sender of the first mismatching reveal.
        sender: PartyId,
        /// The rejection.
        reason: RevealReject,
        /// Every rejected reveal.
        rejected: Vec<(PartyId, RevealReject)>,
    },
    /// Some member of the signing set has no accepted reveal.
    MissingReveal {
        /// The members without an accepted reveal.
        missing: Vec<PartyId>,
        /// Every rejected reveal.
        rejected: Vec<(PartyId, RevealReject)>,
    },
    /// The reconstructed row did not decode to a `w1`.
    DecoderRejected(W1DecodeError),
    /// `w1`, from which round 2 may compute the challenge.
    Accepted(W),
}

impl<W> std::fmt::Display for Round1Outcome<W> {
    /// The networked run's outcome text.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        const NO_ROUND2: &str = "challenge_computed=false z_sent=false";
        match self {
            Self::NotInSigningSet => write!(f, "not-in-S"),
            Self::PreflightRejected(reason) => write!(f, "PREFLIGHT-REJECT reason={reason}"),
            Self::LeafAbort { sender, reason, rejected } => write!(
                f,
                "ROUND1-LEAF-ABORT sender={sender} reason={reason:?} rejected={rejected:?} {NO_ROUND2}"
            ),
            Self::MissingReveal { missing, rejected } => write!(
                f,
                "ROUND1-MISSING-REVEAL missing={missing:?} rejected={rejected:?} {NO_ROUND2}"
            ),
            Self::DecoderRejected(e) => write!(f, "ROUND1-REJECT decoder={e:?} {NO_ROUND2}"),
            Self::Accepted(_) => write!(f, "ROUND1-ACCEPT"),
        }
    }
}

/// The result of round 1 at one member.
#[derive(Clone, Debug, PartialEq)]
pub struct Round1Result<W> {
    /// How the round ended.
    pub outcome: Round1Outcome<W>,
    /// The reveals this member sent.
    pub rows_sent: u64,
}

/// This member's `mu = H(H(pk, 64), 0, 0, M, 64)` with SHAKE256 (FIPS 204, empty context).
pub fn message_digest(public_key: &[u8], message: &[u8]) -> [u8; MU_BYTES] {
    let mut tr = [0u8; MU_BYTES];
    let mut h = Shake256::default();
    h.update(public_key);
    h.finalize_xof().read(&mut tr);
    let mut h = Shake256::default();
    h.update(&tr);
    h.update(&EMPTY_CONTEXT_PREFIX);
    h.update(message);
    let mut mu = [0u8; MU_BYTES];
    h.finalize_xof().read(&mut mu);
    mu
}

/// Runs round 1 at this member (see the module documentation).
///
/// Fails with [`ProtocolError::Unsupported`] if the signing set is not a set of exactly `T`
/// committee members in ascending order that contains the coordinator, and otherwise as
/// described in the module documentation.
pub async fn run<L: MlDsaLevel, T: Transport, G: EntryLedger + ?Sized>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
    ledger: &mut G,
) -> Result<Round1Result<L::S2Vec>, ProtocolError> {
    ctx.require_level::<L>()?;
    check_signing_set(ctx, input)?;
    let own_request = send_request(ctx, input).await?;
    let me = ctx.my_id();
    if !input.signing_set.contains(&me) {
        return Ok(finished(Round1Outcome::NotInSigningSet, 0));
    }
    let request = match own_request {
        Some(request) => request,
        None => receive_request(ctx, input).await?,
    };
    if let Err(reason) = preflight(&request, input) {
        return Ok(finished(Round1Outcome::PreflightRejected(reason), 0));
    }
    let mu = message_digest(input.public_key, input.message);
    let entry = input.entry;
    ledger
        .consume(&entry.sid, input.signing_set, &request.quorum, &mu)
        .map_err(ProtocolError::CheckFailed)?;
    let mine = RowReveal {
        sid: entry.sid,
        mu,
        row: entry.row.clone(),
        salt: entry.salt,
    };
    let rows_sent = send_reveal(ctx, input, &mine).await?;
    let outcome = check_reveals::<L, T>(ctx, input, mine).await?;
    Ok(finished(outcome, rows_sent))
}

fn finished<W>(outcome: Round1Outcome<W>, rows_sent: u64) -> Round1Result<W> {
    Round1Result { outcome, rows_sent }
}

/// Refuses a signing set that is not an ascending set of exactly `T` committee members
/// containing the coordinator ([`signing_set::check`] over the entry's holders).
fn check_signing_set<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
) -> Result<(), ProtocolError> {
    signing_set::check(
        input.signing_set,
        &input.entry.holders,
        ctx.threshold(),
        Some(input.coordinator),
    )
}

/// The coordinator sends the request to the other members of `S` and keeps its own copy; the
/// others return `None`.
async fn send_request<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
) -> Result<Option<SigningRequest>, ProtocolError> {
    let me = ctx.my_id();
    if me != input.coordinator {
        return Ok(None);
    }
    let request = SigningRequest {
        sid: input.entry.sid,
        quorum: input.signing_set.to_vec(),
        message: input.message.to_vec(),
    };
    let mut payload = request.encode();
    tamper!(ctx, SigningRequest, Bytes, payload);
    let round = input.rounds.request;
    for &j in input.signing_set.iter().filter(|&&j| j != me) {
        ctx.net().send_to(round, j, payload.clone()).await?;
    }
    let sent =
        SigningRequest::decode(&payload).ok_or(ProtocolError::Malformed { round, from: me })?;
    Ok(Some(sent))
}

/// The request from the coordinator.
async fn receive_request<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
) -> Result<SigningRequest, ProtocolError> {
    let round = input.rounds.request;
    let from = input.coordinator;
    let mut received = ctx.net().recv_round(round, &[from]).await?;
    let payload = received
        .remove(&from)
        .ok_or(ProtocolError::Malformed { round, from })?;
    SigningRequest::decode(&payload).ok_or(ProtocolError::Malformed { round, from })
}

/// The preflight: the request must name this member's session id, the signing set bound to the
/// entry and the message of this member's own signing call.
fn preflight(request: &SigningRequest, input: &Round1Input<'_>) -> Result<(), &'static str> {
    if request.sid != input.entry.sid {
        return Err("sid");
    }
    if request.quorum != input.signing_set {
        return Err("quorum");
    }
    if request.message != input.message {
        return Err("message");
    }
    Ok(())
}

/// Sends this member's reveal to the other members of `S`; returns the number sent.
async fn send_reveal<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
    mine: &RowReveal,
) -> Result<u64, ProtocolError> {
    let me = ctx.my_id();
    let mut payload = mine.encode();
    tamper!(ctx, Round1Reveal, Bytes, payload);
    let mut sent = 0;
    for &j in input.signing_set.iter().filter(|&&j| j != me) {
        ctx.net()
            .send_to(input.rounds.reveals, j, payload.clone())
            .await?;
        sent += 1;
    }
    Ok(sent)
}

/// Receives the other members' reveals, checks them all, and reconstructs `w1` if every member
/// of `S` revealed a valid row.
async fn check_reveals<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &Round1Input<'_>,
    mine: RowReveal,
) -> Result<Round1Outcome<L::S2Vec>, ProtocolError> {
    let me = ctx.my_id();
    let round = input.rounds.reveals;
    let others: Vec<PartyId> = input
        .signing_set
        .iter()
        .copied()
        .filter(|&j| j != me)
        .collect();
    let received = ctx.net().recv_round(round, &others).await?;
    let entry = input.entry;
    let committed = Committed {
        sid: entry.sid,
        context: &entry.context,
        row_length: entry.row.len(),
        holders: &entry.holders,
        roster: &entry.roster,
        quorum: input.signing_set,
    };
    let mut set = RevealSet::new(me, mine.mu, committed);
    set.offer_own(&mine)
        .map_err(|e| ProtocolError::CheckFailed(format!("own reveal not accepted: {e:?}")))?;
    for (from, payload) in received {
        let reveal = RowReveal::decode(&payload).ok_or(ProtocolError::Malformed { round, from })?;
        let _ = set.offer(from, &reveal);
    }
    let Some(rows) = set.complete() else {
        return Ok(incomplete(set));
    };
    reconstruct::<L>(input, &rows)
}

/// The outcome of a set that did not complete.
fn incomplete<W>(set: RevealSet<'_>) -> Round1Outcome<W> {
    match set.aborted.clone() {
        Some((sender, reason)) => Round1Outcome::LeafAbort {
            sender,
            reason,
            rejected: set.rejected,
        },
        None => Round1Outcome::MissingReveal {
            missing: set.missing(),
            rejected: set.rejected,
        },
    }
}

/// Verifies the revealed rows against the aggregate commitment, interpolates every row
/// position over `S` in GF(2^8), and decodes `w1`.
fn reconstruct<L: MlDsaLevel>(
    input: &Round1Input<'_>,
    rows: &[RevealedRow],
) -> Result<Round1Outcome<L::S2Vec>, ProtocolError> {
    let entry = input.entry;
    verify_w1_subset(
        &entry.holders,
        &entry.roster,
        &entry.aggregate,
        input.signing_set,
        rows,
    )
    .map_err(|e| ProtocolError::CheckFailed(format!("subset verify: {e:?}")))?;
    for (id, row, _) in rows {
        if row.len() != entry.row.len() || row[..HASH_BYTES] != entry.context {
            return Err(ProtocolError::CheckFailed(format!(
                "ctx prefix or length of party {id}"
            )));
        }
    }
    let positions = entry.row.len() - HASH_BYTES;
    let bits: Vec<u8> = (0..positions)
        .map(|pos| {
            let shares: Vec<BitShare> = rows
                .iter()
                .map(|(id, row, _)| BitShare {
                    x: *id as u8,
                    value: row[HASH_BYTES + pos],
                })
                .collect();
            bopen(&shares)
        })
        .collect();
    Ok(
        match decode_reconstructed_w1_bits::<L>(&bits, ROW_BITS_PER_COORDINATE) {
            Ok(w1) => Round1Outcome::Accepted(w1),
            Err(e) => Round1Outcome::DecoderRejected(e),
        },
    )
}

//! One signing attempt at one member, in protocol order: the driver that every networked binary
//! calls instead of sequencing the steps itself.
//!
//! **What.** [`run`] takes a member through one attempt: the preprocessing (bank, nonce, masks,
//! masked opening, decomposition and clearance; supplied by the caller through
//! [`AttemptSteps`]), the clearance gate, the entry, the sealing of the allocator, the opening of
//! the member's one-use ledgers, online round 1 (in which the ledgers consume the entry before
//! anything is revealed) and online round 2 with aggregation. It also owns the two rules around
//! the ledger that a binary must not get wrong: the ledger's key context ([`key_context`]) and
//! the combination of the durable and the in-memory ledger ([`MemberLedgers`]).
//!
//! **How to use.** Implement [`AttemptSteps`] for the caller's preprocessing and measurements,
//! then call [`run`] once per attempt with the context of the online steps and the
//! [`OnlineSetup`]. The result says whether the attempt was stopped during preprocessing (a test
//! path), rejected by the clearance gate, or reached the online rounds, with everything the
//! caller reports. After the online rounds the caller still holds the ledgers
//! ([`Online::ledgers`]), for example to send the repeat request (`protocol::online::repeat`).
//!
//! **How it works.** The order is fixed here, not in the caller:
//!
//! 1. preprocessing; an attempt whose clearance accept bit is 0 ends before the entry, so its
//!    `w1` is never committed or revealed. The nonce of the attempt reaches the driver only as a
//!    [`CheckedNonce`], which only an accepting range check on every coefficient gives
//!    (`protocol::nonce::range_check`), so no caller can sign with an unchecked nonce;
//! 2. the entry (`protocol::entry::commit_entry`);
//! 3. the ledgers are opened, and the allocator is sealed: it binds the consumed banks to this
//!    entry and attempt and refuses every later allocation. Sealing comes before the ledger
//!    consumes the entry, so no material of a consumed entry can be handed out again;
//! 4. round 1 (`protocol::online::round1`), whose ledger is [`MemberLedgers`]: the durable ledger
//!    writes its tombstone first, then the in-memory ledger consumes the entry, and only then is
//!    the row revealed;
//! 5. round 2 and aggregation (`protocol::online::round2`).
//!
//! The steps are the library's; the caller only reacts to [`Step`] boundaries (timing, byte
//! counts, its own argument checks) through [`AttemptSteps::before`] and [`AttemptSteps::after`].
//! It can end the attempt at a boundary (an error from `before`), but it cannot skip or reorder
//! a step.

use std::future::Future;
use std::path::Path;

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;
use talus_core::sharing::PartyId;
use talus_core::types::ThresholdPublicKey;

use crate::durable_ledger::{self, DurableLedger, OpenReject, Scheme, SyncedWrite};
use crate::keygen::MpcSignerState;
use crate::nonce_ledger::{ConsumedLedger, LedgerReject, Sid};
use crate::protocol::allocator::{AllocError, Caller};
use crate::protocol::committee::Level;
use crate::protocol::entry::{self, Entry, EntryInput, EntryRounds};
use crate::protocol::nonce::CheckedNonce;
use crate::protocol::online::repeat::RepeatLedger;
use crate::protocol::online::round1::{self, EntryLedger, Round1Input, Round1Result, Round1Rounds};
use crate::protocol::online::round2::{self, Round2Input, Round2Result, Round2Rounds};
use crate::protocol::online::MU_BYTES;
use crate::protocol::{Ctx, ProtocolError};
use crate::transport::Transport;

/// Domain of the ledger's key context. Source: the networked harness (`TALUS-E2-keyctx-v1`).
pub const KEY_CONTEXT_DOMAIN: &[u8] = b"TALUS-E2-keyctx-v1";

/// The key context that binds a member's durable ledger to the signing key:
/// `SHAKE256(len || KEY_CONTEXT_DOMAIN, len || public_key)`, 32 bytes
/// ([`durable_ledger::shake32`]). Input: the encoded public key. Part of the ledger's namespace
/// ([`durable_ledger::namespace`]), so the ledgers of different keys never share entries.
pub fn key_context(public_key: &[u8]) -> [u8; 32] {
    durable_ledger::shake32(&[KEY_CONTEXT_DOMAIN, public_key])
}

/// The ledger could not be opened (`durable_ledger::DurableLedger::open` refused it). The attempt
/// ends before the allocator is sealed and before anything of the entry is revealed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LedgerOpenRefused(pub OpenReject);

impl std::fmt::Display for LedgerOpenRefused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "durable ledger open refused: {:?}", self.0)
    }
}

impl std::error::Error for LedgerOpenRefused {}

/// Where and how a member keeps its one-use ledgers.
#[derive(Clone, Copy, Debug)]
pub struct LedgerSetup<'a> {
    /// The root directory of the durable ledger; `None` keeps only the in-memory ledger.
    pub durable_root: Option<&'a Path>,
    /// The namespace labels and the quorum bound of the durable ledger (`Scheme::v1(T)`).
    pub scheme: Scheme,
    /// The number of entries each ledger holds.
    pub cap: usize,
}

/// A member's one-use ledgers, used in this order: the durable ledger (if any), then the
/// in-memory one.
///
/// **What.** As round 1's [`EntryLedger`], it consumes an entry in the durable ledger first (the
/// tombstone must exist afterwards), then in memory; any refusal means the row is not revealed.
/// As the repeat request's [`RepeatLedger`], it asks the durable ledger again only once that
/// ledger holds the entry, and answers with the in-memory ledger.
///
/// **How to use.** [`run`] opens it ([`MemberLedgers::open`]) and hands it back in
/// [`Online::ledgers`]. [`MemberLedgers::note`] is the text of the durable ledger's last answer for
/// a result line.
///
/// **How it works.** The durable ledger is the one that survives a crash, so it is written
/// before the in-memory one: a crash after the write leaves the entry consumed.
pub struct MemberLedgers {
    /// The in-memory ledger.
    pub memory: ConsumedLedger,
    /// The durable ledger, if the member keeps one.
    pub durable: Option<DurableLedger>,
    /// The durable ledger's last answer, as text (`durable=none` without one).
    pub note: String,
    key_ctx: [u8; 32],
}

impl MemberLedgers {
    /// Opens the ledgers of `party` for the key context `key_ctx`. Fails if the durable ledger
    /// cannot be opened (a lock is held, or an entry on disk is malformed).
    pub fn open(
        setup: &LedgerSetup<'_>,
        party: PartyId,
        key_ctx: [u8; 32],
    ) -> Result<Self, LedgerOpenRefused> {
        let durable = match setup.durable_root {
            Some(root) => Some(
                DurableLedger::open(
                    root,
                    party,
                    &key_ctx,
                    setup.scheme,
                    setup.cap,
                    Box::new(SyncedWrite),
                )
                .map_err(LedgerOpenRefused)?,
            ),
            None => None,
        };
        Ok(Self {
            memory: ConsumedLedger::new(setup.cap as u64),
            durable,
            note: String::from("durable=none"),
            key_ctx,
        })
    }

    /// The key context the ledgers are bound to.
    pub fn key_context(&self) -> [u8; 32] {
        self.key_ctx
    }
}

impl EntryLedger for MemberLedgers {
    fn consume(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        request_quorum: &[PartyId],
        mu: &[u8; MU_BYTES],
    ) -> Result<(), String> {
        if let Some(d) = self.durable.as_mut() {
            let started = std::time::Instant::now();
            let answer = d.try_consume(sid, bound, request_quorum, mu);
            if answer.is_err() {
                return Err(format!("durable consume refused (no row sent): {answer:?}"));
            }
            let tomb = d.tombstone(sid);
            if !tomb.is_file() {
                return Err("tombstone missing after consume".into());
            }
            let tomb_bytes = std::fs::metadata(&tomb).map_err(|e| e.to_string())?.len();
            let consume_ms = started.elapsed().as_secs_f64() * 1e3;
            self.note = format!(
                "durable=consumed-before-reveal sid={} key_ctx={} consume_ms={consume_ms:.2} tomb_bytes={tomb_bytes}",
                durable_ledger::hex(sid),
                durable_ledger::hex(&self.key_ctx)
            );
        }
        self.memory
            .try_consume(sid, bound, request_quorum)
            .map_err(|e| format!("a fresh entry was refused: {e:?}"))
    }
}

/// The `mu` a repeat request's durable consumption is asked with. It is never written: the
/// durable ledger refuses a consumed entry before it looks at `mu`.
const REPEAT_MU: [u8; MU_BYTES] = [0u8; MU_BYTES];

impl RepeatLedger for MemberLedgers {
    fn consume_again(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        request_quorum: &[PartyId],
    ) -> Result<(), LedgerReject> {
        if let Some(d) = self.durable.as_mut() {
            if d.is_spent(sid) {
                let answer = d.try_consume(sid, bound, request_quorum, &REPEAT_MU);
                self.note.push_str(&format!(" durable_repeat={answer:?}"));
            }
        }
        self.memory.try_consume(sid, bound, request_quorum)
    }
}

/// A boundary between two steps of the online part of an attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// The entry (row, leaf, commitment echo).
    Commit,
    /// The sealing of the allocator.
    Seal,
    /// Online round 1 (request, preflight, ledger, reveal, `w1`).
    Round1,
    /// Online round 2 (challenge, responses, aggregation).
    Round2,
}

/// What the preprocessing hands to the online part of an attempt.
///
/// **What.** The opened clearance accept bit, this member's shares of the bits of `w1`, and its
/// share of the attempt's checked nonce.
///
/// **How to use.** Obtain it from `preprocessing::MemberSteps::prepare` (or its
/// [`AttemptSteps::preprocess`]) and return it from [`AttemptSteps::preprocess`]; read it through
/// [`Prepared::accept`], [`Prepared::w1_bits`] and [`Prepared::nonce`].
///
/// **How it works.** The fields are private and only this crate constructs it, so a caller's
/// [`AttemptSteps`] cannot set the accept bit or put in a nonce of its own; it can only pass on
/// what the library's preprocessing computed. It is not `Clone` (nor is its [`CheckedNonce`]),
/// and [`run`] consumes it without handing it back, so one preprocessing serves one attempt.
///
/// ```compile_fail
/// // A driver cannot set the accept bit.
/// fn force(prepared: &mut talus_mpc::attempt::Prepared) {
///     prepared.accept = true;
/// }
/// ```
///
/// ```compile_fail
/// // Nor copy the preprocessing for a second attempt.
/// fn needs_clone<T: Clone>() {}
/// needs_clone::<talus_mpc::attempt::Prepared>();
/// ```
///
/// ```
/// // The read access stays.
/// fn read(prepared: &talus_mpc::attempt::Prepared) -> (bool, usize, usize) {
///     let w1_lanes = prepared.w1_bits().len();
///     (prepared.accept(), w1_lanes, prepared.nonce().pooled().len())
/// }
/// ```
pub struct Prepared {
    accept: bool,
    w1_bits: Vec<Vec<u8>>,
    nonce: CheckedNonce,
}

impl Prepared {
    /// The preprocessing's result: the opened accept bit, this member's GF(2^8) shares of the
    /// bits of `w1` per lane, and its share of the checked nonce. Only this crate builds one.
    pub(crate) fn new(accept: bool, w1_bits: Vec<Vec<u8>>, nonce: CheckedNonce) -> Self {
        Self {
            accept,
            w1_bits,
            nonce,
        }
    }

    /// The opened clearance accept bit: `true` if every coordinate of `w` clears.
    pub fn accept(&self) -> bool {
        self.accept
    }

    /// Per lane, this member's GF(2^8) shares of the bits of `w1` (least significant first).
    pub fn w1_bits(&self) -> &[Vec<u8>] {
        &self.w1_bits
    }

    /// This member's share of the attempt's nonce `y`, as the range check accepted it.
    pub fn nonce(&self) -> &CheckedNonce {
        &self.nonce
    }
}

/// The caller's part of an attempt: the preprocessing and the reactions to step boundaries.
pub trait AttemptSteps<L: MlDsaLevel> {
    /// The caller's error type; the driver's own errors convert into it.
    type Error: From<ProtocolError> + From<AllocError> + From<LedgerOpenRefused>;

    /// Runs the preprocessing of the attempt (bank, nonce, masks, masked opening, decomposition,
    /// clearance) and returns what the online part needs, or `None` if a test path ended the
    /// attempt during preprocessing.
    fn preprocess(&mut self) -> impl Future<Output = Result<Option<Prepared>, Self::Error>>;

    /// Seals the allocator that holds this attempt's preprocessing material (set up by
    /// [`AttemptSteps::preprocess`]) to `caller`, so that it refuses every further allocation;
    /// its summary line. The driver calls it once, after the ledgers are opened and before
    /// round 1. Fails with the allocator's [`AllocError`] (for example a `caller` that is not
    /// the allocator's).
    fn seal_allocator(&mut self, caller: Caller) -> Result<String, Self::Error>;

    /// Called right before `step` starts. An error ends the attempt there, before the step.
    fn before(&mut self, step: Step) -> Result<(), Self::Error> {
        let _ = step;
        Ok(())
    }

    /// Called right after `step` ended successfully.
    fn after(&mut self, step: Step) {
        let _ = step;
    }
}

/// The public inputs of the online part of an attempt at one member.
pub struct OnlineSetup<'a, L: MlDsaLevel> {
    /// The signing set bound to the entry, ascending.
    pub signing_set: &'a [PartyId],
    /// The coordinator, a member of the signing set.
    pub coordinator: PartyId,
    /// The message of this member's own signing call.
    pub message: &'a [u8],
    /// The public key.
    pub public_key: &'a ThresholdPublicKey<L>,
    /// This member's key share.
    pub key_share: &'a MpcSignerState<L>,
    /// The entry and attempt the allocator is sealed to; `caller.entry` is the entry's index.
    pub caller: Caller,
    /// The coefficient of `w1` each lane holds.
    pub lanes: &'a [usize],
    /// This member's fresh secret salt of the entry's leaf.
    pub salt: [u8; 32],
    /// The member's ledgers.
    pub ledgers: LedgerSetup<'a>,
    /// The round numbers of the online steps.
    pub rounds: OnlineRounds,
}

/// The round numbers of the online steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OnlineRounds {
    /// The entry.
    pub entry: EntryRounds,
    /// Online round 1.
    pub round1: Round1Rounds,
    /// Online round 2.
    pub round2: Round2Rounds,
}

impl OnlineRounds {
    /// The rounds of the networked signing run (the harness's round numbers).
    pub const NETWORKED_RUN: OnlineRounds = OnlineRounds {
        entry: EntryRounds::NETWORKED_RUN,
        round1: Round1Rounds::NETWORKED_RUN,
        round2: Round2Rounds::NETWORKED_RUN,
    };
}

/// What the online part of an attempt leaves at one member.
pub struct Online<L: MlDsaLevel> {
    /// The committed entry.
    pub entry: Entry,
    /// The allocator's summary at sealing.
    pub seal_summary: String,
    /// The member's ledgers, after round 1 consumed the entry (if it did).
    pub ledgers: MemberLedgers,
    /// How round 1 ended.
    pub round1: Round1Result<L::S2Vec>,
    /// How round 2 ended.
    pub round2: Round2Result<L>,
}

/// How an attempt ended at one member. The attempt's [`Prepared`] is not handed back: [`run`]
/// consumes it.
pub enum AttemptEnd<L: MlDsaLevel> {
    /// A test path ended the attempt during preprocessing.
    Stopped,
    /// The clearance accept bit was 0: nothing of the attempt was committed or revealed.
    Rejected,
    /// The attempt reached the online rounds.
    Online(Box<Online<L>>),
}

/// Runs one attempt at this member in protocol order (see the module documentation).
///
/// It consumes the [`Prepared`] that [`AttemptSteps::preprocess`] returns, so its nonce share
/// serves this attempt only. `ctx` is the context of the online steps. Fails with the caller's
/// error type: a step's
/// [`ProtocolError`], the allocator's [`AllocError`] when sealing, [`LedgerOpenRefused`], or an
/// error of [`AttemptSteps::preprocess`].
pub async fn run<L, T, S>(
    ctx: Ctx<'_, T>,
    steps: &mut S,
    setup: &OnlineSetup<'_, L>,
) -> Result<AttemptEnd<L>, S::Error>
where
    L: MlDsaLevel,
    T: Transport,
    S: AttemptSteps<L>,
{
    let Some(prepared) = steps.preprocess().await? else {
        return Ok(AttemptEnd::Stopped);
    };
    if !prepared.accept {
        return Ok(AttemptEnd::Rejected);
    }
    let online = online(ctx, steps, setup, &prepared).await?;
    Ok(AttemptEnd::Online(Box::new(online)))
}

/// Steps 2 to 5 of the module documentation: entry, ledgers and seal, round 1, round 2.
async fn online<L, T, S>(
    ctx: Ctx<'_, T>,
    steps: &mut S,
    setup: &OnlineSetup<'_, L>,
    prepared: &Prepared,
) -> Result<Online<L>, S::Error>
where
    L: MlDsaLevel,
    T: Transport,
    S: AttemptSteps<L>,
{
    let public_key = setup.public_key.to_bytes();
    steps.before(Step::Commit)?;
    let entry = commit(ctx, setup, &public_key, &prepared.w1_bits).await?;
    steps.after(Step::Commit);
    let mut ledgers = MemberLedgers::open(&setup.ledgers, ctx.my_id(), key_context(&public_key))?;
    steps.before(Step::Seal)?;
    let seal_summary = steps.seal_allocator(setup.caller)?;
    steps.after(Step::Seal);
    steps.before(Step::Round1)?;
    let round1 = round1_of(ctx, setup, &public_key, &entry, &mut ledgers).await?;
    steps.after(Step::Round1);
    steps.before(Step::Round2)?;
    let nonce_share = nonce_vector::<L>(&prepared.nonce)?;
    let round2 = round2_of(ctx, setup, &nonce_share, &round1).await?;
    steps.after(Step::Round2);
    Ok(Online {
        entry,
        seal_summary,
        ledgers,
        round1,
        round2,
    })
}

/// The entry of this attempt.
async fn commit<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    setup: &OnlineSetup<'_, L>,
    public_key: &[u8],
    w1_bits: &[Vec<u8>],
) -> Result<Entry, ProtocolError> {
    let level_name = Level::of::<L>()?.name();
    let input = EntryInput {
        public_key,
        level_name,
        entry_index: setup.caller.entry,
        signing_set: setup.signing_set,
        w1_bits,
        lanes: setup.lanes,
        salt: setup.salt,
        rounds: setup.rounds.entry,
    };
    entry::commit_entry::<L, _>(ctx, &input).await
}

/// Online round 1 with the member's ledgers.
async fn round1_of<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    setup: &OnlineSetup<'_, L>,
    public_key: &[u8],
    entry: &Entry,
    ledgers: &mut MemberLedgers,
) -> Result<Round1Result<L::S2Vec>, ProtocolError> {
    let input = Round1Input {
        entry,
        signing_set: setup.signing_set,
        coordinator: setup.coordinator,
        message: setup.message,
        public_key,
        rounds: setup.rounds.round1,
    };
    round1::run::<L, _, _>(ctx, &input, ledgers).await
}

/// The checked nonce as a vector of the parameter set `L`; fails with [`ProtocolError::Shape`]
/// unless it has `L * N` coefficients.
fn nonce_vector<L: MlDsaLevel>(nonce: &CheckedNonce) -> Result<L::S1Vec, ProtocolError> {
    let pooled = nonce.pooled();
    if pooled.len() != L::L * N {
        return Err(ProtocolError::Shape(format!(
            "checked nonce of {} coefficients, the level has {}",
            pooled.len(),
            L::L * N
        )));
    }
    let mut vector = L::s1_zero();
    for (c, &value) in pooled.iter().enumerate() {
        vector.poly_mut(c / N).coeffs[c % N] = value;
    }
    Ok(vector)
}

/// Online round 2 and aggregation.
async fn round2_of<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    setup: &OnlineSetup<'_, L>,
    nonce_share: &L::S1Vec,
    round1: &Round1Result<L::S2Vec>,
) -> Result<Round2Result<L>, ProtocolError> {
    let input = Round2Input {
        signing_set: setup.signing_set,
        coordinator: setup.coordinator,
        message: setup.message,
        public_key: setup.public_key,
        key_share: setup.key_share,
        nonce_share,
        rounds: setup.rounds.round2,
    };
    round2::run::<L, _>(ctx, &input, &round1.outcome).await
}

#[cfg(test)]
mod tests;

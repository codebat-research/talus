//! A whole committee in one process, on the protocol path: the library's quick start and
//! benchmark entry point.
//!
//! **What.** [`keygen`] makes a key for a committee, and [`sign`] signs a message with it: every
//! member runs on its own thread with its own endpoint of an in-process network
//! ([`crate::transport::InProcessNetwork`]), and each member runs the same code a networked
//! member runs ([`crate::attempt::run`] with [`crate::preprocessing::MemberSteps`]): bank
//! generation, the nonce with its range check, the masks, the masked opening, the exact
//! decomposition and clearance, the bridge, the entry and the two online rounds. An attempt whose
//! clearance bit is 0 (or whose response the coordinator rejects) is discarded and a fresh
//! attempt runs, until one signs.
//!
//! **How to use.** `keygen::<L>(committee, randomness)`, then
//! `sign(&key, &Request { message, randomness, entry, signing_set, max_attempts })`. The committee must be one
//! the gate admits (`protocol::committee`: today ML-DSA-65 with `n = 2T - 1` for
//! `T = 2, 3, 5, 10`); anything else is refused before any work. The result carries the signature
//! (verified with the FIPS 204 verifier of `talus-core`) and a report per attempt: how it ended,
//! its wall time and the payload bytes each member sent. The times are those of one process
//! running every member, not of a networked deployment.
//!
//! **How it works.** Key generation is `keygen::dealer_free_keygen` in this one process: a test
//! fixture that holds every share at once, unlike a deployment (the paper's DKG is a separate
//! work item). Each attempt gets a fresh in-process network, so the round numbers of the
//! networked run apply unchanged. The members' one-use ledgers are in memory
//! (`attempt::LedgerSetup::durable_root` is `None`). The signing set is the request's, by default
//! the `T` smallest ids, with its first member as the coordinator.

use std::future::Future;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;
use std::time::{Duration, Instant};

use talus_core::level::MlDsaLevel;
use talus_core::sharing::PartyId;
use talus_core::types::{ThresholdPublicKey, ThresholdSignature};

use crate::attempt::{self, AttemptEnd, LedgerSetup, OnlineRounds, OnlineSetup};
use crate::durable_ledger::Scheme;
use crate::keygen::{dealer_free_keygen, MpcSignerState};
use crate::nonce_ledger::q_s_cap;
use crate::preprocessing::{Error, MemberSteps, Randomness, Stream};
use crate::protocol::allocator::Caller;
use crate::protocol::committee::{self, Level};
use crate::protocol::online::round2::Round2Outcome;
use crate::protocol::online::AggregateOutcome;
use crate::protocol::{Ctx, ProtocolError};
use crate::transport::{InProcessNetwork, InProcessTransport, Transport};

/// How long a member waits for a round's messages before it gives up. The members share the
/// machine's cores, so a round can wait while every other member computes; this is the networked
/// run's 300 s doubled. Measured tuning value, not a protocol parameter.
pub const ROUND_TIMEOUT: Duration = Duration::from_secs(600);
/// Stack of each member's thread. The protocol code keeps whole vectors of the parameter set on
/// the stack; 64 MiB is reserved address space, committed only as used. Measured tuning value.
pub const MEMBER_STACK_BYTES: usize = 64 << 20;

/// The committee: `parties` members with ids `1..=parties`, threshold `threshold`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Committee {
    /// The committee size `n`.
    pub parties: usize,
    /// The threshold `T`.
    pub threshold: usize,
}

/// A key of a committee: the public key and every member's share (held in this one process).
pub struct Key<L: MlDsaLevel> {
    /// The committee the key belongs to.
    pub committee: Committee,
    /// The public key.
    pub public_key: ThresholdPublicKey<L>,
    /// Member `i`'s share at index `i - 1`.
    pub shares: Vec<MpcSignerState<L>>,
}

/// What to sign and how.
#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    /// The message (FIPS 204, empty context).
    pub message: &'a [u8],
    /// The members' private randomness.
    pub randomness: Randomness,
    /// The entry index of the attempts (part of every allocator binding and seed).
    pub entry: u64,
    /// The signing set, ascending, with its first member as the coordinator; `None` for the `T`
    /// smallest ids. Refused by the online rounds unless it has exactly `T` committee members.
    pub signing_set: Option<&'a [PartyId]>,
    /// The largest number of attempts before [`sign`] gives up.
    pub max_attempts: u64,
}

/// How one attempt ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AttemptOutcome {
    /// The clearance accept bit was 0: nothing was committed or revealed.
    ClearanceRejected,
    /// The coordinator rejected the combined response (FIPS 204 rejection sampling or hints);
    /// the text is the outcome.
    ResponseRejected(String),
    /// The attempt gave the signature.
    Signed,
}

/// One attempt of a [`sign`] call.
#[derive(Clone, Debug)]
pub struct AttemptReport {
    /// The attempt number (0 first).
    pub attempt: u64,
    /// How it ended.
    pub outcome: AttemptOutcome,
    /// Its wall time in this process.
    pub wall: Duration,
    /// The payload bytes each member sent, member `i` at index `i - 1`.
    pub bytes_sent: Vec<u64>,
}

/// A signature and how it was obtained.
pub struct Signed<L: MlDsaLevel> {
    /// The signature, verified under the key's public key and the message.
    pub signature: ThresholdSignature<L>,
    /// Every attempt, in order; the last one signed.
    pub attempts: Vec<AttemptReport>,
}

/// Why a local run failed.
#[derive(Debug)]
pub enum LocalError {
    /// The committee or the parameter set is refused (before any work).
    Refused(ProtocolError),
    /// A member's attempt failed; `party` is the first member that reported an error.
    Member {
        /// The member.
        party: PartyId,
        /// Its error.
        error: Error,
    },
    /// No attempt signed within `max_attempts`.
    NoSignature(u64),
    /// The coordinator's signature does not verify (FIPS 204).
    NotVerified,
}

impl std::fmt::Display for LocalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Refused(e) => write!(f, "refused: {e}"),
            Self::Member { party, error } => write!(f, "member {party}: {error}"),
            Self::NoSignature(attempts) => write!(f, "no attempt signed in {attempts} attempts"),
            Self::NotVerified => write!(f, "the signature does not verify"),
        }
    }
}

impl std::error::Error for LocalError {}

/// Refuses a committee or parameter set the gate does not admit (`protocol::committee`).
pub fn check<L: MlDsaLevel>(committee: Committee) -> Result<(), ProtocolError> {
    let (n, t) = (committee.parties, committee.threshold);
    committee::check_shape(n, t)?;
    committee::check_analysed_shape(n, t)?;
    committee::check_validated(Level::of::<L>()?, n, t)
}

/// Which committees a run admits, and how its members build their contexts.
#[derive(Clone, Copy, Debug)]
enum Gate {
    /// The committees of [`check`]; contexts from `Ctx::new`.
    Validated,
    /// TEST-ONLY: any committee of the right shape at any level; contexts from
    /// `Ctx::unvalidated`.
    #[cfg(any(test, feature = "unvalidated-params"))]
    Unvalidated,
}

impl Gate {
    /// Refuses `committee` at the level `L` unless this gate admits it.
    fn check<L: MlDsaLevel>(self, committee: Committee) -> Result<(), ProtocolError> {
        match self {
            Gate::Validated => check::<L>(committee),
            #[cfg(any(test, feature = "unvalidated-params"))]
            Gate::Unvalidated => committee::check_shape(committee.parties, committee.threshold),
        }
    }

    /// The context of the member behind `end` at the level `L`.
    fn ctx<'a, L: MlDsaLevel, T: Transport>(
        self,
        end: &'a T,
        threshold: usize,
    ) -> Result<Ctx<'a, T>, ProtocolError> {
        match self {
            Gate::Validated => Ctx::new(end, threshold, Level::of::<L>()?),
            #[cfg(any(test, feature = "unvalidated-params"))]
            Gate::Unvalidated => Ctx::unvalidated(end, threshold),
        }
    }
}

/// A key for `committee` from `keygen::dealer_free_keygen` in this process (see the module
/// documentation). Fails with [`LocalError::Refused`] for a committee the gate does not admit.
pub fn keygen<L: MlDsaLevel>(
    committee: Committee,
    randomness: Randomness,
) -> Result<Key<L>, LocalError> {
    keygen_at(Gate::Validated, committee, randomness)
}

/// [`keygen`] behind `gate`.
fn keygen_at<L: MlDsaLevel>(
    gate: Gate,
    committee: Committee,
    randomness: Randomness,
) -> Result<Key<L>, LocalError> {
    gate.check::<L>(committee).map_err(LocalError::Refused)?;
    let mut rng = randomness.rng(
        Caller {
            entry: 0,
            attempt: 0,
        },
        0,
        Stream::KeyGen,
        0,
    );
    let (coordinator, shares) =
        dealer_free_keygen::<L>(committee.threshold, committee.parties, &mut rng);
    Ok(Key {
        committee,
        public_key: coordinator.pk,
        shares,
    })
}

/// Signs `request.message` with `key` (see the module documentation).
///
/// The bounds on `L` hold for the three parameter sets of `talus-core`: each member's thread
/// reads the key and hands back the coordinator's outcome.
pub fn sign<L>(key: &Key<L>, request: &Request<'_>) -> Result<Signed<L>, LocalError>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    sign_at(Gate::Validated, key, request)
}

/// [`sign`] behind `gate`.
fn sign_at<L>(gate: Gate, key: &Key<L>, request: &Request<'_>) -> Result<Signed<L>, LocalError>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    gate.check::<L>(key.committee)
        .map_err(LocalError::Refused)?;
    let mut attempts = Vec::new();
    for number in 0..request.max_attempts {
        let (report, signature) = attempt_at(gate, key, request, number)?;
        attempts.push(report);
        if let Some(signature) = signature {
            return Ok(Signed {
                signature,
                attempts,
            });
        }
    }
    Err(LocalError::NoSignature(request.max_attempts))
}

/// Runs attempt `number` of `request` once at every member: its report, and the signature if it
/// signed (verified with the FIPS 204 verifier). For benchmarks of one attempt; [`sign`] calls it
/// until an attempt signs. Fails as [`sign`] does, except that it never gives
/// [`LocalError::NoSignature`].
pub fn attempt<L>(
    key: &Key<L>,
    request: &Request<'_>,
    number: u64,
) -> Result<(AttemptReport, Option<ThresholdSignature<L>>), LocalError>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    attempt_at(Gate::Validated, key, request, number)
}

/// [`attempt`] behind `gate`.
fn attempt_at<L>(
    gate: Gate,
    key: &Key<L>,
    request: &Request<'_>,
    number: u64,
) -> Result<(AttemptReport, Option<ThresholdSignature<L>>), LocalError>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    gate.check::<L>(key.committee)
        .map_err(LocalError::Refused)?;
    let caller = Caller {
        entry: request.entry,
        attempt: number,
    };
    let started = Instant::now();
    let combined = combine(run_attempt(gate, key, request, caller))?;
    let report = AttemptReport {
        attempt: number,
        outcome: combined.outcome,
        wall: started.elapsed(),
        bytes_sent: combined.bytes_sent,
    };
    if let Some(signature) = &combined.signature {
        if !signature.verify(&key.public_key, request.message) {
            return Err(LocalError::NotVerified);
        }
    }
    Ok((report, combined.signature))
}

/// How an attempt ended at one member.
enum MemberEnd<L: MlDsaLevel> {
    /// The clearance bit was 0.
    Rejected,
    /// The member took part in the online rounds without holding the outcome.
    Online,
    /// The coordinator's outcome of round 2.
    Coordinator(AggregateOutcome<L>),
}

/// One member's end of an attempt and the bytes it sent.
type MemberResult<L> = (Result<MemberEnd<L>, Error>, u64);

/// Runs one attempt at every member, each on its own thread; the results in member order.
fn run_attempt<L>(
    gate: Gate,
    key: &Key<L>,
    request: &Request<'_>,
    caller: Caller,
) -> Vec<MemberResult<L>>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    let n = key.committee.parties;
    let network = InProcessNetwork::new(n).with_round_timeout(ROUND_TIMEOUT);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (1..=n as PartyId)
            .map(|id| {
                let end = network.endpoint(id);
                let member = move || {
                    let result = block_on(member_attempt(gate, &end, key, request, caller));
                    (result, end.bytes_sent())
                };
                std::thread::Builder::new()
                    .stack_size(MEMBER_STACK_BYTES)
                    .spawn_scoped(scope, member)
                    .expect("member thread")
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("member thread panicked"))
            .collect()
    })
}

/// One member's attempt: the driver with the measured preprocessing.
async fn member_attempt<L: MlDsaLevel>(
    gate: Gate,
    end: &InProcessTransport,
    key: &Key<L>,
    request: &Request<'_>,
    caller: Caller,
) -> Result<MemberEnd<L>, Error> {
    let threshold = key.committee.threshold;
    let ctx = gate.ctx::<L, _>(end, threshold)?;
    let id = ctx.my_id();
    let mut steps = MemberSteps::new(ctx, &key.public_key, caller, request.randomness)?;
    let lanes = steps.lanes().to_vec();
    let smallest: Vec<PartyId> = (1..=threshold as PartyId).collect();
    let signing_set = request.signing_set.unwrap_or(&smallest);
    let setup = OnlineSetup {
        signing_set,
        coordinator: *signing_set
            .first()
            .ok_or_else(|| ProtocolError::Shape("empty signing set".into()))?,
        message: request.message,
        public_key: &key.public_key,
        key_share: &key.shares[(id - 1) as usize],
        caller,
        lanes: &lanes,
        salt: request.randomness.salt(caller, id),
        ledgers: LedgerSetup {
            durable_root: None,
            scheme: Scheme::v1(threshold),
            cap: ledger_cap::<L>(),
        },
        rounds: OnlineRounds::NETWORKED_RUN,
    };
    let end = attempt::run(ctx, &mut steps, &setup).await?;
    Ok(match end {
        AttemptEnd::Stopped | AttemptEnd::Rejected => MemberEnd::Rejected,
        AttemptEnd::Online(online) => match online.round2.outcome {
            Round2Outcome::Aggregated(outcome) => MemberEnd::Coordinator(outcome),
            _ => MemberEnd::Online,
        },
    })
}

/// Entries a member's in-memory ledger holds: the per-key cap of the level
/// (`nonce_ledger::q_s_cap`, `2^13` at ML-DSA-44, `2^14` at ML-DSA-65 and ML-DSA-87; the paper's
/// `Q_cap`).
fn ledger_cap<L: MlDsaLevel>() -> usize {
    usize::try_from(q_s_cap::<L>()).expect("the cap fits usize")
}

/// TEST-ONLY: [`keygen`] and [`sign`] for any committee of the right shape (`T >= 2`,
/// `n >= 2T - 1`, `n <= 255`) at any parameter set, also those whose security parameters are
/// not derived (`protocol::committee::VALIDATED_SHAPES`), such as ML-DSA-44 and ML-DSA-87.
///
/// **What.** The same steps as the validated path, with the members' contexts from
/// `Ctx::unvalidated` and the parameters the rules give for the level and committee. A run shows
/// that the code works there; it says nothing about the security of that configuration and is
/// never for signing.
///
/// **How to use.** Only in this crate's unit tests and with the feature `unvalidated-params`,
/// which no production build enables. Same arguments and errors as [`keygen`] and [`sign`],
/// except that only the shape rule refuses a committee.
///
/// **How it works.** [`keygen`] and [`sign`] behind a gate that applies only
/// `protocol::committee::check_shape`.
#[cfg(any(test, feature = "unvalidated-params"))]
pub mod unvalidated {
    use super::*;

    /// TEST-ONLY: [`super::keygen`] without the validated-shape gate.
    pub fn keygen<L: MlDsaLevel>(
        committee: Committee,
        randomness: Randomness,
    ) -> Result<Key<L>, LocalError> {
        keygen_at(Gate::Unvalidated, committee, randomness)
    }

    /// TEST-ONLY: [`super::sign`] without the validated-shape gate.
    pub fn sign<L>(key: &Key<L>, request: &Request<'_>) -> Result<Signed<L>, LocalError>
    where
        L: MlDsaLevel + Send + Sync,
        Key<L>: Sync,
        AggregateOutcome<L>: Send,
    {
        sign_at(Gate::Unvalidated, key, request)
    }
}

/// An attempt seen from every member.
struct Combined<L: MlDsaLevel> {
    outcome: AttemptOutcome,
    bytes_sent: Vec<u64>,
    signature: Option<ThresholdSignature<L>>,
}

/// The attempt's outcome, the bytes each member sent and the signature if it signed. Fails with
/// the first member's error, or with [`LocalError::NotVerified`] if the coordinator's FIPS 204
/// verification failed.
fn combine<L: MlDsaLevel>(ends: Vec<MemberResult<L>>) -> Result<Combined<L>, LocalError> {
    let bytes_sent: Vec<u64> = ends.iter().map(|(_, bytes)| *bytes).collect();
    let mut outcome = AttemptOutcome::ClearanceRejected;
    let mut signature = None;
    for (index, (end, _)) in ends.into_iter().enumerate() {
        let party = index as PartyId + 1;
        match end.map_err(|error| LocalError::Member { party, error })? {
            MemberEnd::Rejected | MemberEnd::Online => {}
            MemberEnd::Coordinator(AggregateOutcome::Signed {
                signature: s,
                verified,
            }) => {
                if !verified {
                    return Err(LocalError::NotVerified);
                }
                outcome = AttemptOutcome::Signed;
                signature = Some(s);
            }
            MemberEnd::Coordinator(rejected) => {
                outcome = AttemptOutcome::ResponseRejected(rejected.to_string())
            }
        }
    }
    Ok(Combined {
        outcome,
        bytes_sent,
        signature,
    })
}

/// Wakes the member's thread when its future can make progress.
struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

/// Runs `future` to completion on this thread, parking while it is pending (the in-process
/// transport wakes the thread when a message arrives or a round times out).
fn block_on<F: Future>(future: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut future = std::pin::pin!(future);
    loop {
        if let Poll::Ready(value) = future.as_mut().poll(&mut cx) {
            return value;
        }
        std::thread::park();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};

    const MESSAGE: &[u8] = b"local committee test";

    #[test]
    fn committees_and_levels_outside_the_gate_are_refused_before_any_work() {
        let refused = |result: Result<Key<MlDsa65>, LocalError>| {
            matches!(result, Err(LocalError::Refused(_)))
        };
        for (parties, threshold) in [(5, 2), (4, 2), (7, 4), (3, 3), (1, 1)] {
            assert!(
                refused(keygen::<MlDsa65>(
                    Committee { parties, threshold },
                    Randomness::Seeded(1)
                )),
                "({parties}, {threshold})"
            );
        }
        let three_of_five = Committee {
            parties: 5,
            threshold: 3,
        };
        assert!(matches!(
            keygen::<MlDsa44>(three_of_five, Randomness::Seeded(1)),
            Err(LocalError::Refused(_))
        ));
        assert!(matches!(
            keygen::<MlDsa87>(three_of_five, Randomness::Seeded(1)),
            Err(LocalError::Refused(_))
        ));
    }

    /// TEST-ONLY functional check, not a validation: one signature at `(n, T) = (5, 3)` at
    /// ML-DSA-44 and at ML-DSA-87, through the test-only gate, verified with the FIPS 204 verifier
    /// of `talus-core` and refused for another message. The validated gate still refuses both.
    /// Slow (a full preprocessing per attempt): run with
    /// `cargo test --release -p talus-mpc --lib -- --ignored unvalidated_levels`.
    #[test]
    #[ignore]
    fn unvalidated_levels_sign_at_5_3() {
        fn one<L>(name: &str)
        where
            L: MlDsaLevel + Send + Sync,
            Key<L>: Sync,
            AggregateOutcome<L>: Send,
        {
            let committee = Committee {
                parties: 5,
                threshold: 3,
            };
            assert!(matches!(
                keygen::<L>(committee, Randomness::Seeded(44)),
                Err(LocalError::Refused(_))
            ));
            let key = unvalidated::keygen::<L>(committee, Randomness::Seeded(44)).expect("keygen");
            let request = Request {
                message: MESSAGE,
                randomness: Randomness::Seeded(44),
                entry: 0,
                signing_set: None,
                max_attempts: 64,
            };
            assert!(matches!(sign(&key, &request), Err(LocalError::Refused(_))));
            let signed = unvalidated::sign(&key, &request).expect("a signature");
            assert!(signed.signature.verify(&key.public_key, MESSAGE));
            assert!(!signed.signature.verify(&key.public_key, b"another message"));
            let outcomes: Vec<String> = signed
                .attempts
                .iter()
                .map(|a| format!("{:?}", a.outcome))
                .collect();
            println!(
                "UNVALIDATED {name} (5,3): signed after {} attempts {outcomes:?}; signature {} bytes, verifies; another message does not",
                signed.attempts.len(),
                signed.signature.to_bytes().len()
            );
        }
        one::<MlDsa44>("ML-DSA-44");
        one::<MlDsa87>("ML-DSA-87");
    }

    #[test]
    fn the_ledger_holds_the_cap_of_the_level() {
        assert_eq!(ledger_cap::<MlDsa44>(), 1 << 13);
        assert_eq!(ledger_cap::<MlDsa65>(), 1 << 14);
        assert_eq!(ledger_cap::<MlDsa87>(), 1 << 14);
    }

    #[test]
    fn a_committee_of_three_signs_and_the_signature_verifies() {
        let committee = Committee {
            parties: 3,
            threshold: 2,
        };
        let key = keygen::<MlDsa65>(committee, Randomness::Seeded(7)).expect("keygen");
        let request = Request {
            message: MESSAGE,
            randomness: Randomness::Seeded(7),
            entry: 0,
            signing_set: None,
            max_attempts: 64,
        };
        let signed = sign(&key, &request).expect("a signature");
        assert!(signed.signature.verify(&key.public_key, MESSAGE));
        assert!(!signed.signature.verify(&key.public_key, b"another message"));
        let last = signed.attempts.last().expect("an attempt");
        assert_eq!(last.outcome, AttemptOutcome::Signed);
        assert_eq!(last.bytes_sent.len(), 3);
        assert!(signed.attempts[..signed.attempts.len() - 1]
            .iter()
            .all(|a| a.outcome != AttemptOutcome::Signed));
    }

    #[test]
    fn the_same_seed_gives_the_same_signature() {
        let committee = Committee {
            parties: 3,
            threshold: 2,
        };
        let key = keygen::<MlDsa65>(committee, Randomness::Seeded(9)).expect("keygen");
        let set: [PartyId; 2] = [2, 3];
        let request = Request {
            message: MESSAGE,
            randomness: Randomness::Seeded(9),
            entry: 1,
            signing_set: Some(&set),
            max_attempts: 64,
        };
        let first = sign(&key, &request)
            .expect("a signature")
            .signature
            .to_bytes();
        let second = sign(&key, &request)
            .expect("a signature")
            .signature
            .to_bytes();
        assert_eq!(first, second);
    }
}

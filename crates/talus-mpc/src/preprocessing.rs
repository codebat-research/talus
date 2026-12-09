//! The preprocessing of one signing attempt at one member, on the measured path: the step that
//! hands [`crate::attempt::run`] what its online part needs. This is the one implementation of
//! that path: [`crate::local`] (the quick start, `mpc_bench`, the library goldens) and the
//! networked binary `networked_party` both run it.
//!
//! **What.** [`MemberSteps`] implements [`AttemptSteps`] with the configuration the paper
//! measures (`--profile os-model` of the networked binaries): the main bank of verified Beaver
//! triples and daBits sized for the attempt (`protocol::bank`, `protocol::allocator::sizing`,
//! aggregate bit check, the paper's hash encoding), the member's nonce contribution and the range
//! check on every coefficient (`protocol::nonce`), `[W] = A [Y]` and the full-field masks
//! (`protocol::masked_opening`, `protocol::masks`), the masked opening of `B'`, the exact
//! decomposition and the clearance bit (`protocol::decompose`, `protocol::clearance`), and the
//! GF(2^8) bridge of `w1` (`protocol::bridge`).
//!
//! **How to use.** Build one [`MemberSteps`] per member and attempt with [`MemberSteps::new`] (the
//! member's context, the public key, the attempt's [`Caller`] and the member's [`Randomness`]),
//! then pass it to `attempt::run`. A caller that reports on the run or reproduces a recorded one
//! adds, before the first step:
//! - [`MemberSteps::with_options`]: the [`Options`] (default [`Options::measured`]);
//! - `with_streams` (only with the feature `test-deterministic`): its own `RandomStreams`
//!   instead of the [`Randomness`];
//! - [`MemberSteps::with_hooks`]: [`Hooks`] called at the step boundaries (stage marks, the
//!   bank's report, the dealt nonce); they observe and may end the attempt, never change a value;
//! - `with_test_hooks` (only with the feature `fault-injection` or `test-deterministic`):
//!   `TestHooks` that change the member's own state for a test (allocator fixtures, boundary
//!   values of the nonce);
//! - `with_faults` (only with the feature `fault-injection`): a fault injector per step.
//!
//! [`MemberSteps::generate_bank`] and [`MemberSteps::prepare`] run the two halves of
//! [`AttemptSteps::preprocess`] separately, for a caller that synchronises its members between
//! them. It has no test switch, partial check or test variant of its own.
//!
//! **How it works.** The order and the round numbers are those of the networked run
//! (`NETWORKED_RUN` of each step; the main bank from [`MAIN_BANK_ROUND`]), so the messages a
//! member sends have the layout of `networked_party`'s. Every triple and daBit comes from the
//! attempt's allocator, which binds each slice to the entry, the attempt, the bank, the phase and
//! the member's evaluation point; `attempt::run` seals it before the ledger consumes the entry. A
//! rejected range check ends the attempt with [`Error::NonceRejected`]: an honest committee never
//! rejects (the bound and the range check are in `protocol::nonce`). `[W] = A [Y]` is computed
//! from the [`CheckedNonce`] the range check returns, the value the online part signs with.

use std::sync::Mutex;

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
#[cfg(any(test, feature = "test-deterministic"))]
use sha3::digest::{ExtendableOutput, Update, XofReader};
#[cfg(any(test, feature = "test-deterministic"))]
use sha3::Shake256;
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;
use talus_core::types::ThresholdPublicKey;

use crate::attempt::{AttemptSteps, LedgerOpenRefused, Prepared};
use crate::protocol::allocator::refill::{self, FqRequest, FreshBank};
use crate::protocol::allocator::sizing::{MainBank, NonceCheck, SizingInput};
use crate::protocol::allocator::{self, AllocError, Allocator, Caller};
use crate::protocol::bank::{self, BankReport, BankRequest, BitCheck, Encoding, HashCounts};
use crate::protocol::bridge::{self, BridgeRounds, DaBits};
use crate::protocol::checked_open::Triple;
use crate::protocol::clearance::{self, RoundPlan};
use crate::protocol::decompose::{self, Decomposition};
#[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
use crate::protocol::lanes::Wire;
use crate::protocol::lanes::{BeaverMultiplier, LaneCircuit};
use crate::protocol::masked_opening::{self, MASKED_OPENING_ROUND};
use crate::protocol::masks::{self, MaskRounds, MaskTripleSource, TakenTriples, TripleRequest};
#[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
use crate::protocol::nonce::DealtNonce;
use crate::protocol::nonce::{
    self, CheckedNonce, NonceParams, NonceRounds, RangeCheckInput, Rejection, Verdict,
};
use crate::protocol::{Ctx, ProtocolError};
#[cfg(any(test, feature = "fault-injection"))]
use crate::testing::FaultInjector;
use crate::transport::{Round, Transport};

/// The round before the first round of the main bank's generation. Source: the networked run
/// (`networked_party`, `MAIN_BANK_ROUND`).
pub const MAIN_BANK_ROUND: Round = 8_000_000_000_000;
/// Random bits held in the reserve bank of the masks. Source: the networked run's default
/// `--qres 64`, the measured configuration.
pub const RESERVE_BITS: usize = 64;
/// Largest frame of a chunked flight of the bank generation, in bytes. Source: the networked
/// run's default `--chunk-bytes` (4 MiB).
pub const CHUNK_BYTES: usize = 4 << 20;

/// Why an attempt at one member failed.
#[derive(Debug)]
pub enum Error {
    /// A protocol step failed (a transport failure, a failed check, a refused committee).
    Protocol(ProtocolError),
    /// The allocator refused a request or the seal.
    Alloc(AllocError),
    /// The member's durable ledger could not be opened.
    Ledger(LedgerOpenRefused),
    /// The range check rejected a nonce contribution: the stage and the words.
    NonceRejected(Rejection),
    /// The driver asked for the allocator, or [`MemberSteps::prepare`] ran, before
    /// [`MemberSteps::generate_bank`] made the bank and its allocator.
    NoAllocator,
    /// A caller's hook refused to go on ([`Hooks`]); the text is the hook's.
    Hook(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Protocol(e) => write!(f, "{e}"),
            Self::Alloc(e) => write!(f, "{e}"),
            Self::Ledger(e) => write!(f, "{e}"),
            Self::NonceRejected(why) => write!(f, "nonce range check rejected: {why}"),
            Self::NoAllocator => write!(f, "no allocator: the bank generation did not run"),
            Self::Hook(why) => write!(f, "{why}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<ProtocolError> for Error {
    fn from(e: ProtocolError) -> Self {
        Self::Protocol(e)
    }
}

impl From<AllocError> for Error {
    fn from(e: AllocError) -> Self {
        Self::Alloc(e)
    }
}

impl From<LedgerOpenRefused> for Error {
    fn from(e: LedgerOpenRefused) -> Self {
        Self::Ledger(e)
    }
}

/// The settings of one member's preprocessing that a caller may choose.
///
/// **What.** The number of coefficients of `w` the attempt commits to, the bank's hash encoding
/// and bit check, the frame size of its chunked flights and the size of the masks' reserve.
///
/// **How to use.** [`Options::measured`] is the paper's measured configuration; [`crate::local`]
/// uses it. The networked binaries keep it under `--profile os-model` and change the encoding
/// under their deterministic test profile (`Encoding::Test`), and the other fields only through
/// their test arguments. A signature needs `coordinates = K N` (the online part checks every
/// coefficient of `w`).
///
/// **How it works.** The fields feed the bank's sizing (`allocator::sizing::MainBank::plan`)
/// and request (`bank::BankRequest`); none of them changes a protocol step's logic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The coefficients of `w` the attempt commits to (`K N` of the level for a signature).
    pub coordinates: usize,
    /// The hash encoding of the bank's coins, permutations and VALID digests.
    pub encoding: Encoding,
    /// How the daBit relations of the bank are checked.
    pub bit_check: BitCheck,
    /// Largest frame of a chunked flight of the bank generation, in bytes.
    pub chunk_bytes: usize,
    /// Random bits held in the reserve bank of the masks.
    pub reserve_bits: usize,
}

impl Options {
    /// The measured configuration at the level `L`: every coefficient of `w`, the paper's
    /// encoding, the aggregate bit check, [`CHUNK_BYTES`] and [`RESERVE_BITS`].
    pub fn measured<L: MlDsaLevel>() -> Self {
        Self {
            coordinates: L::K * N,
            encoding: Encoding::Paper,
            bit_check: BitCheck::Aggregate,
            chunk_bytes: CHUNK_BYTES,
            reserve_bits: RESERVE_BITS,
        }
    }
}

/// Where a member's private randomness comes from.
///
/// A production build has only [`Randomness::Os`], and the protocol steps that take a caller's
/// generator (the bank, the nonce dealing and range check, the refill banks) are crate-private
/// there, as are the older helpers that sample a nonce or a mask from one (`nonce_gen`,
/// `f_rand`, `rho_mask`, `dabit`, `bounded_nonce`, `mpc::rand_shared`), so no caller of
/// [`MemberSteps`] and the attempt driver can fix or reuse a member's streams, the nonce's
/// included. This is a property of that path, not of every public function of the crate: the
/// sharing helpers the frozen harness calls still take a generator (`boolean::bshare`,
/// `cef_and::gen_and_triple`, `dkg::share_coeffs`, `keygen::dealer_free_keygen`), and
/// `sign::compute_partial_response_mpc` signs with whatever nonce share it is given. The
/// reproducible variant `Seeded` and the public steps exist only with the feature
/// `test-deterministic` (off in production builds; the crate's tests and examples and the
/// networked test builds enable it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Randomness {
    /// ChaCha20 with a fresh 32-byte seed from the operating system for every stream. Fails
    /// closed: a failure of the OS generator panics rather than falling back to anything.
    Os,
    /// TEST-ONLY reproducible runs: ChaCha20 seeded with
    /// `SHAKE256(STREAM_DOMAIN || seed || party || stream)` (each 8 bytes, little-endian). The
    /// same seed gives the same signature; anyone who knows it knows every share. Only with the
    /// feature `test-deterministic`.
    #[cfg(any(test, feature = "test-deterministic"))]
    Seeded(u64),
}

/// Domain of the seed derivation of `Randomness::Seeded`.
#[cfg(any(test, feature = "test-deterministic"))]
const STREAM_DOMAIN: &[u8] = b"TALUS-preprocessing-stream-v1";

/// The private streams of one attempt at one member, one per use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Stream {
    /// The main bank's generation.
    MainBank = 1,
    /// The nonce contribution and its dealing.
    Nonce = 2,
    /// The bit sharings of the range check.
    NonceBits = 3,
    /// A fresh F_q bank of the masks' reserve (the stream index adds its first round).
    FreshBank = 4,
    /// The salt of the entry's leaf.
    Salt = 5,
    /// The key generation of a single-process run (`crate::local::keygen`).
    KeyGen = 6,
}

impl Randomness {
    /// The generator of `stream` for `party` in the attempt `caller`; `extra` separates several
    /// generators of one stream (the first round of a fresh bank, else 0).
    pub fn rng(&self, caller: Caller, party: u32, stream: Stream, extra: u64) -> ChaCha20Rng {
        // the OS generator is fresh for every call, whatever the stream's identity
        #[cfg(not(any(test, feature = "test-deterministic")))]
        let _ = (caller, party, stream, extra);
        match *self {
            Randomness::Os => ChaCha20Rng::from_rng(rand::rngs::OsRng)
                .expect("OS RNG unavailable; fail closed (no deterministic fallback)"),
            #[cfg(any(test, feature = "test-deterministic"))]
            Randomness::Seeded(seed) => {
                ChaCha20Rng::from_seed(derived_seed(seed, caller, party, stream as u64, extra))
            }
        }
    }

    /// A fresh 32-byte salt for `party`'s leaf in the attempt `caller`.
    pub fn salt(&self, caller: Caller, party: u32) -> [u8; 32] {
        let mut salt = [0u8; 32];
        rand::RngCore::fill_bytes(&mut self.rng(caller, party, Stream::Salt, 0), &mut salt);
        salt
    }
}

/// TEST-ONLY: a source of a member's private random streams. Only with the feature
/// `test-deterministic`.
///
/// **What.** The generator of one [`Stream`] of one member in one attempt.
///
/// **How to use.** [`Randomness`] implements it. A test caller with its own seed rules
/// (`networked_party` reproduces the frozen harness's under its test profile) implements it and
/// passes it to [`MemberSteps::with_streams`]. [`MemberSteps`] asks for [`Stream::MainBank`],
/// [`Stream::Nonce`], [`Stream::NonceBits`] and [`Stream::FreshBank`] (with the fresh bank's
/// first round as `extra`), each once per use.
///
/// **How it works.** Each call returns a fresh generator. A source can fix or repeat any
/// stream, the nonce's included, and a repeated nonce reveals the key; so the trait is compiled
/// only into test builds. A production build draws every stream from the operating system
/// ([`Randomness::Os`]).
#[cfg(any(test, feature = "test-deterministic"))]
pub trait RandomStreams {
    /// The generator of `stream` for `party` in the attempt `caller` (`extra` as in
    /// [`Randomness::rng`]).
    fn rng(&self, caller: Caller, party: u32, stream: Stream, extra: u64) -> ChaCha20Rng;
}

#[cfg(any(test, feature = "test-deterministic"))]
impl RandomStreams for Randomness {
    fn rng(&self, caller: Caller, party: u32, stream: Stream, extra: u64) -> ChaCha20Rng {
        Randomness::rng(self, caller, party, stream, extra)
    }
}

/// The 32-byte seed of one stream under `Randomness::Seeded`.
#[cfg(any(test, feature = "test-deterministic"))]
fn derived_seed(seed: u64, caller: Caller, party: u32, stream: u64, extra: u64) -> [u8; 32] {
    let mut hash = Shake256::default();
    hash.update(STREAM_DOMAIN);
    for word in [
        seed,
        caller.entry,
        caller.attempt,
        u64::from(party),
        stream,
        extra,
    ] {
        hash.update(&word.to_le_bytes());
    }
    let mut out = [0u8; 32];
    hash.finalize_xof().read(&mut out);
    out
}

/// The generated main bank, as [`Hooks::main_bank_ready`] sees it.
pub struct BankSummary<'r> {
    /// The bank's plan (its sizes and the products per lane of the conversion).
    pub plan: &'r MainBank,
    /// The request the bank was generated with.
    pub request: &'r BankRequest<'r>,
    /// The generation's report (costs, counts, hash evaluations).
    pub report: &'r BankReport,
    /// The GF(2^8) triples, daBits and F_q triples the generation returned.
    pub generated: (usize, usize, usize),
}

/// A fresh F_q bank of the masks' reserve, as [`Hooks::fresh_bank`] sees it: its public
/// counts, without its triples.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreshBankSummary {
    /// The fresh bank's number within the attempt (0 for the first).
    pub index: usize,
    /// The triples it was generated with.
    pub count: usize,
    /// Factory instances of the generation.
    pub instances: usize,
    /// Flights of the generation.
    pub flights: u64,
    /// Hash evaluations of the generation.
    pub hash_counts: HashCounts,
}

impl FreshBankSummary {
    /// The public counts of `fresh`.
    fn of(fresh: &FreshBank) -> Self {
        let report = &fresh.report;
        Self {
            index: fresh.index,
            count: fresh.count,
            instances: report.instances,
            flights: report.flights,
            hash_counts: report.hash_counts,
        }
    }
}

/// Calls of [`MemberSteps`] at its step boundaries, for a caller that reports on the run.
///
/// **What.** Every method has a default that does nothing (or accepts), so [`NoHooks`] is the
/// plain preprocessing. The calls, in the order of a run: [`Hooks::main_bank_starting`],
/// [`Hooks::main_bank_ready`], [`Hooks::nonce_dealt`], then [`Hooks::stage`] after each named
/// part (`nonce_deal`, the range check's stages, `aw`, the masks' stages, `open_bprime`,
/// `qconv_bcc[...]`, `qbridge`), [`Hooks::nonce_checked`] after an accepting range check,
/// [`Hooks::fresh_bank`] for each fresh bank of the masks' reserve, [`Hooks::note`] with the
/// masks' report.
///
/// **How to use.** `networked_party` implements it for its stage marks and result line and the
/// expected outcome of its nonce cheats. A hook gets shared access (`&self`); keep any state
/// behind a lock. A hook that returns `Err` ends the attempt with [`Error::Hook`].
///
/// **How it works.** The hooks see only public values: names, report lines, counts and costs
/// ([`BankSummary`], [`FreshBankSummary`]), never a share, a nonce or a triple, so a hook that
/// logs what it gets writes no secret. [`Hooks::main_bank_ready`] and [`Hooks::nonce_checked`]
/// can end the attempt. Observing secret values, and changing the member's state, are
/// `TestHooks` methods, compiled only into test builds.
pub trait Hooks {
    /// A named part of the preprocessing ended.
    fn stage(&self, name: &str) {
        let _ = name;
    }

    /// A step's report line (the masks' report).
    fn note(&self, text: &str) {
        let _ = text;
    }

    /// The main bank's generation is about to start.
    fn main_bank_starting(&self) {}

    /// The main bank was generated and its allocator built, before any material is taken. An
    /// `Err` ends the attempt.
    fn main_bank_ready(&self, bank: &BankSummary<'_>) -> Result<(), String> {
        let _ = bank;
        Ok(())
    }

    /// The member's nonce contribution was dealt; the range check starts.
    fn nonce_dealt(&self) {}

    /// The range check accepted. An `Err` ends the attempt.
    fn nonce_checked(&self) -> Result<(), String> {
        Ok(())
    }

    /// A fresh F_q bank was generated for the masks' reserve, for the mask phase `phase`. A
    /// line for the masks' report, if any.
    fn fresh_bank(&self, fresh: &FreshBankSummary, phase: &str) -> Option<String> {
        let _ = (fresh, phase);
        None
    }
}

/// The hooks that do nothing.
pub struct NoHooks;

impl Hooks for NoHooks {}

/// TEST-ONLY: calls of [`MemberSteps`] that change the member's own state, or see its secret
/// values, for a test. Only with the feature `fault-injection` or `test-deterministic`.
///
/// **What.** [`TestHooks::main_bank_fixture`] gets the member's new allocator before any
/// material is taken (to exercise its refusal rules or install a fault fixture);
/// [`TestHooks::contribution`] gets the member's sampled nonce contribution before it is dealt
/// (to set boundary values); [`TestHooks::nonce_dealt`] sees the dealt nonce, and
/// [`TestHooks::cleared`] the decomposition and the pass bits (for a test's exposure after the
/// run). All default to doing nothing.
///
/// **How to use.** `networked_party` implements it under its test profile (allocator controls
/// and `--alloc-cheat` fixtures, the boundary values of the nonce, the golden diagnostic and the
/// `--prefix` exposure) and passes it to [`MemberSteps::with_test_hooks`]. The measured path of a
/// production build has none.
///
/// **How it works.** The fixture is called right before [`Hooks::main_bank_ready`], the
/// contribution right after it is sampled, `nonce_dealt` right before [`Hooks::nonce_dealt`],
/// `cleared` after the clearance of every lane. The changes act on this member's own state
/// only: the contribution is then range-checked by every member like any other, and an
/// allocator fixture can only make this member refuse. They still change behaviour, and the
/// observers see shares and nonces, so the rule that tests stay out of protocol code
/// (CONTRIBUTING.md, "Code standards") keeps them out of production builds, like
/// [`StepFaults`].
#[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
pub trait TestHooks {
    /// The main bank was generated and its allocator built, before any material is taken; the
    /// allocator may be changed. An `Err` ends the attempt.
    fn main_bank_fixture(
        &self,
        bank: &BankSummary<'_>,
        allocator: &mut Allocator,
    ) -> Result<(), String> {
        let _ = (bank, allocator);
        Ok(())
    }

    /// The member's sampled nonce contribution (`values`, one per coefficient), before it is
    /// dealt; `lanes` are the coefficients the range check reads, in its order. `values` may be
    /// changed.
    fn contribution(&self, lanes: &[usize], values: &mut [u64]) {
        let _ = (lanes, values);
    }

    /// The member's view of the dealt nonce, before the range check.
    fn nonce_dealt(&self, dealt: &DealtNonce) {
        let _ = dealt;
    }

    /// The decomposition of `W` and the pass bits of the clearance, before the accept bit.
    fn cleared(&self, decomposition: &Decomposition, pass: &Wire) {
        let _ = (decomposition, pass);
    }
}

/// TEST-ONLY: a fault injector per step of [`MemberSteps`] (`None`: no faults in that step).
/// The main bank, the nonce (dealing and range check), the masks, the conversion (decomposition,
/// clearance, accept bit) and the bridge. The masked opening and a fresh bank of the reserve run
/// without faults. Only with the feature `fault-injection`.
#[cfg(any(test, feature = "fault-injection"))]
#[derive(Clone, Copy, Default)]
pub struct StepFaults<'a> {
    /// Faults of the main bank's generation.
    pub main_bank: Option<&'a (dyn FaultInjector + Sync)>,
    /// Faults of the nonce dealing and the range check.
    pub nonce: Option<&'a (dyn FaultInjector + Sync)>,
    /// Faults of the full-field masks.
    pub masks: Option<&'a (dyn FaultInjector + Sync)>,
    /// Faults of the decomposition, the clearance and the accept bit.
    pub conversion: Option<&'a (dyn FaultInjector + Sync)>,
    /// Faults of the GF(2^8) bridge.
    pub bridge: Option<&'a (dyn FaultInjector + Sync)>,
}

/// The steps of [`MemberSteps`] that may run with a fault injector.
#[derive(Clone, Copy)]
enum Part {
    MainBank,
    Nonce,
    Masks,
    Conversion,
    Bridge,
}

#[cfg(any(test, feature = "fault-injection"))]
impl<'a> StepFaults<'a> {
    /// The injector of `part`, if any.
    fn of(&self, part: Part) -> Option<&'a (dyn FaultInjector + Sync)> {
        match part {
            Part::MainBank => self.main_bank,
            Part::Nonce => self.nonce,
            Part::Masks => self.masks,
            Part::Conversion => self.conversion,
            Part::Bridge => self.bridge,
        }
    }
}

/// One member's preprocessing of one attempt (see the module documentation).
pub struct MemberSteps<'a, L: MlDsaLevel, T> {
    ctx: Ctx<'a, T>,
    public_key: &'a ThresholdPublicKey<L>,
    caller: Caller,
    randomness: Randomness,
    #[cfg(any(test, feature = "test-deterministic"))]
    streams: Option<&'a (dyn RandomStreams + Sync)>,
    hooks: &'a (dyn Hooks + Sync),
    #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
    test_hooks: Option<&'a (dyn TestHooks + Sync)>,
    options: Options,
    #[cfg(any(test, feature = "fault-injection"))]
    faults: StepFaults<'a>,
    nonce_params: NonceParams,
    lanes: Vec<usize>,
    allocator: Option<Mutex<Allocator>>,
    products_per_lane: Option<usize>,
}

impl<'a, L: MlDsaLevel, T: Transport> MemberSteps<'a, L, T> {
    /// The preprocessing of the attempt `caller` at the member of `ctx`, for `public_key`, in
    /// the measured configuration ([`Options::measured`]). Fails if the committee has no nonce
    /// bound (`NonceParams::for_level`) or the level has no commitment lanes.
    pub fn new(
        ctx: Ctx<'a, T>,
        public_key: &'a ThresholdPublicKey<L>,
        caller: Caller,
        randomness: Randomness,
    ) -> Result<Self, ProtocolError> {
        let nonce_params = NonceParams::for_level::<L>(ctx.committee_size())?;
        let options = Options::measured::<L>();
        let lanes = masked_opening::commitment_lanes::<L>(options.coordinates)?;
        Ok(Self {
            ctx,
            public_key,
            caller,
            randomness,
            #[cfg(any(test, feature = "test-deterministic"))]
            streams: None,
            hooks: &NoHooks,
            #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
            test_hooks: None,
            options,
            #[cfg(any(test, feature = "fault-injection"))]
            faults: StepFaults::default(),
            nonce_params,
            lanes,
            allocator: None,
            products_per_lane: None,
        })
    }

    /// The same preprocessing with `options`. Fails if `options.coordinates` is not a number
    /// of commitment lanes the level has.
    pub fn with_options(mut self, options: Options) -> Result<Self, ProtocolError> {
        self.lanes = masked_opening::commitment_lanes::<L>(options.coordinates)?;
        self.options = options;
        Ok(self)
    }

    /// TEST-ONLY: the same preprocessing with its private streams from `streams` instead of the
    /// [`Randomness`] given to [`MemberSteps::new`]. Only with the feature `test-deterministic`.
    #[cfg(any(test, feature = "test-deterministic"))]
    pub fn with_streams(mut self, streams: &'a (dyn RandomStreams + Sync)) -> Self {
        self.streams = Some(streams);
        self
    }

    /// The same preprocessing with `hooks` called at its step boundaries.
    pub fn with_hooks(mut self, hooks: &'a (dyn Hooks + Sync)) -> Self {
        self.hooks = hooks;
        self
    }

    /// TEST-ONLY: the same preprocessing with `test_hooks` changing the member's own state at
    /// their points. Only with the feature `fault-injection` or `test-deterministic`.
    #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
    pub fn with_test_hooks(mut self, test_hooks: &'a (dyn TestHooks + Sync)) -> Self {
        self.test_hooks = Some(test_hooks);
        self
    }

    /// TEST-ONLY: the same preprocessing with `faults` per step. Only with the feature
    /// `fault-injection`.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn with_faults(mut self, faults: StepFaults<'a>) -> Self {
        self.faults = faults;
        self
    }

    /// The coefficients of `w` each lane holds (the same at every member); the online part
    /// needs them (`attempt::OnlineSetup::lanes`).
    pub fn lanes(&self) -> &[usize] {
        &self.lanes
    }

    test_pub! {
        /// TEST-ONLY outside this crate: the attempt's allocator, once
        /// [`MemberSteps::generate_bank`] has made it. Through the lock a caller could take or
        /// change the member's material, so it is public only in a test build (the feature
        /// `test-deterministic`); a production caller reads the allocator through
        /// [`MemberSteps::allocator_summary`], [`MemberSteps::allocator_log`] and
        /// [`MemberSteps::allocator_sealed`], and the driver seals it
        /// (`AttemptSteps::seal_allocator`).
        pub fn allocator(&self) -> Result<&Mutex<Allocator>, Error> {
            self.allocator.as_ref().ok_or(Error::NoAllocator)
        }
    }

    /// The allocator's summary line (what was consumed, per bank; `Allocator::summary`). Fails
    /// with [`Error::NoAllocator`] before [`MemberSteps::generate_bank`].
    pub fn allocator_summary(&self) -> Result<String, Error> {
        Ok(self.lock_allocator()?.summary())
    }

    /// Every allocation so far, in order (`Allocator::log`). Fails with [`Error::NoAllocator`]
    /// before [`MemberSteps::generate_bank`].
    pub fn allocator_log(&self) -> Result<Vec<String>, Error> {
        Ok(self.lock_allocator()?.log().to_vec())
    }

    /// Whether the allocator is sealed and so refuses every further allocation
    /// (`Allocator::is_sealed`). Fails with [`Error::NoAllocator`] before
    /// [`MemberSteps::generate_bank`].
    pub fn allocator_sealed(&self) -> Result<bool, Error> {
        Ok(self.lock_allocator()?.is_sealed())
    }

    /// The allocator, locked.
    fn lock_allocator(&self) -> Result<std::sync::MutexGuard<'_, Allocator>, Error> {
        Ok(self.allocator()?.lock().expect("allocator lock poisoned"))
    }

    /// This member's evaluation point and id.
    fn me(&self) -> (u8, u32) {
        let id = self.ctx.my_id();
        (id as u8, id)
    }

    /// The private generator of `stream`.
    fn rng(&self, stream: Stream, extra: u64) -> ChaCha20Rng {
        let (caller, party) = (self.caller, self.me().1);
        #[cfg(any(test, feature = "test-deterministic"))]
        if let Some(streams) = self.streams {
            return streams.rng(caller, party, stream, extra);
        }
        self.randomness.rng(caller, party, stream, extra)
    }

    /// The context of `part`: the member's, with the step's fault injector if one is set.
    fn ctx_for(&self, part: Part) -> Ctx<'a, T> {
        #[cfg(any(test, feature = "fault-injection"))]
        if let Some(faults) = self.faults.of(part) {
            return self.ctx.with_faults(faults);
        }
        let _ = part;
        self.ctx
    }

    /// `count` F_q triples of the main bank for `phase`.
    fn fq_triples(&self, phase: &str, count: usize) -> Result<Vec<Triple>, Error> {
        let mut allocator = self.allocator()?.lock().expect("allocator lock poisoned");
        Ok(allocator.fq_triples(self.caller, 0, phase, self.me().0, count)?)
    }

    /// The first half of the preprocessing: generates the attempt's main bank, sized for the
    /// measured configuration, and installs the allocator (planned slices in bank 0, the masks'
    /// reserve in bank 1). Calls [`Hooks::main_bank_starting`] and [`Hooks::main_bank_ready`]
    /// (and, in a test build, `TestHooks::main_bank_fixture` right before it).
    pub async fn generate_bank(&mut self) -> Result<(), Error> {
        let plan = MainBank::plan(&self.sizing())?;
        let context = format!(
            "entry={}|attempt={}|bank=b0|role=main",
            self.caller.entry, self.caller.attempt
        );
        let request = BankRequest {
            gf_triples: plan.gf_triples,
            dabits: plan.dabits,
            fq_triples: plan.fq_triples,
            buckets: plan.buckets,
            check: self.options.bit_check,
            encoding: self.options.encoding,
            context: &context,
            first_round: MAIN_BANK_ROUND,
            chunk_bytes: self.options.chunk_bytes,
        };
        self.hooks.main_bank_starting();
        let mut rng = self.rng(Stream::MainBank, 0);
        let generated = bank::generate(self.ctx_for(Part::MainBank), &mut rng, &request).await?;
        let sizes = (
            generated.gf_triples.len(),
            generated.dabits.len(),
            generated.fq_triples.len(),
        );
        let report = generated.report.clone();
        let allocator = self.install(generated, &plan);
        let summary = BankSummary {
            plan: &plan,
            request: &request,
            report: &report,
            generated: sizes,
        };
        #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
        let allocator = self.bank_fixture(&summary, allocator)?;
        self.hooks.main_bank_ready(&summary).map_err(Error::Hook)?;
        self.allocator = Some(Mutex::new(allocator));
        self.products_per_lane = Some(plan.products_per_lane);
        Ok(())
    }

    /// TEST-ONLY: `allocator` after the test hooks' fixture, if any.
    #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
    fn bank_fixture(
        &self,
        summary: &BankSummary<'_>,
        mut allocator: Allocator,
    ) -> Result<Allocator, Error> {
        if let Some(test_hooks) = self.test_hooks {
            test_hooks
                .main_bank_fixture(summary, &mut allocator)
                .map_err(Error::Hook)?;
        }
        Ok(allocator)
    }

    /// The sizing input of the attempt's main bank.
    fn sizing(&self) -> SizingInput<'_> {
        SizingInput {
            coordinates: self.lanes.len(),
            checked_lanes: self.nonce_params.coefficients,
            committee_size: self.ctx.committee_size(),
            threshold: self.ctx.threshold(),
            nonce: &self.nonce_params,
            nonce_check: NonceCheck::FieldRange,
            full_field_masks: true,
            reserve_bits: self.options.reserve_bits,
            gamma2: L::GAMMA2 as u64,
            beta: L::BETA as u64,
        }
    }

    /// The allocator over `generated`: bank 0 holds the planned slices, bank 1 the reserve.
    fn install(&self, generated: bank::Bank, plan: &MainBank) -> Allocator {
        let mut planned = generated.fq_triples;
        let reserve = planned.split_off(planned.len() - plan.reserve_fq_triples);
        let main = allocator::Bank::new(generated.gf_triples, generated.dabits).with_fq(planned);
        let reserve_bank = allocator::Bank::new(vec![], vec![]).with_fq(reserve);
        Allocator::new(self.me().0, self.caller, vec![main, reserve_bank]).with_reserve_bank(1)
    }

    /// The second half of the preprocessing, on the bank of [`MemberSteps::generate_bank`]: the
    /// nonce and its range check, `[W] = A [Y]`, the masks, the masked opening, the
    /// decomposition and clearance, the bridge. What the online part needs.
    pub async fn prepare(&mut self) -> Result<Prepared, Error> {
        let products_per_lane = self.products_per_lane.ok_or(Error::NoAllocator)?;
        let nonce = self.nonce().await?;
        let commitment = self.commitment_share(&nonce);
        let masks = self.masks().await?;
        let opened = masked_opening::open_masked_commitment(
            self.ctx,
            &commitment,
            &masks.values,
            MASKED_OPENING_ROUND,
        )
        .await?;
        self.hooks.stage("open_bprime");
        let (decomposition, accept) = self
            .decompose_and_clear(products_per_lane, &opened, &masks.bits)
            .await?;
        let w1_bits = self.bridge(&decomposition).await?;
        Ok(Prepared::new(accept, w1_bits, nonce))
    }

    /// TEST-ONLY: `contribution` after the test hooks' change, if any.
    #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
    fn test_contribution(&self, lanes: &[usize], mut contribution: Vec<u64>) -> Vec<u64> {
        if let Some(test_hooks) = self.test_hooks {
            test_hooks.contribution(lanes, &mut contribution);
        }
        contribution
    }

    /// Deals this member's nonce contribution and runs the range check on every coefficient.
    /// The checked nonce.
    async fn nonce(&self) -> Result<CheckedNonce, Error> {
        let params = &self.nonce_params;
        let lanes = nonce::check_lanes(params.coefficients, params.coefficients)?;
        let rounds = NonceRounds::NETWORKED_RUN;
        let ctx = self.ctx_for(Part::Nonce);
        let mut rng = self.rng(Stream::Nonce, 0);
        let contribution = nonce::sample_contribution(params, &mut rng);
        #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
        let contribution = self.test_contribution(&lanes, contribution);
        let dealt =
            nonce::deal_contribution(ctx, &mut rng, &contribution, rounds.contribution).await?;
        #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
        if let Some(test_hooks) = self.test_hooks {
            test_hooks.nonce_dealt(&dealt);
        }
        self.hooks.nonce_dealt();
        self.hooks.stage("nonce_deal");
        let input = RangeCheckInput {
            params,
            lanes: &lanes,
            dealt: &dealt,
            rounds: &rounds,
        };
        let mut bit_rng = self.rng(Stream::NonceBits, 0);
        let (allocator, caller, point) = (self.allocator()?, self.caller, self.me().0);
        let mut triples = |phase: &str, count: usize| {
            let mut allocator = allocator.lock().expect("allocator lock poisoned");
            allocator
                .fq_triples(caller, 0, phase, point, count)
                .map_err(|e| e.to_string())
        };
        let hooks = self.hooks;
        let verdict = nonce::range_check(ctx, &mut bit_rng, &input, &mut triples, &mut |name| {
            hooks.stage(name)
        })
        .await?;
        match verdict {
            Verdict::Accept(checked) => {
                self.hooks.nonce_checked().map_err(Error::Hook)?;
                Ok(checked)
            }
            Verdict::Reject(rejection) => Err(Error::NonceRejected(rejection)),
        }
    }

    /// This member's shares of `W = A y` on the lanes, from its share of the checked nonce.
    fn commitment_share(&self, nonce: &CheckedNonce) -> Vec<u64> {
        let pooled = vector_of::<L>(nonce.pooled());
        let a = L::expand_a(&self.public_key.rho);
        let share = masked_opening::commitment_share::<L>(&a, &pooled, &self.lanes);
        self.hooks.stage("aw");
        share
    }

    /// The full-field masks of every lane, on the allocator's triples.
    async fn masks(&self) -> Result<masks::Masks, Error> {
        let mut source = AllocatorTriples { steps: self };
        let hooks = self.hooks;
        let ctx = self.ctx_for(Part::Masks);
        let masks = masks::full_field_masks(
            ctx,
            self.lanes.len(),
            &MaskRounds::NETWORKED_RUN,
            &mut source,
            &mut |name| hooks.stage(name),
        )
        .await?;
        self.hooks.note(&masks.report.to_string());
        Ok(masks)
    }

    /// The exact decomposition of `W = B' - R` and the clearance of every lane, then the opened
    /// accept bit. The decomposition and whether the attempt clears.
    async fn decompose_and_clear(
        &self,
        products_per_lane: usize,
        opened: &[u64],
        mask_bits: &[Vec<u64>],
    ) -> Result<(Decomposition, bool), Error> {
        let k = self.lanes.len();
        let plan = RoundPlan::NETWORKED_RUN;
        let triples = self.fq_triples("qconv", k * products_per_lane)?;
        let ctx = self.ctx_for(Part::Conversion);
        let mut circuit = LaneCircuit::new(BeaverMultiplier::new(ctx, triples), k, plan.circuit);
        let public = decompose::public_word(opened);
        let mask = decompose::shared_word(mask_bits)?;
        let decomposition =
            decompose::convert(&mut circuit, &public, &mask, L::GAMMA2 as u64).await?;
        let pass = clearance::lane_pass(
            &mut circuit,
            &decomposition,
            L::GAMMA2 as u64,
            L::BETA as u64,
        )
        .await?;
        circuit.check_all_triples_used()?;
        let circuit_rounds = circuit.rounds();
        #[cfg(any(test, feature = "fault-injection", feature = "test-deterministic"))]
        if let Some(test_hooks) = self.test_hooks {
            test_hooks.cleared(&decomposition, &pass);
        }
        let tree = self.fq_triples("qtree", clearance::tree_triples(k))?;
        let accept = clearance::accept_bit(ctx, &pass, tree, plan).await?;
        self.hooks.stage(&format!("qconv_bcc[products_per_lane={products_per_lane},rounds={circuit_rounds},tree_rounds={}]", accept.tree_rounds));
        Ok((decomposition, accept.value == 1))
    }

    /// The bits of `w1` from F_q to GF(2^8) through the allocator's daBits: per lane, this
    /// member's GF(2^8) shares of the bits, least significant first.
    async fn bridge(&self, decomposition: &Decomposition) -> Result<Vec<Vec<u8>>, Error> {
        let bits = decompose::high_bits(L::GAMMA2 as u64)? * self.lanes.len();
        let (binary, field) = {
            let mut allocator = self.allocator()?.lock().expect("allocator lock poisoned");
            allocator.dabits(self.caller, 0, "qbridge", self.me().0, bits)?
        };
        let triples = self.fq_triples("qbridge_mul", bits)?;
        let dabits = DaBits {
            binary: &binary,
            field: &field,
        };
        let shares = bridge::to_binary(
            self.ctx_for(Part::Bridge),
            &decomposition.high,
            dabits,
            &triples,
            BridgeRounds::NETWORKED_RUN,
        )
        .await?;
        self.hooks.stage("qbridge");
        Ok(shares
            .iter()
            .map(|lane| lane.iter().map(|bit| bit.value).collect())
            .collect())
    }
}

/// The coefficients `values` (flat, `poly * N + coefficient`) as a vector of `L`.
fn vector_of<L: MlDsaLevel>(values: &[u32]) -> L::S1Vec {
    let mut vector = L::s1_zero();
    for (c, &value) in values.iter().enumerate() {
        vector.poly_mut(c / N).coeffs[c % N] = value;
    }
    vector
}

/// The masks' source of F_q triples: planned slices of the main bank, or the reserve, with a
/// fresh bank generated on a reserve shortage (`protocol::allocator::refill::take_fq_triples`).
/// A fresh bank runs on the member's context without faults.
struct AllocatorTriples<'s, 'a, L: MlDsaLevel, T> {
    steps: &'s MemberSteps<'a, L, T>,
}

impl<L: MlDsaLevel, T: Transport> MaskTripleSource for AllocatorTriples<'_, '_, L, T> {
    async fn take(&mut self, request: TripleRequest<'_>) -> Result<TakenTriples, String> {
        let steps = self.steps;
        let allocator = steps.allocator().map_err(|e| e.to_string())?;
        let fq_request = FqRequest {
            caller: steps.caller,
            phase: request.phase,
            point: steps.me().0,
            count: request.count,
            from_reserve: request.from_reserve,
        };
        let rng_for = |first_round: Round| steps.rng(Stream::FreshBank, first_round);
        let (triples, fresh) = refill::take_fq_triples(
            allocator,
            steps.ctx,
            steps.options.encoding,
            &fq_request,
            rng_for,
        )
        .await
        .map_err(|e| e.to_string())?;
        let note = fresh.as_ref().and_then(|fresh| {
            steps
                .hooks
                .fresh_bank(&FreshBankSummary::of(fresh), request.phase)
        });
        Ok(TakenTriples { triples, note })
    }
}

impl<L: MlDsaLevel, T: Transport> AttemptSteps<L> for MemberSteps<'_, L, T> {
    type Error = Error;

    async fn preprocess(&mut self) -> Result<Option<Prepared>, Error> {
        self.generate_bank().await?;
        self.prepare().await.map(Some)
    }

    fn seal_allocator(&mut self, caller: Caller) -> Result<String, Error> {
        Ok(self.lock_allocator()?.seal(caller)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use talus_core::level::MlDsa65;

    #[test]
    fn the_measured_options_are_the_networked_runs_defaults() {
        let options = Options::measured::<MlDsa65>();
        assert_eq!(options.coordinates, MlDsa65::K * N);
        assert_eq!(
            (options.encoding, options.bit_check),
            (Encoding::Paper, BitCheck::Aggregate)
        );
        assert_eq!((options.chunk_bytes, options.reserve_bits), (4 << 20, 64));
    }

    #[test]
    fn the_randomness_streams_are_those_of_randomness() {
        let caller = Caller {
            entry: 3,
            attempt: 1,
        };
        let seeded = Randomness::Seeded(7);
        let streams: &dyn RandomStreams = &seeded;
        let mut a = streams.rng(caller, 2, Stream::Nonce, 0);
        let mut b = seeded.rng(caller, 2, Stream::Nonce, 0);
        assert_eq!(
            rand::RngCore::next_u64(&mut a),
            rand::RngCore::next_u64(&mut b)
        );
    }
}

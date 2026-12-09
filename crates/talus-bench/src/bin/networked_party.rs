//! End-to-end networked TALUS signing party (ML-DSA-65 by default, `--level 44 | 65 | 87`; the
//! committee `n`, the threshold `T` and the signing subset `S` from the configuration), built on
//! the library's protocol modules where they exist.
//!
//! **What.** One process per party runs the same pipeline as the frozen paper harness
//! `e2e_v651_tags`: nonce dealing and its range check, A*Y, full-field masks, the opening of
//! B', the exact decomposition and clearance, the GF(2^8) bridge of `w1`, the Round-1 entry,
//! both online rounds, aggregation and FIPS 204 verification, and the repeat request. On the
//! measured path every one of these steps runs in `talus_mpc::protocol` over the mesh's
//! `Transport` implementation (the map is in `docs/ARCHITECTURE.md`), and so do the allocation
//! of the preprocessing material with its sizing and refill rule (`protocol::allocator`) and
//! the durable one-use ledger (`talus_mpc::durable_ledger`). The order of an attempt is the
//! library's driver, `talus_mpc::attempt::run`: preprocessing, the clearance gate, the entry,
//! the sealing of the allocator, the ledgers (key context and the combination of the durable
//! and the in-memory ledger), round 1, round 2. On the measured path the preprocessing is the
//! library's, `talus_mpc::preprocessing::MemberSteps` (the code the quick start and the library
//! goldens run), driven with this run's options and hooks (stage marks, result-line fields)
//! and, in a test build, its seed rules, test hooks (allocator controls and fixtures, boundary
//! values of the nonce, the values of the test exposures) and fault switches. This file holds
//! the process plumbing (arguments, configuration, mesh), the hooks, the repeat request after
//! the driver, and the output lines. The test variants of the nonce check and the masks
//! (`--ncheck masked`, `dp`, `--kn` below 1280, `--ncheck-only`; `--mask-mode five`, `dabit2`
//! with `--qmask false`), with the bank and nonce steps they run on, and the test fixtures and
//! exposures (`--prefix`, `--qcirc-selftest`, the allocator controls, the golden diagnostic,
//! the durable ledger's probe `--ledger-probe` with `--probe-fault`)
//! are in `networked_party/test_paths.rs`, compiled only with the feature `test-deterministic`:
//! a default build contains only the measured path.
//!
//! **How to use.** As `e2e_v651_tags` (same arguments, same output lines, same transcript
//! recorder), with three exceptions. The defaults are the measured configuration (`--k 1536
//! --kn 1280 --ncheck nq --qmask --gate field --mask-mode dabit2 --bit-check agg`), so a run
//! needs only the deployment arguments and `--profile`; `--qmask false` selects the mask test
//! variants. The conversion runs only on F_q masks: a run with `--qmask false` stops before the
//! conversion with an error. Without the feature `fault-injection`, a nonce check that gives no
//! `CheckedNonce` (`--ncheck masked | dp`, `--kn` below 1280) is refused before the mesh is set
//! up; in a build with it, `--kn` below 1280 runs only with `--qmask false` or `--ncheck-only`.
//! The deterministic test profile (`--profile test-deterministic`, the frozen harness's fixed
//! seeds) and the test variants and fixtures exist only in a build with the TEST-ONLY feature
//! `test-deterministic` (enabled by `raw-transcript` and `fault-injection`); a default build runs
//! only `--profile os-model` on the measured path. Under the test profile it reproduces the
//! harness golden transcript byte for byte (`crates/talus-bench/tests/harness_golden.rs`,
//! `library_path_golden_mldsa65_3of5`).
//!
//! **Feature builds.** Cargo unifies features per package build, so a build of `talus-bench`
//! with `--all-features` (or with `fault-injection`, `raw-transcript` or `test-deterministic`)
//! gives this binary the test profile, the test variants and fixtures, the public test steps of
//! talus-mpc and, with `unvalidated-params`, the committee override. The fault switches stay
//! refused here in every build (only `networked_party_faults` accepts them), and every test
//! path still has to be chosen at run time (`--profile` has no default; `os-model` refuses them
//! all). A binary from such a build is a test binary: build a deployed binary with the default
//! features only (CI's production-feature check covers the default feature tree).
//!
//! **How it works.** See the frozen harness's documentation for the pipeline and for the
//! disclosed test-only parts (fixed test key, test fault switches, test variants), which apply
//! here unchanged. Output-line labels and domain-separation tags (`V535 PARTY`, `v535`, ...)
//! are kept so that the same scripts and tests parse both binaries.
//!
//! **Committee.** `n` and `T` come from the configuration file (`[committee] parties`,
//! `threshold`), `S` from `--signing-set`, else from the configuration's `signing_set`, else the
//! `T` smallest ids; the first member of `S` is the coordinator. The parameter set is `--level`
//! (default 65); the configuration's `[committee] level` must name the same one. The library
//! refuses every committee whose security parameters are not derived
//! (`talus_mpc::protocol::committee`: ML-DSA-65 with `n = 2T - 1` for `T = 2, 3, 5, 10`; only
//! `(5, 3)` has measured evidence; no committee at ML-DSA-44 or ML-DSA-87), and so does this
//! binary, up front. The default `--k` and `--kn` are the full dimensions of the level. A build with the TEST-ONLY feature `unvalidated-params` accepts
//! `--unvalidated-params`, which runs any committee of the right shape with the parameters the
//! rules give for it: a functional test, never a signing service. The test
//! fixtures and fault switches act through parties derived from the committee and `S`
//! (`Roles`); at `(5, 3)` with `S = {1, 2, 3}` they are the frozen harness's.

use std::collections::HashMap;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use anyhow::{anyhow, bail, ensure, Context, Result};
use clap::Parser;
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use tokio::net::TcpListener;

use talus_bench::bank_note::{bank_note, fresh_note};
use talus_bench::net_config::DeploymentConfig;
use talus_bench::net_mesh::Party;
use talus_bench::transcript::Recording;
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::types::ThresholdPublicKey;
use talus_mpc::attempt::{
    self, AttemptEnd, AttemptSteps, LedgerSetup, MemberLedgers, OnlineRounds, OnlineSetup,
    Prepared, Step,
};
use talus_mpc::durable_ledger::{self as ledger, Scheme};
use talus_mpc::keygen::dealer_free_keygen;
use talus_mpc::keygen::MpcSignerState;
#[cfg(feature = "fault-injection")]
use talus_mpc::preprocessing::StepFaults;
use talus_mpc::preprocessing::{
    self as member_preprocessing, BankSummary, FreshBankSummary, Hooks, MemberSteps, Options,
    Randomness,
};
#[cfg(feature = "test-deterministic")]
use talus_mpc::preprocessing::{RandomStreams, Stream, MAIN_BANK_ROUND};
use talus_mpc::protocol::allocator::{Allocator, Caller};
use talus_mpc::protocol::bank::{BitCheck, Encoding, HashCounts};
#[cfg(feature = "test-deterministic")]
use talus_mpc::protocol::decompose::Decomposition;
#[cfg(feature = "test-deterministic")]
use talus_mpc::protocol::lanes::Wire;
use talus_mpc::protocol::masked_opening;
#[cfg(feature = "fault-injection")]
use talus_mpc::protocol::nonce;
#[cfg(feature = "test-deterministic")]
use talus_mpc::protocol::nonce::DealtNonce;
use talus_mpc::protocol::nonce::NonceParams;
use talus_mpc::protocol::online::repeat::{self, RepeatInput, RepeatRounds};
use talus_mpc::protocol::online::round1::{Round1Outcome, Round1Result};
use talus_mpc::protocol::online::round2::{Round2Outcome, Round2Result};
use talus_mpc::protocol::online::signing_set;
use talus_mpc::protocol::online::AggregateOutcome;
use talus_mpc::protocol::{committee, Ctx};

// Bank generation (verified Beaver triples and daBits) runs in talus_mpc::protocol::bank, the
// allocation of the material, the main bank's sizing and the refill rule in
// talus_mpc::protocol::allocator. This binary holds the run's one allocator.

/// The transport of the library's steps: the mesh party, with its sends recorded in the
/// party's transcript (`talus_bench::transcript`; nothing is recorded unless the recorder is on).
type Net<'a> = Recording<'a, Party>;

/// The test variants and the test fixtures of this binary (see that file). Only in a build with
/// the feature `test-deterministic`, the only build with the test profile they run under.
#[cfg(feature = "test-deterministic")]
#[path = "networked_party/test_paths.rs"]
mod test_paths;

/// A build without the feature `test-deterministic` has only the measured path under `--profile
/// os-model`, which refuses every test variant and test fixture before the mesh is set up
/// (`check_os_model_arguments`). These entry points refuse them again; the golden diagnostic is off,
/// as it always is under `os-model`.
#[cfg(not(feature = "test-deterministic"))]
mod test_paths {
    use super::*;

    /// Why a default build has no test variant or fixture.
    const TEST_PATHS_ONLY_IN_TEST_BUILD: &str = "the test variants and test fixtures of networked_party exist only in a build with the feature test-deterministic (TEST-ONLY)";

    /// The test variants' allocator: none in a default build.
    pub(super) fn allocator() -> Result<&'static std::sync::Mutex<Allocator>> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// `--ledger-probe`: refused in a default build.
    pub(super) fn ledger_probe<L: PartyLevel>(_: &Cli, _: &str) -> Result<()> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// `--qcirc-selftest`: refused in a default build.
    pub(super) async fn q_selftest<L: PartyLevel>() -> Result<()> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// A test variant of the preprocessing: refused in a default build.
    pub(super) async fn variant_preprocessing<L: PartyLevel>(
        _: &Run<'_, L>,
        _: &mut Vec<String>,
        _: &mut Option<Measures>,
    ) -> Result<Option<Prepared>> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// `--prefix`: refused in a default build.
    pub(super) async fn cleared_exposure<L: PartyLevel>(
        _: &PartyHooks<'_, '_, L>,
        _: bool,
    ) -> Result<(Vec<u64>, Vec<u8>, u8)> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// `--prefix`: refused in a default build.
    #[allow(clippy::too_many_arguments)]
    pub(super) async fn prefix_fixture<L: PartyLevel>(
        _: &Run<'_, L>,
        _: &Prepared,
        _: Option<(Vec<u64>, Vec<u8>, u8)>,
        _: &Measures,
        _: &Nonce<L>,
        _: &MemberSteps<'_, L, Net<'_>>,
        _: &mut Vec<String>,
    ) -> Result<()> {
        bail!("{TEST_PATHS_ONLY_IN_TEST_BUILD}")
    }

    /// The golden diagnostic: off, as under `--profile os-model` in a test build.
    pub(super) async fn golden_diagnostic<L: PartyLevel>(
        _: &Run<'_, L>,
        _: &Nonce<L>,
        _: Option<&<L as MlDsaLevel>::S2Vec>,
    ) -> Result<String> {
        Ok(String::from("golden=disabled-in-os-model"))
    }
}

// Process statistics for the measurement lines (`*_cpu_s`, `*_peak_MB`). They do not affect the
// protocol. Windows: Win32 GetProcessTimes / K32GetProcessMemoryInfo (the measured builds).
#[cfg(windows)]
#[repr(C)]
struct FileTime {
    lo: u32,
    hi: u32,
}
#[cfg(windows)]
#[repr(C)]
struct MemCounters {
    cb: u32,
    faults: u32,
    peak_ws: usize,
    ws: usize,
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    pf: usize,
    peak_pf: usize,
}
#[cfg(windows)]
extern "system" {
    fn GetCurrentProcess() -> isize;
    fn GetProcessTimes(
        h: isize,
        c: *mut FileTime,
        e: *mut FileTime,
        k: *mut FileTime,
        u: *mut FileTime,
    ) -> i32;
    fn K32GetProcessMemoryInfo(h: isize, m: *mut MemCounters, cb: u32) -> i32;
}
#[cfg(windows)]
fn cpu_s() -> f64 {
    let z = || FileTime { lo: 0, hi: 0 };
    let (mut c, mut e, mut k, mut u) = (z(), z(), z(), z());
    unsafe {
        GetProcessTimes(GetCurrentProcess(), &mut c, &mut e, &mut k, &mut u);
    }
    let f = |t: &FileTime| (((t.hi as u64) << 32) | t.lo as u64) as f64 * 1e-7;
    f(&k) + f(&u)
}
#[cfg(windows)]
fn peak_mb() -> f64 {
    let mut m = MemCounters {
        cb: std::mem::size_of::<MemCounters>() as u32,
        faults: 0,
        peak_ws: 0,
        ws: 0,
        a: 0,
        b: 0,
        c: 0,
        d: 0,
        pf: 0,
        peak_pf: 0,
    };
    unsafe {
        K32GetProcessMemoryInfo(GetCurrentProcess(), &mut m, m.cb);
    }
    m.peak_ws as f64 / 1048576.0
}
/// Other platforms: process user + system CPU time from `/proc/self/stat` (fields 14 and 15, in
/// clock ticks of USER_HZ = 100) where it exists, else 0.0.
#[cfg(not(windows))]
fn cpu_s() -> f64 {
    let read = || -> Option<f64> {
        let s = std::fs::read_to_string("/proc/self/stat").ok()?;
        let f: Vec<&str> = s.rsplit_once(')')?.1.split_whitespace().collect();
        let (ut, st): (f64, f64) = (f.get(11)?.parse().ok()?, f.get(12)?.parse().ok()?);
        Some((ut + st) / 100.0)
    };
    read().unwrap_or(0.0)
}
/// Other platforms: peak resident set size (`VmHWM` in `/proc/self/status`) where it exists, else 0.0.
#[cfg(not(windows))]
fn peak_mb() -> f64 {
    let read = || -> Option<f64> {
        let s = std::fs::read_to_string("/proc/self/status").ok()?;
        let kb: f64 = s
            .lines()
            .find(|l| l.starts_with("VmHWM:"))?
            .split_whitespace()
            .nth(1)?
            .parse()
            .ok()?;
        Some(kb / 1024.0)
    };
    read().unwrap_or(0.0)
}

/// Seed rule of the private generator of a bank generation run (deterministic test profile):
/// `GEN_SEED ^ ((index + 1) << 24) ^ first_round`; `FRESH_SEED` for a fresh F_q bank.
#[cfg(feature = "test-deterministic")]
const GEN_SEED: u64 = 0x590;
#[cfg(feature = "test-deterministic")]
const FRESH_SEED: u64 = 0x618;
/// The bit-check mode of every bank of this run, set once from `--bit-check`.
static BIT_CHECK: std::sync::OnceLock<BitCheck> = std::sync::OnceLock::new();
fn bit_check() -> BitCheck {
    *BIT_CHECK.get().unwrap_or(&BitCheck::PerWitness)
}
/// The hash encoding of the banks: the paper's under os-model, the test encoding otherwise.
fn bank_encoding() -> Encoding {
    if os_randomness() {
        Encoding::Paper
    } else {
        Encoding::Test
    }
}
/// Adds a bank run's hash evaluations to the process counters of the result line.
fn add_hash_counts(c: &HashCounts) {
    let add = |s: &std::sync::atomic::AtomicU64, v: u64| {
        s.fetch_add(v, std::sync::atomic::Ordering::SeqCst);
    };
    add(&HASH_CONTEXTS, c.context);
    add(&HASH_COMMITMENTS, c.commitments);
    add(&HASH_EXPANSIONS, c.expansions);
    add(&HASH_PERMUTATION_REEVALUATIONS, c.permutation_reevaluations);
    add(&HASH_VALID_DIGESTS, c.valid_digests);
}
/// Which bank run a context is for: the chunk switch acts on the main bank only (as in the
/// frozen harness, whose refill batches pass no chunk fault).
#[cfg(feature = "test-deterministic")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum BankFaultScope {
    MainBank,
    RefillBatch,
}

/// The protocol context of a bank run, with this run's fault switches when built with them.
#[cfg(feature = "test-deterministic")]
fn bank_ctx<'a, L: PartyLevel>(
    net: &'a Net<'a>,
    t: usize,
    scope: BankFaultScope,
) -> Result<Ctx<'a, Net<'a>>> {
    let ctx = protocol_ctx::<L>(net, t)?;
    #[cfg(feature = "fault-injection")]
    let ctx = ctx.with_faults(fault_switches::bank(scope));
    #[cfg(not(feature = "fault-injection"))]
    let _ = scope;
    Ok(ctx)
}
/// Whether this run was started with `--unvalidated-params` (TEST-ONLY; set once in
/// `load_deployment`, only in a build with the feature `unvalidated-params`).
static UNVALIDATED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The protocol context of every library step of this run at the parameter set `L`:
/// `Ctx::new`, which refuses a committee whose parameters are not derived, or, after
/// `--unvalidated-params` in a build with that feature, `Ctx::unvalidated`.
fn protocol_ctx<'a, L: PartyLevel>(net: &'a Net<'a>, t: usize) -> Result<Ctx<'a, Net<'a>>> {
    #[cfg(feature = "unvalidated-params")]
    if UNVALIDATED.load(std::sync::atomic::Ordering::SeqCst) {
        return Ok(Ctx::unvalidated(net, t)?);
    }
    Ok(Ctx::new(net, t, committee::Level::of::<L>()?)?)
}

/// A parameter set this binary runs: an `MlDsaLevel` whose vectors and matrix can be shared
/// between the run's threads (the hooks of the library's preprocessing are `Sync`). Every
/// parameter set of talus-core is one.
trait PartyLevel:
    MlDsaLevel<S1Vec: Send + Sync, S2Vec: Send + Sync, AMatrix: Send + Sync, CTilde: Send + Sync>
    + Send
    + Sync
    + 'static
{
}

impl<L> PartyLevel for L where
    L: MlDsaLevel<
            S1Vec: Send + Sync,
            S2Vec: Send + Sync,
            AMatrix: Send + Sync,
            CTilde: Send + Sync,
        > + Send
        + Sync
        + 'static
{
}

/// Test fault switches that act through the library's `FaultInjector` (only with the
/// `fault-injection` feature): `--cheat n_*` in the nonce step, `--chunk-cheat` and
/// `--agg-fault` in bank generation, `--qcheat` in the masks and the bridge,
/// `--conversion-fault` in the decomposition and clearance of step 6, `--entry-cheat`,
/// `--req-cheat` and `--r1-cheat` in the entry and online round 1.
#[cfg(feature = "fault-injection")]
mod fault_switches {
    use std::sync::OnceLock;
    use talus_core::params::Q;
    use talus_core::sharing::PartyId;
    use talus_mpc::boolean::{gf_inv, gf_mul};
    use talus_mpc::protocol::bridge::BridgeRounds;
    use talus_mpc::protocol::masks::{smallest_non_square, MaskRounds};
    use talus_mpc::protocol::online::SigningRequest;
    use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};

    /// The switches, set once from the command line, and the parties they act through.
    pub struct Switches {
        pub chunk: String,
        pub agg: String,
        pub conversion: String,
        pub nonce: String,
        pub mask: String,
        pub bridge: bool,
        pub entry: String,
        pub request: String,
        pub reveal: String,
        pub roles: super::Roles,
    }
    pub static SWITCHES: OnceLock<Switches> = OnceLock::new();
    static MAIN: OnceLock<BankFaults> = OnceLock::new();
    static REFILL: OnceLock<BankFaults> = OnceLock::new();
    static CONVERSION: OnceLock<ConversionFault> = OnceLock::new();
    static NONCE: OnceLock<NonceFaults> = OnceLock::new();
    static MASKS: OnceLock<MaskFaults> = OnceLock::new();
    static BRIDGE: OnceLock<BridgeFaults> = OnceLock::new();
    static ROUND1: OnceLock<Round1Faults> = OnceLock::new();

    /// Bank generation faults: `dup` / `trunc` (the first party's chunks of the claims flight)
    /// and `badd` (the first party's first relation bit) / `zsplit` (the last party's aggregate
    /// value to the first party).
    pub struct BankFaults {
        chunk: String,
        agg: String,
        first: PartyId,
        last: PartyId,
    }

    impl FaultInjector for BankFaults {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let (first, last) = (self.first, self.last);
            match (point, party, target) {
                (
                    FaultPoint::Chunk,
                    p,
                    FaultTarget::Chunks {
                        flight: "dabit|claims",
                        frames,
                        ..
                    },
                ) if p == first => match self.chunk.as_str() {
                    "dup" if frames.len() > 1 => {
                        frames[1].offset = 0;
                        frames[1].data = frames[0].data.clone();
                    } // chunk 0 re-sent at index 1
                    "trunc" => {
                        if let Some(last) = frames.last_mut() {
                            last.data.pop();
                        }
                    } // last byte dropped
                    _ => {}
                },
                (FaultPoint::AggregateCheck, p, FaultTarget::Bytes(d))
                    if p == first && self.agg == "badd" =>
                {
                    d[0] ^= 1
                } // one wrong public d
                (FaultPoint::AggregateCheck, p, FaultTarget::Message { to, payload })
                    if p == last && to == first && self.agg == "zsplit" =>
                {
                    let v = u32::from_le_bytes(payload[..4].try_into().expect("aggregate value")); // wrong Z_q to party 1 only
                    payload[..4].copy_from_slice(&((v + 1) % Q).to_le_bytes());
                }
                _ => {}
            }
        }
    }

    /// `--conversion-fault skew`: the last party adds 1 to the first share it sends in every
    /// checked opening of the step-6 circuit (decomposition, clearance, AND tree, accept bit).
    pub struct ConversionFault {
        skew: bool,
        last: PartyId,
    }

    impl FaultInjector for ConversionFault {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            if let (true, FaultPoint::ConversionOpening, FaultTarget::Field(v)) =
                (self.skew, point, target)
            {
                if party == self.last {
                    v[0] = (v[0] + 1) % u64::from(Q);
                }
            }
        }
    }

    /// The nonce cheats `--cheat n_*` (the harness's switches, same effect): the last party
    /// (and for the cancelling pairs the one before it) changes its contribution on the first
    /// checked lanes (`n_lo`, `n_hi`, `n_wrap`, `n_cancel`), its shares (`n_badshare`: party 1's
    /// share of lane 0 off the polynomial; `n_cancelpoly`: shares of `+-777 x^3` added by the
    /// last two parties) or its dealt bits (`n_maskmis`: bit 0 of lane 0 flipped; `n_qbit2`,
    /// `n_qbitm1`: two bits of lane 1 replaced by non-bits with the same weighted sum). In the
    /// harness's committee of 5 these are parties 5 and 4.
    pub struct NonceFaults {
        cheat: String,
        lanes: [usize; 2],
        bound: u64,
        width: usize,
        n: usize,
        alpha: u64,
        last: PartyId,
        second_last: PartyId,
    }

    impl NonceFaults {
        fn centred(v: i64) -> u64 {
            let q = i64::from(Q);
            ((v % q + q) % q) as u64
        }

        fn contribution(&self, party: PartyId, v: &mut [u64]) {
            let (l0, l1, b) = (self.lanes[0], self.lanes[1], self.bound as i64);
            let (last, second_last) = (party == self.last, party == self.second_last);
            match self.cheat.as_str() {
                "n_lo" if last => v[l0] = Self::centred(-b),
                "n_hi" if last => v[l0] = Self::centred(b + 1),
                "n_wrap" if last => {
                    v[l0] = u64::from(Q).div_ceil(2);
                    v[l1] = u64::from(Q) - 1;
                }
                "n_cancel" if second_last => v[l0] = Self::centred(b + 1000),
                "n_cancel" if last => v[l0] = Self::centred(-b - 999),
                _ => {}
            }
        }

        fn shares(&self, party: PartyId, s: &mut [u64]) {
            let q = u64::from(Q);
            let row = self.lanes[0] * self.n; // shares of lane 0's coefficient, party p at row + p - 1
            let (last, second_last) = (party == self.last, party == self.second_last);
            match self.cheat.as_str() {
                "n_badshare" if last => s[row] = (s[row] + 1) % q,
                "n_cancelpoly" if last || second_last => {
                    for p in 0..self.n {
                        let x = (p + 1) as u64;
                        let e = 777 * x % q * x % q * x % q;
                        s[row + p] = if second_last {
                            (s[row + p] + e) % q
                        } else {
                            (s[row + p] + q - e) % q
                        };
                    }
                }
                _ => {}
            }
        }

        /// `--ncheck masked` only: `n_maskmis` deals the last party's first mask word as
        /// `R + alpha`.
        fn mask_word(&self, party: PartyId, w: &mut [u64]) {
            if party == self.last && self.cheat == "n_maskmis" {
                w[0] = (w[0] + self.alpha) % u64::from(Q);
            }
        }

        /// `--ncheck dp` only: `n_maskmis` deals the last party's first word as `sigma` with bit
        /// 0 flipped. The bit-decomposition switches `n_qbit2`, `n_qbitm1` belong to the nq check
        /// (`bits`) and leave the dp words alone, as in the frozen harness.
        pub fn sigma_word(&self, party: PartyId, w: &mut [u64]) {
            if party == self.last && self.cheat == "n_maskmis" {
                w[0] ^= 1;
            }
        }

        fn bits(&self, party: PartyId, b: &mut [u64]) {
            let w = self.width; // lane 1's bits start at index w
            if party != self.last {
                return;
            }
            match self.cheat.as_str() {
                "n_maskmis" => b[0] ^= 1,
                "n_qbit2" => {
                    assert!(b[w + 3] == 0 && b[w + 4] == 1, "n_qbit2 fixture pattern");
                    b[w + 3] = 2;
                    b[w + 4] = 0;
                }
                "n_qbitm1" => {
                    assert!(b[w] == 1 && b[w + 1] == 0, "n_qbitm1 fixture pattern");
                    b[w] = u64::from(Q) - 1;
                    b[w + 1] = 1;
                }
                _ => {}
            }
        }
    }

    impl FaultInjector for NonceFaults {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            match (point, target) {
                (FaultPoint::NonceContribution, FaultTarget::Field(v)) => {
                    self.contribution(party, v)
                }
                (FaultPoint::NonceShares, FaultTarget::Field(s)) => self.shares(party, s),
                (FaultPoint::NonceBits, FaultTarget::Field(b)) => self.bits(party, b),
                (FaultPoint::MaskBoolean, FaultTarget::Field(w)) => self.mask_word(party, w),
                _ => {}
            }
        }
    }

    /// The mask switches `--qcheat` (the harness's, same effect): `q_sqbad` (the last party adds
    /// 1 to its first share of the first opened square), `q_s0` and `q_nonsq` (every party sets
    /// the first opened square to 0, or multiplies the second by a non-square), `q_mref` (the
    /// first coordinate of selection round 0 takes the refill path).
    pub struct MaskFaults {
        cheat: String,
        last: PartyId,
    }

    /// The round of the first square opening of the masks (the harness's `tag == "r0"` fixtures).
    const FIRST_SQUARE_OPENING: u64 = MaskRounds::NETWORKED_RUN.squares + 1;

    impl FaultInjector for MaskFaults {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let FaultTarget::FieldAt {
                round: FIRST_SQUARE_OPENING,
                values,
            } = target
            else {
                return;
            };
            let q = u64::from(Q);
            match (point, party, self.cheat.as_str()) {
                (FaultPoint::BitGeneration, p, "q_sqbad") if p == self.last => {
                    values[0] = (values[0] + 1) % q
                }
                (FaultPoint::OpenedSquares, _, "q_s0") => values[0] = 0,
                (FaultPoint::OpenedSquares, _, "q_nonsq") => {
                    values[1] = values[1] * smallest_non_square() % q
                }
                _ => {}
            }
        }

        fn force_branch(&self, point: FaultPoint, _party: PartyId) -> bool {
            point == FaultPoint::MaskRefill && self.cheat == "q_mref"
        }
    }

    /// The bridge switch `--qcheat q_dbad` (the harness's, same effect): the last party adds 1 to
    /// the first share of `d = x XOR r` it sends in the bridge's opening.
    pub struct BridgeFaults {
        bad_delta: bool,
        last: PartyId,
    }

    /// The round of the bridge's opening of `d`.
    const DELTA_OPENING: u64 = BridgeRounds::NETWORKED_RUN.deltas;

    impl FaultInjector for BridgeFaults {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            if let (
                true,
                FaultPoint::BitGeneration,
                FaultTarget::FieldAt {
                    round: DELTA_OPENING,
                    values,
                },
            ) = (self.bad_delta, point, target)
            {
                if party == self.last {
                    values[0] = (values[0] + 1) % u64::from(Q);
                }
            }
        }
    }

    /// The entry, request and Round-1 switches (the harness's, same effect): `--entry-cheat
    /// cor_nonbit` (the last member of `S` commits to a row whose reconstruction at position 0
    /// is a non-bit), `--req-cheat msg | sid | quorum` (the coordinator's request names another
    /// message, session id or signing set), `--r1-cheat tag | leaf` (the second member of `S`
    /// sends a reveal with a wrong `mu`, or one changed row byte). With `S = {1, 2, 3}` these are
    /// parties 3, 1 and 2, and the other signing set is `{1, 2, 4}`.
    pub struct Round1Faults {
        entry: String,
        request: String,
        reveal: String,
        roles: super::Roles,
    }

    /// Byte offsets in an encoded reveal: `mu` after the session id, the row after `mu` and its
    /// length prefix.
    const REVEAL_MU: usize = 32;
    const REVEAL_ROW: usize = 32 + 64 + 8;

    impl Round1Faults {
        fn alter_request(&self, payload: &mut Vec<u8>) {
            if self.request == "none" {
                return;
            }
            let mut request = SigningRequest::decode(payload).expect("own request");
            match self.request.as_str() {
                "msg" => request.message = b"TALUS v535 isolated entry test messagE".to_vec(),
                "sid" => request.sid[0] ^= 1,
                "quorum" => request.quorum = self.roles.other_quorum(),
                _ => {}
            }
            *payload = request.encode();
        }
    }

    impl FaultInjector for Round1Faults {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            let FaultTarget::Bytes(bytes) = target else {
                return;
            };
            let roles = &self.roles;
            match point {
                FaultPoint::Round1Row
                    if party == roles.row_cheater() && self.entry == "cor_nonbit" =>
                {
                    // the reconstruction over S at position 0 becomes x ^ 2
                    let ids: Vec<u8> = roles.signing_set.iter().map(|&i| i as u8).collect();
                    let lambda = gf_lagrange0(&ids, ids.len() - 1);
                    bytes[0] ^= gf_mul(2, gf_inv(lambda));
                }
                FaultPoint::SigningRequest if party == roles.coordinator() => {
                    self.alter_request(bytes)
                }
                FaultPoint::Round1Reveal if party == roles.revealer() => match self.reveal.as_str()
                {
                    "tag" => bytes[REVEAL_MU] ^= 1,
                    "leaf" => bytes[REVEAL_ROW + 40] ^= 1,
                    _ => {}
                },
                _ => {}
            }
        }
    }

    /// Party `ids[i]`'s Lagrange coefficient at 0 over `ids` in GF(2^8).
    fn gf_lagrange0(ids: &[u8], i: usize) -> u8 {
        let (mut num, mut den) = (1u8, 1u8);
        for (j, &xj) in ids.iter().enumerate() {
            if j != i {
                num = gf_mul(num, xj);
                den = gf_mul(den, xj ^ ids[i]);
            }
        }
        gf_mul(num, gf_inv(den))
    }

    fn switches() -> &'static Switches {
        SWITCHES.get().expect("fault switches set in main")
    }

    /// The injector of the masks.
    pub fn masks() -> &'static (dyn FaultInjector + Sync) {
        MASKS.get_or_init(|| MaskFaults {
            cheat: switches().mask.clone(),
            last: switches().roles.last,
        })
    }

    /// The injector of the bridge.
    pub fn bridge() -> &'static (dyn FaultInjector + Sync) {
        BRIDGE.get_or_init(|| BridgeFaults {
            bad_delta: switches().bridge,
            last: switches().roles.last,
        })
    }

    /// The injector of the entry and the online rounds.
    pub fn round1() -> &'static (dyn FaultInjector + Sync) {
        let s = switches();
        ROUND1.get_or_init(|| Round1Faults {
            entry: s.entry.clone(),
            request: s.request.clone(),
            reveal: s.reveal.clone(),
            roles: s.roles.clone(),
        })
    }

    /// The nonce step's injector, once the nonce step has built it (the nonce-check test
    /// variants offer their values to it).
    pub fn nonce_if_built() -> Option<&'static NonceFaults> {
        NONCE.get()
    }

    /// The injector of the nonce step (`alpha = 2 gamma2` of the level).
    pub fn nonce(
        params: &talus_mpc::protocol::nonce::NonceParams,
        lanes: &[usize],
        n: usize,
        alpha: u64,
    ) -> &'static (dyn FaultInjector + Sync) {
        let roles = &switches().roles;
        NONCE.get_or_init(|| NonceFaults {
            cheat: switches().nonce.clone(),
            lanes: [lanes[0], lanes[1]],
            bound: params.bound,
            width: params.sigma_width(),
            n,
            alpha,
            last: roles.last,
            second_last: roles.second_last,
        })
    }

    /// The injector of a bank run.
    pub fn bank(scope: super::BankFaultScope) -> &'static (dyn FaultInjector + Sync) {
        let s = switches();
        match scope {
            super::BankFaultScope::MainBank => MAIN.get_or_init(|| BankFaults {
                chunk: s.chunk.clone(),
                agg: s.agg.clone(),
                first: s.roles.first,
                last: s.roles.last,
            }),
            super::BankFaultScope::RefillBatch => REFILL.get_or_init(|| BankFaults {
                chunk: "none".into(),
                agg: s.agg.clone(),
                first: s.roles.first,
                last: s.roles.last,
            }),
        }
    }

    /// The injector of the step-6 circuit.
    pub fn conversion() -> &'static (dyn FaultInjector + Sync) {
        CONVERSION.get_or_init(|| ConversionFault {
            skew: switches().conversion == "skew",
            last: switches().roles.last,
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn the_dp_words_take_only_n_maskmis() {
            let untouched = vec![7u64; 32];
            for cheat in ["n_qbit2", "n_qbitm1", "n_maskmis"] {
                let faults = NonceFaults {
                    cheat: cheat.into(),
                    lanes: [0, 1],
                    bound: 1,
                    width: 18,
                    n: 5,
                    alpha: 523_776,
                    last: 5,
                    second_last: 4,
                };
                let mut words = untouched.clone();
                faults.sigma_word(5, &mut words);
                assert_eq!(words != untouched, cheat == "n_maskmis", "{cheat}");
            }
        }
    }
}

/// The binary that accepts the fault switches acting through the library. It runs this file's
/// pipeline (`src/bin/networked_party_faults.rs`), and Cargo builds it only with the
/// `fault-injection` feature (`required-features`).
const FAULT_BINARY: &str = "networked_party_faults";
/// Whether this binary accepts those switches: only [`FAULT_BINARY`]. `networked_party` refuses
/// them in every build, also in a build with the feature (which Cargo unifies for all binaries
/// of the package).
const ACCEPTS_FAULT_SWITCHES: bool =
    cfg!(feature = "fault-injection") && same_name(env!("CARGO_BIN_NAME"), FAULT_BINARY);
/// `a == b` for names, usable in a constant.
const fn same_name(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The `--qcheat` switches of the masks (the random F_q bits and the mask selection), which act
/// through the library.
const MASK_CHEATS: [&str; 4] = ["q_sqbad", "q_nonsq", "q_s0", "q_mref"];
/// The `--qcheat` switch of the GF(2^8) bridge of step 6.
const BRIDGE_CHEAT: &str = "q_dbad";

/// Checks the fault switches that act through the library (and those of the steps that move
/// there: the nonce cheats `--cheat n_*`, the mask switches [`MASK_CHEATS`], the bridge switch
/// [`BRIDGE_CHEAT`], and the entry, request and Round-1 switches) and records them.
fn set_fault_switches(cli: &Cli, roles: &Roles) -> Result<()> {
    ensure!(
        ["none", "dup", "trunc"].contains(&cli.chunk_cheat.as_str()),
        "unknown chunk_cheat {}",
        cli.chunk_cheat
    );
    ensure!(
        ["none", "badd", "zsplit"].contains(&cli.agg_fault.as_str()),
        "unknown agg_fault {}",
        cli.agg_fault
    );
    ensure!(
        ["none", "skew"].contains(&cli.conversion_fault.as_str()),
        "unknown conversion_fault {}",
        cli.conversion_fault
    );
    let nonce_cheat = cli.cheat.starts_with("n_");
    let mask_cheat = MASK_CHEATS.contains(&cli.qcheat.as_str());
    let bridge_cheat = cli.qcheat == BRIDGE_CHEAT;
    let round1_cheat =
        cli.entry_cheat != "none" || cli.req_cheat != "none" || cli.r1_cheat != "none";
    let any_switch = cli.chunk_cheat != "none"
        || cli.agg_fault != "none"
        || cli.conversion_fault != "none"
        || nonce_cheat
        || mask_cheat
        || bridge_cheat
        || round1_cheat;
    #[cfg(not(feature = "fault-injection"))]
    let _ = roles;
    ensure!(ACCEPTS_FAULT_SWITCHES || !any_switch,
        "--chunk-cheat, --agg-fault, --conversion-fault, --cheat n_*, --qcheat q_sqbad|q_nonsq|q_s0|q_mref|q_dbad, --entry-cheat, --req-cheat and --r1-cheat exist only in {FAULT_BINARY} (cargo build --features fault-injection --bin {FAULT_BINARY})");
    #[cfg(feature = "fault-injection")]
    {
        let nonce = if nonce_cheat {
            cli.cheat.clone()
        } else {
            "none".to_string()
        };
        let mask = if mask_cheat {
            cli.qcheat.clone()
        } else {
            "none".to_string()
        };
        let s = fault_switches::Switches {
            chunk: cli.chunk_cheat.clone(),
            agg: cli.agg_fault.clone(),
            conversion: cli.conversion_fault.clone(),
            nonce,
            mask,
            bridge: bridge_cheat,
            entry: cli.entry_cheat.clone(),
            request: cli.req_cheat.clone(),
            reveal: cli.r1_cheat.clone(),
            roles: roles.clone(),
        };
        fault_switches::SWITCHES
            .set(s)
            .map_err(|_| anyhow!("fault switches already set"))?;
    }
    Ok(())
}

#[derive(Parser, Debug)]
struct Cli {
    #[arg(long)]
    config: PathBuf,
    #[arg(long)]
    id: Option<u32>,
    #[arg(long)]
    config_sha3: String,
    #[arg(long)]
    certs_dir: PathBuf,
    #[arg(long, default_value_t = 120)]
    setup_timeout_secs: u64,
    /// The parameter set: 44, 65 or 87 (ML-DSA-44, -65, -87; default 65). Only ML-DSA-65 has
    /// validated committees; the others run only with TEST-ONLY --unvalidated-params
    #[arg(long, default_value_t = 65)]
    level: u32,
    /// Coefficients of `w` the run commits to (default: all of the level, `K N`, the measured
    /// shape)
    #[arg(long = "k", value_name = "K")]
    k_arg: Option<usize>,
    /// `--k`, or the level's `K N` without it (set by [`Cli::with_level_defaults`])
    #[arg(skip)]
    k: usize,
    /// see the module documentation
    #[arg(long, default_value = "none")]
    cheat: String,
    #[arg(long, default_value_t = false)]
    v5width: bool,
    /// Nonce input check: nq (the default; required by --profile os-model), masked, dp (test
    /// variants, only in networked_party_faults)
    #[arg(long, default_value = "nq")]
    ncheck: String,
    /// Coefficients of the nonce the check covers (default: all of the level, `L N`; fewer is
    /// a test-only partial check, only in networked_party_faults)
    #[arg(long = "kn", value_name = "KN")]
    kn_arg: Option<usize>,
    /// `--kn`, or the level's `L N` without it (set by [`Cli::with_level_defaults`])
    #[arg(skip)]
    kn: usize,
    #[arg(long, default_value_t = false)]
    ncheck_only: bool,
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// none | cor_nonbit
    #[arg(long, default_value = "none")]
    entry_cheat: String,
    /// The masks of the test variants with `--qmask false`: five | dabit2 (default dabit2, the
    /// measured configuration's value)
    #[arg(long, default_value = "dabit2")]
    mask_mode: String,
    /// bit | field (default field, the measured configuration's value)
    #[arg(long, default_value = "field")]
    gate: String,
    #[arg(long, default_value_t = false)]
    prefix: bool,
    #[arg(long, default_value = "none")]
    alloc_cheat: String,
    #[arg(long, default_value_t = 0)]
    attempt: u64,
    #[arg(long, default_value_t = 4 << 20)]
    chunk_bytes: usize,
    #[arg(long, default_value = "none")]
    chunk_cheat: String,
    #[arg(long, default_value_t = 0)]
    flight_delay_ms: u64,
    #[arg(long, default_value_t = false)]
    refill_branch_test: bool,
    /// orig | agg | both (default agg, the measured configuration's value)
    #[arg(long, default_value = "agg")]
    bit_check: String,
    #[arg(long, default_value = "none")]
    agg_fault: String,
    /// TEST fault (build with the fault-injection feature): none | skew (the last party skews
    /// its shares in the checked openings of the step-6 decomposition and clearance)
    #[arg(long, default_value = "none")]
    conversion_fault: String,
    /// Full-field F_q masks (the measured path; default on). `--qmask` alone means on;
    /// `--qmask false` selects the test variants of `--mask-mode` (which stop before the conversion)
    #[arg(long, default_value_t = true, num_args = 0..=1, default_missing_value = "true", action = clap::ArgAction::Set)]
    qmask: bool,
    #[arg(long, default_value = "none")]
    qcheat: String,
    #[arg(long, default_value_t = 64)]
    qres: usize,
    #[arg(long, default_value_t = false)]
    qcirc_selftest: bool,
    #[arg(long, default_value = "none")]
    req_cheat: String,
    /// TEST fixture: none | tag | leaf (the second member of S sends an altered Round-1 reveal)
    #[arg(long, default_value = "none")]
    r1_cheat: String,
    /// this member's OWN local message file (read once at start; the request cannot choose it)
    #[arg(long)]
    msg_file: Option<PathBuf>,
    /// root of this member's durable one-use ledger (fail-closed)
    #[arg(long)]
    ledger_dir: Option<PathBuf>,
    /// TEST: no-GEN ledger probe: open | consume (only in a build with the feature
    /// test-deterministic; a default build refuses it)
    #[arg(long)]
    ledger_probe: Option<String>,
    #[arg(long)]
    probe_sid_hex: Option<String>,
    #[arg(long)]
    probe_key_ctx_hex: Option<String>,
    #[arg(long, default_value = "1,2,3")]
    probe_quorum: String,
    /// TEST fault: none | persist-fail | kill-mid-write | kill-after-commit
    #[arg(long, default_value = "none")]
    probe_fault: String,
    /// REQUIRED: os-model | test-deterministic (TEST-ONLY: the frozen harness's fixed seeds for
    /// every private stream; only in a build with the feature test-deterministic)
    #[arg(long)]
    profile: String,
    /// The signing set S, ascending comma-separated ids (for example `1,2,3`); its first member
    /// is the coordinator. Default: the configuration's `signing_set`, else the T smallest ids.
    #[arg(long)]
    signing_set: Option<String>,
    /// TEST-ONLY (a build with the feature unvalidated-params): run a committee (n, T) whose
    /// security parameters are not derived (also n > 2T - 1), with the parameters the rules give
    /// for it. A functional test, never for signing; refused by --profile os-model.
    #[arg(long, default_value_t = false)]
    unvalidated_params: bool,
}

impl Cli {
    /// The arguments with the defaults of the parameter set `L`: `--k` every coefficient of `w`
    /// (`K N`, FIPS 204; at ML-DSA-65 1536, the measured shape) and `--kn` every coefficient of
    /// the nonce (`L N`; at ML-DSA-65 1280), the full coverage the range check requires.
    fn with_level_defaults<L: PartyLevel>(mut self) -> Self {
        self.k = self.k_arg.unwrap_or(L::K * N);
        self.kn = self.kn_arg.unwrap_or(L::L * N);
        self
    }
}

/// The OS/SHAKE profile is deliberately scoped to the audited full native-q path, at the full
/// dimensions of the parameter set `L`.
fn check_os_model_arguments<L: PartyLevel>(cli: &Cli) -> Result<()> {
    // the ledger probe runs without the mesh and outside the measured path; a default build
    // refuses it (`test_paths::ledger_probe`), so there it gets the full check
    if cli.profile != "os-model" || (cli.ledger_probe.is_some() && TEST_PROFILE_BUILT) {
        return Ok(());
    }
    ensure!(
        cli.ncheck == "nq" && cli.qmask,
        "os-model requires --ncheck nq --qmask; other paths contain TEST randomness"
    );
    ensure!(
        cli.gate == "field" && cli.mask_mode == "dabit2" && cli.bit_check == "agg",
        "os-model requires --gate field --mask-mode dabit2 --bit-check agg"
    );
    ensure!(
        cli.k == L::K * N && cli.kn == L::L * N,
        "os-model requires full {} dimensions",
        committee::Level::of::<L>()?.name()
    );
    ensure!(
        !cli.prefix
            && !cli.qcirc_selftest
            && !cli.ncheck_only
            && !cli.v5width
            && !cli.refill_branch_test,
        "os-model forbids diagnostic/fixture-only paths"
    );
    ensure!(
        !cli.unvalidated_params,
        "os-model forbids --unvalidated-params (TEST-ONLY)"
    );
    ensure!(
        cli.cheat == "none"
            && cli.entry_cheat == "none"
            && cli.alloc_cheat == "none"
            && cli.chunk_cheat == "none"
            && cli.agg_fault == "none"
            && cli.conversion_fault == "none"
            && cli.qcheat == "none"
            && cli.req_cheat == "none"
            && cli.r1_cheat == "none"
            && cli.probe_fault == "none",
        "os-model forbids TEST fault injection"
    );
    Ok(())
}

/// Whether this build has the deterministic test profile (feature `test-deterministic`). A
/// build without it accepts only `--profile os-model`.
const TEST_PROFILE_BUILT: bool = cfg!(feature = "test-deterministic");

/// The `--profile` of the run: `os-model`, or `test-deterministic` in a build with the feature
/// `test-deterministic` (the frozen harness's 64-bit TEST seeds for every private stream, nonces
/// included). Fails on any other value, and on the test profile in a build without the feature.
fn check_profile(cli: &Cli) -> Result<()> {
    ensure!(
        cli.profile == "os-model" || cli.profile == "test-deterministic",
        "--profile os-model | test-deterministic"
    );
    ensure!(cli.profile == "os-model" || TEST_PROFILE_BUILT, "--profile test-deterministic needs a build with the feature test-deterministic (TEST-ONLY: fixed seeds for every private stream); this build has only --profile os-model");
    Ok(())
}

/// profile switch (set once in main before any draw)
static OS_MODEL_PROFILE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Whether every private stream comes from the operating system: always in a build without the
/// feature `test-deterministic`, else under `--profile os-model`.
fn os_randomness() -> bool {
    !TEST_PROFILE_BUILT || OS_MODEL_PROFILE.load(std::sync::atomic::Ordering::SeqCst)
}
/// a PRIVATE stream. os-model: ChaCha20 with a full 32-byte seed from OsRng (computational CSPRNG instantiation;
/// fail closed on OS failure, no deterministic fallback). test-deterministic: the archived 64-bit TEST seed.
#[cfg(feature = "test-deterministic")]
fn private_rng(test_seed: u64) -> ChaCha20Rng {
    if os_randomness() {
        ChaCha20Rng::from_rng(rand::rngs::OsRng)
            .expect("OS RNG unavailable; fail closed (no deterministic fallback)")
    } else {
        ChaCha20Rng::seed_from_u64(test_seed)
    }
}

/// per-role counters of SHAKE256 evaluations in os-model (printed; used for the query-ledger delta). The bank
/// generation reports its own (`add_hash_counts`); the 32-byte contexts it derives are one extra SHAKE256
/// evaluation each, not in the paper's query ledger (an open item).
pub(crate) static HASH_CONTEXTS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static HASH_COMMITMENTS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static HASH_EXPANSIONS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static HASH_PERMUTATION_REEVALUATIONS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static HASH_VALID_DIGESTS: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
fn hash_count_field() -> String {
    let g = |c: &std::sync::atomic::AtomicU64| c.load(std::sync::atomic::Ordering::SeqCst);
    format!(
        "e4q[ctx={},com_evals={},exp={},perm_reeval={},valid={}]",
        g(&HASH_CONTEXTS),
        g(&HASH_COMMITMENTS),
        g(&HASH_EXPANSIONS),
        g(&HASH_PERMUTATION_REEVALUATIONS),
        g(&HASH_VALID_DIGESTS)
    )
}

const CHEATS: &[&str] = &[
    "none",
    "link",
    "nonbit",
    "badpoly",
    "badarith",
    "cancel",
    "cancelpoly",
    "badpoint",
    "alias",
    "n_lo",
    "n_hi",
    "n_wrap",
    "n_badshare",
    "n_cancel",
    "n_cancelpoly",
    "n_maskmis",
    "n_qbit2",
    "n_qbitm1",
];

fn mark(stage: &mut Vec<String>, name: &str, t0: Instant, b0: u64, party: &Party) {
    stage.push(format!(
        "{name}_ms={:.1} {name}_bytes={}",
        t0.elapsed().as_secs_f64() * 1e3,
        party.bytes_sent() - b0
    ));
}
async fn barrier(party: &Party, round: u64) -> Result<()> {
    party.broadcast(round, &0u8).await?;
    let _: HashMap<u32, u8> = party.recv_from_all(round).await?;
    Ok(())
}

/// Refuses, in a build without the feature `fault-injection`, a nonce check that gives no
/// `CheckedNonce`: `--ncheck masked | dp` or `--kn` below `L N`. Called before the mesh is set up
/// ([`check_arguments`]) and again before the dealing (`test_paths::nonce_step`).
fn require_checked_nonce<L: PartyLevel>(cli: &Cli) -> Result<()> {
    let checks_every_coefficient = cli.ncheck == "nq" && cli.kn == L::L * N;
    ensure!(
        checks_every_coefficient || cfg!(feature = "fault-injection"),
        "{TEST_NONCE_CHECKS_ONLY_IN_TEST_BUILD}"
    );
    Ok(())
}

/// Refuses the TEST-ONLY partial range check (`--ncheck nq` with `--kn` below `L N`) together with
/// the full-field masks (`--qmask`), unless the run ends after the nonce check
/// (`--ncheck-only`): the full-field masks and everything after them run only on the measured
/// path, which checks every coefficient of the nonce. A partial check runs with the test masks
/// (`--qmask false`).
fn require_test_masks_for_partial_check<L: PartyLevel>(cli: &Cli) -> Result<()> {
    let partial = cli.ncheck == "nq" && cli.kn != L::L * N;
    ensure!(
        !partial || !cli.qmask || cli.ncheck_only,
        "{PARTIAL_CHECK_NEEDS_TEST_MASKS}"
    );
    Ok(())
}

/// Why a partial range check is refused with `--qmask`.
const PARTIAL_CHECK_NEEDS_TEST_MASKS: &str =
    "--kn below L N (a TEST-ONLY partial range check) runs with the test masks (--qmask false) or with --ncheck-only; --qmask runs only on the measured path";

/// Why a build without the feature `fault-injection` refuses a nonce check that does not give a
/// `CheckedNonce`: a range check on part of the coefficients (`--kn` below `L N`) or a test
/// variant (`--ncheck masked | dp`).
const TEST_NONCE_CHECKS_ONLY_IN_TEST_BUILD: &str =
    "--kn below L N and --ncheck masked | dp are TEST-ONLY nonce checks: they exist only in the test binary networked_party_faults";

/// Seed rule of the nonce stream (deterministic test profile):
/// `NONCE_SEED ^ (seed << 20) ^ id`.
#[cfg(feature = "test-deterministic")]
const NONCE_SEED: u64 = 0x505_0000;
/// Seed rule of the bit-sharing stream of the range check (deterministic test profile):
/// `NONCE_BITS_SEED ^ (seed << 24) ^ (id << 8)`.
#[cfg(feature = "test-deterministic")]
const NONCE_BITS_SEED: u64 = 0x616_B170;

/// The arguments and checks that come before the mesh: the profile, the ledger probe (which ends
/// the run), the capture of this member's message, the circuit self-test (which ends the run)
/// and the gate and cheat switches. `None` if the run has ended.
async fn check_arguments<L: PartyLevel>(cli: &Cli) -> Result<Option<Option<Vec<u8>>>> {
    check_profile(cli)?;
    check_os_model_arguments::<L>(cli)?;
    OS_MODEL_PROFILE.store(
        cli.profile == "os-model",
        std::sync::atomic::Ordering::SeqCst,
    );
    if let Some(op) = cli.ledger_probe.clone() {
        test_paths::ledger_probe::<L>(cli, &op)?;
        return Ok(None);
    }
    // this member's own local input, captured ONCE (immutable bytes; never re-read; not chosen by the request)
    ensure!(
        cli.msg_file.is_some() && cli.ledger_dir.is_some(),
        "the harness requires --msg-file and --ledger-dir (no fail-open default)"
    );
    let captured_msg: Option<Vec<u8>> = match &cli.msg_file {
        Some(p) => Some(capture_message(p)?),
        None => None,
    };
    if cli.qcirc_selftest {
        test_paths::q_selftest::<L>().await?;
        return Ok(None);
    }
    require_checked_nonce::<L>(cli)?;
    require_test_masks_for_partial_check::<L>(cli)?;
    ensure!(
        cli.gate == "bit" || cli.gate == "field",
        "--gate bit | field"
    );
    talus_bench::net_and::set_field_gates(cli.gate == "field");
    ensure!(CHEATS.contains(&cli.cheat.as_str()), "unknown --cheat");
    ensure!(
        !cli.v5width || cli.cheat == "none",
        "--v5width runs the honest link check only"
    );
    Ok(Some(captured_msg))
}

/// The deployment of this run: this party's id, the committee, the signing set and the peers'
/// addresses.
struct Deployment {
    binding: talus_bench::net_mesh::PeerCertBinding,
    id: u32,
    n: usize,
    t: usize,
    signing_set: Vec<u32>,
    addrs: std::collections::BTreeMap<u32, SocketAddr>,
}

/// Loads the pinned configuration, which must name the parameter set `L`: the committee
/// `(n, T)`, refused up front unless the library accepts it ([`check_committee`]), and the
/// signing set ([`signing_set_of`]).
fn load_deployment<L: PartyLevel>(cli: &Cli) -> Result<Deployment> {
    let pin = talus_bench::tls::parse_hex32(&cli.config_sha3).context("--config-sha3")?;
    let cfg = DeploymentConfig::load_pinned(&cli.config, Some(&pin)).context("config")?;
    let level = committee::Level::of::<L>()?;
    ensure!(
        cfg.committee.level == level.name(),
        "{} config required",
        level.name()
    );
    let binding = cfg
        .cert_binding()?
        .ok_or_else(|| anyhow!("BOUND config required"))?;
    let id = cfg.resolved_id(cli.id)?;
    let (n, t) = (cfg.parties(), cfg.threshold());
    check_committee(cli, level, n, t)?;
    let signing_set = signing_set_of(cli, &cfg, n, t)?;
    let addrs = cfg.peer_addrs()?;
    Ok(Deployment {
        binding,
        id,
        n,
        t,
        signing_set,
        addrs,
    })
}

/// Refuses, before any connection, a committee the library would refuse: one that breaks the
/// shape rule, or (unless TEST-ONLY `--unvalidated-params` in a build with that feature) one the
/// analysis does not cover (`n != 2T - 1`) or whose security parameters are not derived at
/// `level` (`talus_mpc::protocol::committee`).
fn check_committee(cli: &Cli, level: committee::Level, n: usize, t: usize) -> Result<()> {
    committee::check_shape(n, t)?;
    if !cli.unvalidated_params {
        committee::check_analysed_shape(n, t)?;
        return Ok(committee::check_validated(level, n, t)?);
    }
    ensure!(
        cfg!(feature = "unvalidated-params"),
        "--unvalidated-params exists only in a TEST build with the feature unvalidated-params"
    );
    eprintln!("WARNING: --unvalidated-params: (n, T) = ({n}, {t}) runs although the security parameters are derived only for {:?}; TEST ONLY, this run says nothing about security", committee::VALIDATED_SHAPES);
    UNVALIDATED.store(true, std::sync::atomic::Ordering::SeqCst);
    Ok(())
}

/// The signing set of the run: `--signing-set`, else the configuration's `signing_set`, else the
/// `T` smallest ids. Refused unless it is an ascending set of exactly `T` committee members
/// (`protocol::online::signing_set::check`, with its first member as the coordinator).
fn signing_set_of(cli: &Cli, cfg: &DeploymentConfig, n: usize, t: usize) -> Result<Vec<u32>> {
    let set: Vec<u32> = match (&cli.signing_set, cfg.signing_set()) {
        (Some(text), _) => text
            .split(',')
            .map(|x| {
                x.trim()
                    .parse::<u32>()
                    .with_context(|| format!("--signing-set {text}"))
            })
            .collect::<Result<_>>()?,
        (None, Some(configured)) => configured.to_vec(),
        (None, None) => default_signing_set(t),
    };
    ensure!(!set.is_empty(), "the signing set is empty");
    let members: Vec<u32> = (1..=n as u32).collect();
    signing_set::check(&set, &members, t, Some(set[0]))?;
    Ok(set)
}

/// Brings up this party's mTLS mesh with the round timeout of the run.
async fn connect(cli: &Cli, deployment: &Deployment) -> Result<Party> {
    let id = deployment.id;
    let my_addr: SocketAddr = deployment.addrs[&id];
    let listener = TcpListener::bind(my_addr).await?;
    let setup_timeout = Some(Duration::from_secs(cli.setup_timeout_secs));
    let mut party = Party::establish_bound(
        id,
        deployment.n,
        listener,
        &deployment.addrs,
        &cli.certs_dir,
        Some(&deployment.binding),
        setup_timeout,
    )
    .await?;
    party.set_round_timeout(Some(Duration::from_secs(ROUND_TIMEOUT_SECS)));
    Ok(party)
}

/// The per-round timeout of the mesh (a withholding party ends the run). Source: the harness.
const ROUND_TIMEOUT_SECS: u64 = 300;
/// Seed of the trusted test key fixture (identical in every process). Source: the harness.
const TEST_KEY_SEED: u64 = 0x535_4B45;

/// The signing set of a run without one in its configuration: the `T` smallest ids, `{1, ..., T}`
/// (`{1, 2, 3}` at `T = 3`). Its first member is the coordinator.
fn default_signing_set(t: usize) -> Vec<u32> {
    (1..=t as u32).collect()
}

/// The parties that the test fixtures and the fault switches act through, derived from the
/// committee and the signing set rather than fixed ids. In the harness's committee of 5 with
/// `S = {1, 2, 3}` they are the parties the frozen harness names: 5, 4 and 1; coordinator 1,
/// revealer 2, row cheater 3; the other quorum `{1, 2, 4}`.
#[derive(Clone, Debug)]
struct Roles {
    /// The committee size.
    n: u32,
    /// The last party of the committee (`n`): the dealer of the nonce, mask, bridge, conversion
    /// and `--mask-mode five` cheats, the sender of `zsplit`, and a dealer of the test profile's
    /// boundary nonce values.
    last: u32,
    /// The party before it (`n - 1`): the partner of the cancelling cheats, the other dealer of
    /// boundary values, and the point that `badpoint` claims.
    second_last: u32,
    /// The first party of the committee: the sender of the chunk and `badd` faults, the recipient
    /// of `zsplit`, and the dealer of the `--mask-mode five` test daBits (test builds only).
    #[cfg_attr(not(feature = "test-deterministic"), allow(dead_code))]
    first: u32,
    /// The signing set bound to the entry, ascending.
    signing_set: Vec<u32>,
}

impl Roles {
    /// The roles in a committee `1..=n` with the signing set `signing_set`. Fails unless `n >= 3`
    /// and `S` has at least two members (so that the fixtures' parties are distinct).
    fn new(n: usize, signing_set: Vec<u32>) -> Result<Self> {
        ensure!(
            n >= 3,
            "the test fixtures need a committee of at least 3 parties"
        );
        ensure!(
            signing_set.len() >= 2,
            "the test fixtures need a signing set of at least 2 members"
        );
        let n = n as u32;
        Ok(Roles {
            n,
            last: n,
            second_last: n - 1,
            first: 1,
            signing_set,
        })
    }

    /// The coordinator: the first member of `S`.
    fn coordinator(&self) -> u32 {
        self.signing_set[0]
    }

    /// The member of `S` whose Round-1 reveal `--r1-cheat` alters: the second member.
    fn revealer(&self) -> u32 {
        self.signing_set[1]
    }

    /// The member of `S` whose row `--entry-cheat cor_nonbit` alters: the last member.
    #[cfg_attr(not(feature = "fault-injection"), allow(dead_code))]
    fn row_cheater(&self) -> u32 {
        self.signing_set[self.signing_set.len() - 1]
    }

    /// The signing set of `--req-cheat quorum`: `S` with its last member replaced by the smallest
    /// committee member outside `S`, or, if `S` is the whole committee, `S` without its last
    /// member.
    #[cfg_attr(not(feature = "fault-injection"), allow(dead_code))]
    fn other_quorum(&self) -> Vec<u32> {
        let mut quorum = self.signing_set.clone();
        quorum.pop();
        if let Some(outsider) = (1..=self.n).find(|id| !self.signing_set.contains(id)) {
            quorum.push(outsider);
            quorum.sort_unstable();
        }
        quorum
    }

    /// The index of `dealer`'s word of checked lane `lane` in the nonce check's outputs, which
    /// list the words lane by lane, dealer by dealer.
    fn nonce_word(&self, lane: u32, dealer: u32) -> u32 {
        lane * self.n + dealer - 1
    }
}

/// What every step of a run reads: the arguments, this party and its transports, the committee,
/// the level's constants and the test fixtures (key, lanes). Some fields (the level's constants,
/// the peers, the nonce parameters, the coordinates of the lanes) are read only by the test
/// variants and fixtures, which a build without the feature `test-deterministic` does not have.
#[cfg_attr(not(feature = "test-deterministic"), allow(dead_code))]
struct Run<'a, L: PartyLevel> {
    cli: &'a Cli,
    party: &'a Party,
    net: &'a Net<'a>,
    id: u32,
    idx: usize,
    me: u8,
    n: usize,
    t: usize,
    k: usize,
    q: u64,
    gamma2: u64,
    beta: u64,
    alpha: u64,
    peers: Vec<u32>,
    nparams: NonceParams,
    pk: ThresholdPublicKey<L>,
    signer: MpcSignerState<L>,
    lanes: Vec<usize>,
    coords: Vec<(usize, usize)>,
    setup_ms: f64,
    roles: Roles,
    /// The test profile's seed rules for the library's preprocessing.
    #[cfg(feature = "test-deterministic")]
    streams: PartyStreams,
}

impl<'a, L: PartyLevel> Run<'a, L> {
    /// The run of `party` (connected for `deployment`), with the test key fixture.
    fn new(
        cli: &'a Cli,
        deployment: &Deployment,
        party: &'a Party,
        net: &'a Net<'a>,
        start: Instant,
    ) -> Result<Self> {
        let (id, n, t) = (deployment.id, deployment.n, deployment.t);
        let nparams = NonceParams::for_level::<L>(n)?;
        let setup_ms = start.elapsed().as_secs_f64() * 1e3;
        let k = cli.k;
        ensure!((1..=L::K * N).contains(&k), "k out of range");
        let peers: Vec<u32> = (1..=n as u32).filter(|&j| j != id).collect();
        // TRUSTED TEST KEY FIXTURE (fixed seed, identical in every process; each party uses only its own share).
        let (coord, signers) =
            dealer_free_keygen::<L>(t, n, &mut ChaCha20Rng::seed_from_u64(TEST_KEY_SEED));
        let pk = coord.pk.clone();
        let signer = signers
            .into_iter()
            .find(|s| s.party_id == id)
            .ok_or_else(|| anyhow!("no key share"))?;
        let lanes = masked_opening::commitment_lanes::<L>(k)?;
        let coords: Vec<(usize, usize)> = lanes.iter().map(|&c| (c / N, c % N)).collect();
        let roles = Roles::new(n, deployment.signing_set.clone())?;
        Ok(Run {
            cli,
            party,
            net,
            id,
            idx: (id - 1) as usize,
            me: id as u8,
            n,
            t,
            k,
            q: Q as u64,
            gamma2: L::GAMMA2 as u64,
            beta: L::BETA as u64,
            alpha: L::ALPHA,
            peers,
            nparams,
            pk,
            signer,
            lanes,
            coords,
            setup_ms,
            roles,
            #[cfg(feature = "test-deterministic")]
            streams: PartyStreams { id, seed: cli.seed },
        })
    }
}

/// The measurements of the run's result lines.
struct Measures {
    gen_ms: f64,
    gen_bytes: u64,
    gen_cpu: f64,
    gen_peak: f64,
    gen_note: String,
    cpu_after_gen: f64,
    groups_start: u64,
    groups_after_gen: u64,
    prep_ms: f64,
    prep_bytes: u64,
    groups_after_prep: u64,
}

/// Runs the party on a multi-threaded tokio runtime whose `block_on` thread and workers have an
/// explicit stack of `talus_bench::big_stack::MAIN_STACK_BYTES` (32 MiB), like the other
/// binaries, instead of the platform's main thread (1 MiB on Windows). The synchronous steps of
/// the online rounds keep whole vectors of the parameter set on the stack.
pub(crate) fn main() -> Result<()> {
    talus_bench::big_stack::run_tokio(run_party)
}

/// The arguments, then the run at the parameter set of `--level` ([`run_level`]).
async fn run_party() -> Result<()> {
    let start = Instant::now();
    let cli = Cli::parse();
    match cli.level {
        44 => run_level::<MlDsa44>(cli, start).await,
        65 => run_level::<MlDsa65>(cli, start).await,
        87 => run_level::<MlDsa87>(cli, start).await,
        other => bail!("--level {other}: 44 | 65 | 87"),
    }
}

/// The run at the parameter set `L`: the checks of the arguments, the deployment, the mesh, then
/// one signing attempt ([`sign`]).
async fn run_level<L: PartyLevel>(cli: Cli, start: Instant) -> Result<()> {
    let cli = cli.with_level_defaults::<L>();
    let Some(captured_msg) = check_arguments::<L>(&cli).await? else {
        return Ok(());
    };
    let deployment = load_deployment::<L>(&cli)?;
    let party = connect(&cli, &deployment).await?;
    // the library's steps send through a recording wrapper sharing the party's transcript
    let net: Net<'_> = Recording::new(&party, party.transcript());
    let run = Run::<L>::new(&cli, &deployment, &party, &net, start)?;
    // on the heap: the signing run's future is large; the stack keeps its room for the
    // synchronous steps of the online rounds
    Box::pin(sign(&run, captured_msg)).await
}

/// One signing attempt, run by the library's driver (`talus_mpc::attempt::run`): preprocessing
/// (bank, nonce, masks, opening of B', conversion; [`Steps`]), the clearance gate, the entry, the
/// sealing of the allocator, the ledgers, online rounds 1 and 2. Then this binary's test steps:
/// the check after a preflight rejection, the repeat request, the golden diagnostic, the result
/// line and the expected outcome of the test switches. The test switches can end it earlier.
async fn sign<L: PartyLevel>(run: &Run<'_, L>, captured_msg: Option<Vec<u8>>) -> Result<()> {
    set_switches(run)?;
    let online_ctx = round1_ctx::<L>(run.net, run.t)?;
    let msg: &[u8] = match &captured_msg {
        Some(m) => m.as_slice(),
        None => b"TALUS v535 isolated entry test message",
    };
    let setup = online_setup(run, msg);
    let hooks = PartyHooks::new(run);
    let mut steps = Steps::new(run, &hooks)?;
    match attempt::run(online_ctx, &mut steps, &setup).await? {
        AttemptEnd::Stopped => Ok(()),
        // 7. ENTRY (TEST-ONLY). An attempt whose clearance accept bit is 0 ends before the entry;
        // the driver runs fresh attempts (fresh nonce, masks, primitives) under a bounded TEST
        // cutoff and reports every failure.
        AttemptEnd::Rejected => {
            let summary = steps.allocator_summary()?;
            report_attempt_reject(run, steps.measures()?, &steps.stage, &summary);
            Ok(())
        }
        AttemptEnd::Online(online) => after_online(run, online_ctx, steps, *online, msg).await,
    }
}

/// The `--bit-check` mode and the fault switches of the run, set once before anything else.
fn set_switches<L: PartyLevel>(run: &Run<'_, L>) -> Result<()> {
    let check = BitCheck::from_name(&run.cli.bit_check)
        .ok_or_else(|| anyhow!("--bit-check must be one of: orig, agg, both"))?;
    BIT_CHECK
        .set(check)
        .map_err(|_| anyhow!("bit check already set"))?;
    set_fault_switches(run.cli, &run.roles)
}

/// The public inputs of the online part of the attempt: the signing set and coordinator, the
/// member's own message, the test key, the entry (index = `--seed`) and attempt, the lanes, a
/// fresh salt, and the ledgers (`--ledger-dir`; the harness's scheme and cap).
fn online_setup<'a, L: PartyLevel>(run: &'a Run<'_, L>, msg: &'a [u8]) -> OnlineSetup<'a, L> {
    let salt: [u8; 32] = if os_randomness() {
        let mut s = [0u8; 32];
        rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut s);
        s
    } else {
        rand::random()
    };
    OnlineSetup {
        signing_set: &run.roles.signing_set,
        coordinator: run.roles.coordinator(),
        message: msg,
        public_key: &run.pk,
        key_share: &run.signer,
        caller: Caller {
            entry: run.cli.seed,
            attempt: run.cli.attempt,
        },
        lanes: &run.lanes,
        salt,
        ledgers: LedgerSetup {
            durable_root: run.cli.ledger_dir.as_deref(),
            scheme: Scheme::v1(run.t),
            cap: ledger_cap::<L>(),
        },
        rounds: OnlineRounds::NETWORKED_RUN,
    }
}

/// Whether the run takes the measured path, the library's preprocessing
/// (`talus_mpc::preprocessing::MemberSteps`): the range check on every coefficient (`--ncheck nq`,
/// `--kn` = `L N`) and the full-field masks (`--qmask`), without `--ncheck-only`. Every other run
/// is a test variant of this binary (`Steps::test_variant_preprocessing`).
fn measured_path<L: PartyLevel>(cli: &Cli) -> bool {
    cli.ncheck == "nq" && cli.kn == L::L * N && cli.qmask && !cli.ncheck_only
}

/// This binary's part of a signing attempt (`talus_mpc::attempt::AttemptSteps`): the
/// preprocessing (the library's on the measured path, else a test variant), the argument checks
/// of the online test switches, and the stage marks and result-line fields at the step
/// boundaries.
struct Steps<'r, 'a, L: PartyLevel> {
    run: &'r Run<'a, L>,
    hooks: &'r PartyHooks<'r, 'a, L>,
    /// The library's preprocessing of this member; `None` for a test variant.
    member: Option<MemberSteps<'r, L, Net<'a>>>,
    measures: Option<Measures>,
    nonce: Option<Nonce<L>>,
    stage: Vec<String>,
    report: OnlineReport,
    step_start: (Instant, u64),
}

impl<'r, 'a, L: PartyLevel> Steps<'r, 'a, L> {
    /// The steps of `run`: on the measured path with the library's preprocessing, driven by
    /// `hooks`.
    fn new(run: &'r Run<'a, L>, hooks: &'r PartyHooks<'r, 'a, L>) -> Result<Self> {
        let member = if measured_path::<L>(run.cli) {
            Some(member_steps(run, hooks)?)
        } else {
            None
        };
        Ok(Steps {
            run,
            hooks,
            member,
            measures: None,
            nonce: None,
            stage: Vec::new(),
            report: OnlineReport::default(),
            step_start: (Instant::now(), 0),
        })
    }

    /// The measurements of the preprocessing (set once it has run).
    fn measures(&self) -> Result<&Measures> {
        self.measures
            .as_ref()
            .ok_or_else(|| anyhow!("no preprocessing measurements"))
    }

    /// The summary line of the attempt's allocator: the library preprocessing's, or the test
    /// variants' (set once the bank is generated).
    fn allocator_summary(&self) -> Result<String> {
        match &self.member {
            Some(member) => Ok(member.allocator_summary()?),
            None => Ok(test_paths::allocator()?
                .lock()
                .expect("allocator lock poisoned")
                .summary()),
        }
    }

    /// Whether the sealed allocator refuses a further allocation: in a test build a probe
    /// outside the protocol tries one, in a default build the library's allocator reports
    /// whether it is sealed (a sealed allocator refuses every allocation).
    fn post_seal_probe_refused(&self) -> bool {
        let caller = Caller {
            entry: self.run.cli.seed,
            attempt: self.run.cli.attempt,
        };
        match &self.member {
            Some(member) => member_refuses_after_seal(member, caller, self.run.me),
            None => test_paths::allocator()
                .map(|al| allocation_refused(al, caller, self.run.me))
                .unwrap_or(true),
        }
    }

    /// Preprocessing: bank, nonce, `[W] = A [Y]`, masks, opening of B', conversion. `None` if a
    /// test path ended the run (a detected nonce or mask cheat, `--ncheck-only`, `--prefix`).
    async fn preprocessing(&mut self) -> Result<Option<Prepared>> {
        if self.member.is_some() {
            self.measured_preprocessing().await
        } else {
            self.test_variant_preprocessing().await
        }
    }

    /// The measured path: the library's preprocessing (`MemberSteps::generate_bank`, then a
    /// barrier of the committee, then `MemberSteps::prepare`) with this run's hooks; then the
    /// result-line fields, and the exposures of `--prefix`. `None` if the run ended (a detected
    /// nonce cheat, `--prefix`).
    async fn measured_preprocessing(&mut self) -> Result<Option<Prepared>> {
        let (run, hooks) = (self.run, self.hooks);
        let party = run.party;
        let member = self
            .member
            .as_mut()
            .ok_or_else(|| anyhow!("no library preprocessing"))?;
        party.set_flight_delay_ms(run.cli.flight_delay_ms);
        member.generate_bank().await?;
        barrier(party, 1).await?;
        let (t_all, b_all) = (Instant::now(), party.bytes_sent());
        hooks.restart_marks();
        let outcome = member.prepare().await;
        self.stage.extend(hooks.take_stage());
        let prepared = match outcome {
            Ok(prepared) => prepared,
            Err(member_preprocessing::Error::NonceRejected(rejection)) => {
                report_nonce_detection(
                    run,
                    rejection.kind(),
                    &rejection.to_string(),
                    hooks.since_nonce_dealt(),
                    &self.stage,
                )?;
                return Ok(None);
            }
            Err(e) => return Err(e.into()),
        };
        let q_expose = if run.cli.prefix {
            Some(test_paths::cleared_exposure(hooks, prepared.accept()).await?)
        } else {
            None
        };
        self.stage.push(gate_line(run));
        let mut measures = hooks.take_measures()?;
        measures.prep_ms = t_all.elapsed().as_secs_f64() * 1e3;
        measures.prep_bytes = party.bytes_sent() - b_all;
        measures.groups_after_prep = party.send_groups();
        let nonce = Nonce {
            pooled: s1_of::<L, _>(prepared.nonce().pooled()),
            my_contrib: hooks.take_contribution(),
            a: L::expand_a(&run.pk.rho),
        };
        if run.cli.prefix {
            let member = self
                .member
                .as_ref()
                .ok_or_else(|| anyhow!("no library preprocessing"))?;
            test_paths::prefix_fixture(
                run,
                &prepared,
                q_expose,
                &measures,
                &nonce,
                member,
                &mut self.stage,
            )
            .await?;
            return Ok(None);
        }
        self.measures = Some(measures);
        self.nonce = Some(nonce);
        Ok(Some(prepared))
    }

    /// A test variant of the preprocessing (`--ncheck masked | dp`, `--kn` below `L N`,
    /// `--ncheck-only`, `--qmask false`): the bank and the nonce of this binary, the test masks
    /// (`--mask-mode five | dabit2`) and the opening of B'. It ends there: the GF(2^8) conversion
    /// of the test masks is not part of this binary. `None` if a check ended the run.
    async fn test_variant_preprocessing(&mut self) -> Result<Option<Prepared>> {
        test_paths::variant_preprocessing(self.run, &mut self.stage, &mut self.measures).await
    }

    /// The checks of the online test switches before the entry: the full public shape, and
    /// `--entry-cheat`.
    fn check_entry_switches(&self) -> Result<()> {
        let (run, cli) = (self.run, self.run.cli);
        ensure!(
            run.k == L::K * N && cli.kn == L::L * N,
            "the entry needs the full public shape k = {}, kn = {}",
            L::K * N,
            L::L * N
        );
        ensure!(
            ["none", "cor_nonbit"].contains(&cli.entry_cheat.as_str()),
            "--entry-cheat none | cor_nonbit"
        );
        Ok(())
    }

    /// The checks of the round-1 test switches `--req-cheat` and `--r1-cheat`.
    fn check_round1_switches(&self) -> Result<()> {
        let cli = self.run.cli;
        ensure!(
            ["none", "msg", "sid", "quorum"].contains(&cli.req_cheat.as_str()),
            "--req-cheat none | msg | sid | quorum"
        );
        ensure!(
            ["none", "tag", "leaf"].contains(&cli.r1_cheat.as_str()),
            "--r1-cheat none | tag | leaf"
        );
        Ok(())
    }
}

impl<L: PartyLevel> AttemptSteps<L> for Steps<'_, '_, L> {
    type Error = anyhow::Error;

    async fn preprocess(&mut self) -> Result<Option<Prepared>> {
        // on the heap: the preprocessing's future is large, and the run's future lives on the
        // main thread's stack, which the online rounds also need
        Box::pin(self.preprocessing()).await
    }

    fn seal_allocator(&mut self, caller: Caller) -> Result<String> {
        match &mut self.member {
            Some(member) => Ok(AttemptSteps::<L>::seal_allocator(member, caller)?),
            None => Ok(test_paths::allocator()?
                .lock()
                .expect("allocator lock poisoned")
                .seal(caller)?),
        }
    }

    fn before(&mut self, step: Step) -> Result<()> {
        match step {
            Step::Commit => self.check_entry_switches()?,
            Step::Seal => self.report.consumer_cpu = cpu_s() - self.measures()?.cpu_after_gen,
            Step::Round1 => self.check_round1_switches()?,
            Step::Round2 => {}
        }
        self.step_start = (Instant::now(), self.run.party.bytes_sent());
        Ok(())
    }

    fn after(&mut self, step: Step) {
        let (t0, b0) = self.step_start;
        let party = self.run.party;
        match step {
            Step::Commit => {
                mark(&mut self.stage, "commit_gather_echo", t0, b0, party);
                self.report.groups_after_commit = party.send_groups();
            }
            // the allocator is sealed: a further allocation must be refused
            Step::Seal => self.report.post_seal_refused = self.post_seal_probe_refused(),
            Step::Round1 => {
                mark(&mut self.stage, "round1", t0, b0, party);
                self.report.groups_after_r1 = party.send_groups();
            }
            Step::Round2 => {
                mark(&mut self.stage, "round2", t0, b0, party);
                self.report.groups_after_r2 = party.send_groups();
            }
        }
    }
}

/// Whether `allocator` refuses one more GF(2^8) triple for `caller` at the point `me` (a probe
/// outside the protocol, after the seal).
fn allocation_refused(allocator: &std::sync::Mutex<Allocator>, caller: Caller, me: u8) -> bool {
    allocator
        .lock()
        .expect("allocator lock poisoned")
        .gf_triples(caller, 0, "post_seal_probe", me, 1)
        .is_err()
}

/// Whether the library preprocessing's sealed allocator refuses a further allocation. A test
/// build probes it ([`allocation_refused`], through the allocator that only a test build
/// exposes).
#[cfg(feature = "test-deterministic")]
fn member_refuses_after_seal<L: PartyLevel>(
    member: &MemberSteps<'_, L, Net<'_>>,
    caller: Caller,
    me: u8,
) -> bool {
    member
        .allocator()
        .map(|al| allocation_refused(al, caller, me))
        .unwrap_or(true)
}

/// Whether the library preprocessing's sealed allocator refuses a further allocation. A default
/// build cannot reach the allocator, so it reads whether it is sealed: a sealed allocator
/// refuses every allocation.
#[cfg(not(feature = "test-deterministic"))]
fn member_refuses_after_seal<L: PartyLevel>(
    member: &MemberSteps<'_, L, Net<'_>>,
    _: Caller,
    _: u8,
) -> bool {
    member.allocator_sealed().unwrap_or(true)
}

/// The library's preprocessing of this member (`talus_mpc::preprocessing::MemberSteps`) on the
/// measured path, with the run's options (the profile's encoding, `--bit-check`, `--chunk-bytes`,
/// `--qres`, `--k`), its hooks ([`PartyHooks`]) and, in a build with the feature
/// `test-deterministic`, its seed rules (`PartyStreams`, used only under the test profile) and
/// test hooks (`PartyHooks` as `TestHooks`), in a build with the feature `fault-injection` its
/// fault switches (`member_faults`). A build without the feature `test-deterministic` takes
/// every stream from the operating system and changes nothing in the member's state.
fn member_steps<'r, 'a, L: PartyLevel>(
    run: &'r Run<'a, L>,
    hooks: &'r PartyHooks<'r, 'a, L>,
) -> Result<MemberSteps<'r, L, Net<'a>>> {
    let cli = run.cli;
    let options = Options {
        coordinates: run.k,
        encoding: bank_encoding(),
        bit_check: bit_check(),
        chunk_bytes: cli.chunk_bytes,
        reserve_bits: cli.qres,
    };
    let caller = Caller {
        entry: cli.seed,
        attempt: cli.attempt,
    };
    let member = MemberSteps::new(
        protocol_ctx::<L>(run.net, run.t)?,
        &run.pk,
        caller,
        Randomness::Os,
    )?
    .with_options(options)?
    .with_hooks(hooks);
    // the test profile's seed rules replace the OS randomness (see PartyStreams); its fixtures
    // change the member's allocator and nonce contribution (see PartyHooks' TestHooks)
    #[cfg(feature = "test-deterministic")]
    let member = member.with_streams(&run.streams).with_test_hooks(hooks);
    #[cfg(feature = "fault-injection")]
    let member = member.with_faults(member_faults(run)?);
    Ok(member)
}

/// The fault switches of the measured path, per step of `MemberSteps` (the same injectors the
/// test variants use): the main bank's, the nonce's, the masks', the conversion's and the
/// bridge's.
#[cfg(feature = "fault-injection")]
fn member_faults<L: PartyLevel>(run: &Run<'_, L>) -> Result<StepFaults<'static>> {
    let coefficients = run.nparams.coefficients;
    let lanes = nonce::check_lanes(coefficients, coefficients)?;
    Ok(StepFaults {
        main_bank: Some(fault_switches::bank(BankFaultScope::MainBank)),
        nonce: Some(fault_switches::nonce(
            &run.nparams,
            &lanes,
            run.n,
            run.alpha,
        )),
        masks: Some(fault_switches::masks()),
        conversion: Some(fault_switches::conversion()),
        bridge: Some(fault_switches::bridge()),
    })
}

/// The seed rules of this binary's private streams, as `talus_mpc::preprocessing::RandomStreams`
/// for the measured path. Under `--profile os-model` every stream is ChaCha20 with a fresh seed
/// from the operating system (fail closed). Under the deterministic test profile each stream
/// is the frozen harness's 64-bit TEST seed: the main bank `GEN_SEED ^ ((id) << 24) ^
/// MAIN_BANK_ROUND`, the nonce `NONCE_SEED ^ (seed << 20) ^ id`, the bit sharings of the range
/// check `NONCE_BITS_SEED ^ (seed << 24) ^ (id << 8)`, a fresh reserve bank `FRESH_SEED ^ (id
/// << 24) ^ first_round`. Only in a build with the feature `test-deterministic`.
#[cfg(feature = "test-deterministic")]
struct PartyStreams {
    /// This party's id.
    id: u32,
    /// `--seed`.
    seed: u64,
}

#[cfg(feature = "test-deterministic")]
impl RandomStreams for PartyStreams {
    fn rng(&self, _caller: Caller, _party: u32, stream: Stream, extra: u64) -> ChaCha20Rng {
        let id = u64::from(self.id);
        let test_seed = match stream {
            Stream::MainBank => GEN_SEED ^ (id << 24) ^ MAIN_BANK_ROUND,
            Stream::Nonce => NONCE_SEED ^ (self.seed << 20) ^ id,
            Stream::NonceBits => NONCE_BITS_SEED ^ (self.seed << 24) ^ (id << 8),
            Stream::FreshBank => FRESH_SEED ^ (id << 24) ^ extra,
            // MemberSteps draws neither: the salt and the key come from this binary's fixtures
            Stream::Salt | Stream::KeyGen => {
                return ChaCha20Rng::from_rng(rand::rngs::OsRng)
                    .expect("OS RNG unavailable; fail closed (no deterministic fallback)")
            }
        };
        private_rng(test_seed)
    }
}

/// The `gate=... field_opened=... field_nonbit=...` field of the result line.
fn gate_line<L: PartyLevel>(run: &Run<'_, L>) -> String {
    let load =
        |counter: &std::sync::atomic::AtomicU64| counter.load(std::sync::atomic::Ordering::Relaxed);
    format!(
        "gate={} field_opened={} field_nonbit={}",
        run.cli.gate,
        load(&talus_bench::net_and::FIELD_OPENED),
        load(&talus_bench::net_and::FIELD_NONBIT)
    )
}

/// The `alloc_controls[...]` field of a build without the test hooks (the controls did not run).
const ALLOC_CONTROLS_OFF: &str = "alloc_controls[off]";

/// The test profile's changes of the member's own state on the measured path
/// (`talus_mpc::preprocessing::TestHooks`): the allocator's controls and the `--alloc-cheat`
/// fixture before any material is taken, the boundary values of the nonce (none under
/// `os-model`). Only in a build with the feature `test-deterministic`.
#[cfg(feature = "test-deterministic")]
impl<L: PartyLevel> member_preprocessing::TestHooks for PartyHooks<'_, '_, L> {
    fn main_bank_fixture(
        &self,
        bank: &BankSummary<'_>,
        allocator: &mut Allocator,
    ) -> std::result::Result<(), String> {
        let controls = test_paths::allocator_controls(self.run, allocator, bank.plan)
            .map_err(|e| format!("{e:#}"))?;
        self.state().alloc_controls = Some(controls);
        Ok(())
    }

    fn contribution(&self, lanes: &[usize], values: &mut [u64]) {
        test_paths::test_boundary_values(self.run, lanes, values);
    }

    fn nonce_dealt(&self, dealt: &DealtNonce) {
        self.state().my_contrib = Some(dealt.contribution.clone());
    }

    fn cleared(&self, decomposition: &Decomposition, pass: &Wire) {
        if self.run.cli.prefix {
            self.state().cleared = Some((decomposition.low.clone(), pass.clone()));
        }
    }
}

/// This run's hooks in the library's preprocessing (`talus_mpc::preprocessing::Hooks`) on the
/// measured path: the stage marks and the result-line fields of the bank, the expected outcome
/// of the nonce cheats, the notes of fresh reserve banks, and the values the `--prefix` fixture
/// exposes. In a build with the feature `test-deterministic` also its `TestHooks`: the
/// allocator's controls and the `--alloc-cheat` fixture, the test profile's boundary values of
/// the nonce. The same lines and fields the test variants write; a default build reports
/// `alloc_controls[off]` for the controls it does not run.
struct PartyHooks<'r, 'a, L: PartyLevel> {
    run: &'r Run<'a, L>,
    state: std::sync::Mutex<HookState>,
}

/// What the hooks record during the preprocessing.
#[derive(Default)]
struct HookState {
    /// Stage marks and notes, in order.
    stage: Vec<String>,
    /// Time and bytes sent at the last stage mark (the start of the next).
    last_mark: Option<(Instant, u64)>,
    /// Time and bytes sent when the nonce was dealt (the start of the range check).
    nonce_dealt_at: Option<(Instant, u64)>,
    /// Time, bytes sent and CPU time when the main bank's generation started.
    bank_start: Option<(Instant, u64, f64)>,
    /// Send groups when the main bank's generation started.
    groups_start: u64,
    /// The bank's measurements, once it is ready.
    measures: Option<Measures>,
    /// This member's dealt contribution, flat (`poly * N + coefficient`).
    my_contrib: Option<Vec<u64>>,
    /// `--prefix` only: the low bits of the decomposition and the pass bits.
    #[cfg(feature = "test-deterministic")]
    cleared: Option<(Vec<Wire>, Wire)>,
    /// The `alloc_controls[...]` field, once the test hooks ran the allocator's controls.
    alloc_controls: Option<String>,
}

impl<'r, 'a, L: PartyLevel> PartyHooks<'r, 'a, L> {
    fn new(run: &'r Run<'a, L>) -> Self {
        PartyHooks {
            run,
            state: std::sync::Mutex::new(HookState::default()),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, HookState> {
        self.state.lock().expect("hook state lock poisoned")
    }

    /// Now, and the bytes this party has sent.
    fn now(&self) -> (Instant, u64) {
        (Instant::now(), self.run.party.bytes_sent())
    }

    /// The next stage mark measures from now.
    fn restart_marks(&self) {
        let now = self.now();
        self.state().last_mark = Some(now);
    }

    /// The stage marks and notes so far (moved out).
    fn take_stage(&self) -> Vec<String> {
        std::mem::take(&mut self.state().stage)
    }

    /// The wall time (ms) and bytes since the nonce was dealt: the range check's.
    fn since_nonce_dealt(&self) -> (f64, u64) {
        let (now, sent) = self.now();
        let (t0, b0) = self.state().nonce_dealt_at.unwrap_or((now, sent));
        (t0.elapsed().as_secs_f64() * 1e3, sent - b0)
    }

    /// The bank's measurements (moved out).
    fn take_measures(&self) -> Result<Measures> {
        self.state()
            .measures
            .take()
            .ok_or_else(|| anyhow!("no bank measurements"))
    }

    /// This member's dealt contribution (moved out).
    fn take_contribution(&self) -> Option<S1<L>> {
        let flat = self.state().my_contrib.take();
        flat.map(|values| s1_of::<L, u64>(&values))
    }

    /// The bank's result-line fields and measurements (with the allocator's controls, if the
    /// test hooks ran them).
    fn bank_ready(&self, bank: &BankSummary<'_>) -> Result<()> {
        let (run, plan) = (self.run, bank.plan);
        let party = run.party;
        add_hash_counts(&bank.report.hash_counts);
        let go_note = bank_note(bank.report, bank.request);
        ensure!(
            bank.generated == (plan.gf_triples, plan.dabits, plan.fq_triples),
            "generated bank sizes"
        );
        let controls = self
            .state()
            .alloc_controls
            .take()
            .unwrap_or_else(|| String::from(ALLOC_CONTROLS_OFF));
        let gen_note = format!("main_bank[gf={},da={}] {go_note} {controls} q_consumer_triples={} qsizes[range_per_word={},conv_bcc_per_lane={},reserve_bits={}]", plan.gf_triples, plan.dabits, plan.fq_triples, plan.range_products_per_word, plan.products_per_lane, run.cli.qres);
        let mut state = self.state();
        let (tg, bg, cg) = state
            .bank_start
            .ok_or_else(|| anyhow!("the bank's start was not recorded"))?;
        let measures = Measures {
            gen_ms: tg.elapsed().as_secs_f64() * 1e3,
            gen_bytes: party.bytes_sent() - bg,
            gen_cpu: cpu_s() - cg,
            gen_peak: peak_mb(),
            gen_note,
            cpu_after_gen: cpu_s(),
            groups_start: state.groups_start,
            groups_after_gen: party.send_groups(),
            prep_ms: 0.0,
            prep_bytes: 0,
            groups_after_prep: 0,
        };
        state.measures = Some(measures);
        Ok(())
    }
}

impl<L: PartyLevel> Hooks for PartyHooks<'_, '_, L> {
    fn stage(&self, name: &str) {
        let now = self.now();
        let mut state = self.state();
        let (t0, b0) = state.last_mark.unwrap_or(now);
        mark(&mut state.stage, name, t0, b0, self.run.party);
        state.last_mark = Some(self.now());
    }

    fn note(&self, text: &str) {
        self.state().stage.push(text.to_string());
    }

    fn main_bank_starting(&self) {
        let party = self.run.party;
        let mut state = self.state();
        state.groups_start = party.send_groups();
        state.bank_start = Some((Instant::now(), party.bytes_sent(), cpu_s()));
    }

    fn main_bank_ready(&self, bank: &BankSummary<'_>) -> std::result::Result<(), String> {
        self.bank_ready(bank).map_err(|e| format!("{e:#}"))
    }

    fn nonce_dealt(&self) {
        let now = self.now();
        self.state().nonce_dealt_at = Some(now);
    }

    fn nonce_checked(&self) -> std::result::Result<(), String> {
        let cheat = self.run.cli.cheat.as_str();
        if cheat.starts_with("n_") {
            return Err(format!("nonce cheat {cheat} was accepted"));
        }
        Ok(())
    }

    fn fresh_bank(&self, fresh: &FreshBankSummary, phase: &str) -> Option<String> {
        add_hash_counts(&fresh.hash_counts);
        Some(format!(
            "qfallback{}=[{},for={}]",
            fresh.index,
            fresh_note(fresh.count, fresh.instances, fresh.flights),
            phase
        ))
    }
}

/// The nonce of the entry at this party: its share of the pooled `y`, its own contribution, and
/// `A` (expanded from the public key). Read only by the test fixtures (the golden diagnostic,
/// `--prefix`), which a build without the feature `test-deterministic` does not have.
#[cfg_attr(not(feature = "test-deterministic"), allow(dead_code))]
struct Nonce<L: PartyLevel> {
    pooled: <L as MlDsaLevel>::S1Vec,
    my_contrib: Option<<L as MlDsaLevel>::S1Vec>,
    a: <L as MlDsaLevel>::AMatrix,
}

type S1<L> = <L as MlDsaLevel>::S1Vec;

/// The coefficients `values` (flat, `poly * N + coefficient`) as a vector of `L`.
fn s1_of<L: PartyLevel, V: Copy + Into<u64>>(values: &[V]) -> S1<L> {
    let mut vector = L::s1_zero();
    for (c, &value) in values.iter().enumerate() {
        vector.poly_mut(c / N).coeffs[c % N] = value.into() as u32;
    }
    vector
}

/// Prints the `V505 ... NONCE-<kind>` line of a detected nonce cheat (`ncheck` is the check's
/// wall time in ms and the bytes it sent) and checks that the detection is the one the fixture
/// expects ([`expected_nonce_detection`]). Both paths call it.
fn report_nonce_detection<L: PartyLevel>(
    run: &Run<'_, L>,
    kind: &str,
    detail: &str,
    (ncheck_ms, ncheck_bytes): (f64, u64),
    stage: &[String],
) -> Result<()> {
    let cli = run.cli;
    let cheat = cli.cheat.as_str();
    println!("V505 PARTY {} cheat={cheat} ncheck={} kn={} NONCE-{kind} {detail} ncheck_ms={ncheck_ms:.1} ncheck_bytes={ncheck_bytes} {}", run.id, cli.ncheck, cli.kn, stage.join(" "));
    ensure!(
        expected_nonce_detection(&run.roles, &cli.ncheck, cheat, kind, detail),
        "unexpected nonce-check outcome"
    );
    Ok(())
}

/// Whether a nonce-check detection `(kind, detail)` is the one the fixture expects for `cheat`
/// under the nonce check `ncheck`. The cheating dealers are the last two parties of `roles`; the
/// checks number the words lane by lane, dealer by dealer (in a committee of 5, lane 0 of dealer
/// 5 is word 4 and lane 1 of dealer 5 is word 9).
fn expected_nonce_detection(
    roles: &Roles,
    ncheck: &str,
    cheat: &str,
    kind: &str,
    detail: &str,
) -> bool {
    let (last, second_last) = (roles.last, roles.second_last);
    let flagged_last = format!("flagged=[(0, {last})]");
    let flagged_pair = format!("flagged=[(0, {second_last}), (0, {last})]");
    let lane0_word = format!("nonzero_residual_words=[{}]", roles.nonce_word(0, last));
    let lane1_word = format!("nonbit_words=[{}]", roles.nonce_word(1, last));
    match (ncheck, cheat) {
        ("masked", "n_lo") | ("masked", "n_hi") | ("masked", "n_wrap") => {
            kind == "REJECT" && detail == format!("stage=sigma_range {flagged_last}")
        }
        ("masked", "n_cancel") => {
            kind == "REJECT" && detail == format!("stage=sigma_range {flagged_pair}")
        }
        ("masked", "n_badshare") | ("masked", "n_cancelpoly") => {
            kind == "ABORT" && detail.starts_with("stage=beta_open")
        }
        ("masked", "n_maskmis") => {
            kind == "REJECT" && detail == format!("stage=nlink_link {lane0_word}")
        }
        ("dp", "n_hi") => kind == "REJECT" && detail == format!("stage=dp_range {flagged_last}"),
        ("dp", "n_lo") | ("dp", "n_wrap") | ("dp", "n_maskmis") | ("dp", "n_cancel") => {
            kind == "REJECT" && detail == format!("stage=dlink_link {lane0_word}")
        }
        ("dp", "n_badshare") | ("dp", "n_cancelpoly") => {
            kind == "ABORT" && detail.starts_with("stage=dlink_residual_open")
        }
        ("nq", "n_hi") => kind == "REJECT" && detail == format!("stage=nq_range {flagged_last}"),
        ("nq", "n_lo") | ("nq", "n_wrap") | ("nq", "n_maskmis") | ("nq", "n_cancel") => {
            kind == "REJECT" && detail == format!("stage=nq_link {lane0_word}")
        }
        ("nq", "n_badshare") | ("nq", "n_cancelpoly") => {
            kind == "ABORT" && detail.starts_with("stage=nq_resid_open")
        }
        ("nq", "n_qbit2") | ("nq", "n_qbitm1") => {
            kind == "REJECT" && detail == format!("stage=nq_bitness {lane1_word}")
        }
        _ => false,
    }
}

/// An attempt whose clearance accept bit is 0 ends before the entry: prints the `V535 ...
/// ATTEMPT-REJECT` line.
fn report_attempt_reject<L: PartyLevel>(
    run: &Run<'_, L>,
    m: &Measures,
    stage: &[String],
    alloc_summary: &str,
) {
    let cli = run.cli;
    println!("V535 PARTY {} seed={} attempt={} ATTEMPT-REJECT accept=0 alloc=[{}] gen_ms={:.1} gen_bytes={} gen_cpu_s={:.2} gen_peak_MB={:.1} consumer_cpu_s={:.2} prep_ms={:.1} prep_bytes={} setup_ms={:.1} peak_final_MB={:.1} {} {}", run.id, cli.seed, cli.attempt, alloc_summary, m.gen_ms, m.gen_bytes, m.gen_cpu, m.gen_peak, cpu_s() - m.cpu_after_gen, m.prep_ms, m.prep_bytes, run.setup_ms, peak_mb(), m.gen_note, stage.join(" "));
}

/// What the test steps after the online rounds share at one member: the signing set and its
/// ledgers (`talus_mpc::attempt::MemberLedgers`).
struct Member {
    s_set: Vec<u32>,
    coordinator: u32,
    in_s: bool,
    ledgers: MemberLedgers,
}

/// The result-line fields of the online steps.
#[derive(Default)]
struct OnlineReport {
    state_bytes: usize,
    alloc_summary: String,
    post_seal_refused: bool,
    consumer_cpu: f64,
    preflight_ok: bool,
    rows_sent: u64,
    outcome: String,
    c_hex: String,
    fresh_after_reject: String,
    repeat: String,
    golden: String,
    groups_after_commit: u64,
    groups_after_r1: u64,
    groups_after_r2: u64,
}

/// Steps 7-11 after the driver's online rounds: the round results into the report (a signature
/// is exported, `V536-EXPORT`, TEST-ONLY, for an INDEPENDENT verifier), the check after a
/// preflight rejection, the repeat request and the golden diagnostic; then the `V535` result
/// line and the checks of the expected outcome of the test switches.
async fn after_online<L: PartyLevel>(
    run: &Run<'_, L>,
    ctx: Ctx<'_, Net<'_>>,
    steps: Steps<'_, '_, L>,
    online: attempt::Online<L>,
    msg: &[u8],
) -> Result<()> {
    let Steps {
        measures,
        nonce,
        mut stage,
        mut report,
        ..
    } = steps;
    let (measures, nonce) = (
        measures.ok_or_else(|| anyhow!("no measurements"))?,
        nonce.ok_or_else(|| anyhow!("no nonce"))?,
    );
    let entry = &online.entry;
    // retained per-entry state: roster, agg, com, ctx, own row (ctx-prefixed), salt, own nonce share
    report.state_bytes = 32 * entry.roster.len() + 32 * 3 + entry.row.len() + 32 + 4 * L::L * N;
    report.alloc_summary = online.seal_summary.clone();
    let round1_w1 = round1_report::<L>(&online.round1, &mut report);
    round2_report(run, &online.round2, msg, &mut report);
    let s_set = run.roles.signing_set.clone();
    let in_s = s_set.contains(&run.id);
    let mut member = Member {
        s_set,
        coordinator: run.roles.coordinator(),
        in_s,
        ledgers: online.ledgers,
    };
    fresh_after_reject(&mut member, entry.sid, &mut report);
    online_repeat(run, ctx, entry.sid, &mut member, &mut report, &mut stage).await?;
    report.golden = test_paths::golden_diagnostic(run, &nonce, round1_w1.as_ref()).await?;
    print_result(run, &measures, &member, &report, &stage);
    check_expectations(run, &member, &report, round1_w1.is_none())
}

/// Round 1's result-line fields; the decoded `w1`, if round 1 accepted.
fn round1_report<L: PartyLevel>(
    round1: &Round1Result<<L as MlDsaLevel>::S2Vec>,
    report: &mut OnlineReport,
) -> Option<<L as MlDsaLevel>::S2Vec> {
    report.preflight_ok = !matches!(round1.outcome, Round1Outcome::PreflightRejected(_));
    report.rows_sent = round1.rows_sent;
    report.outcome = round1.outcome.to_string();
    match &round1.outcome {
        Round1Outcome::Accepted(w1) => Some(w1.clone()),
        _ => None,
    }
}

/// Round 2's result-line fields (`c_tilde8=`, the outcome); a signature is exported
/// (`V536-EXPORT`, TEST-ONLY) for an INDEPENDENT verifier: FIPS pkEncode, sigEncode, message
/// (empty context).
fn round2_report<L: PartyLevel>(
    run: &Run<'_, L>,
    round2: &Round2Result<L>,
    msg: &[u8],
    report: &mut OnlineReport,
) {
    report.c_hex = match &round2.challenge {
        Some(c_tilde) => ledger::hex(&c_tilde.as_ref()[..CHALLENGE_PREFIX_BYTES]),
        None => String::from("none"),
    };
    if let Some(text) = round2.outcome.report() {
        report.outcome = text;
    }
    if let Round2Outcome::Aggregated(AggregateOutcome::Signed { signature, .. }) = &round2.outcome {
        println!(
            "V536-EXPORT pk={} sig={} msg={}",
            ledger::hex(&run.pk.to_bytes()),
            ledger::hex(&signature.to_bytes()),
            ledger::hex(msg)
        );
    }
}

/// After a preflight rejection the fresh entry must still be unconsumed (checked by consuming
/// it now, outside the protocol, so that the repeat request behaves as in the accepted run).
fn fresh_after_reject(on: &mut Member, sid: [u8; 32], report: &mut OnlineReport) {
    report.fresh_after_reject = String::from("n/a");
    if on.in_s && !report.preflight_ok {
        report.fresh_after_reject = format!(
            "{}",
            on.ledgers
                .memory
                .try_consume(&sid, &on.s_set, &on.s_set)
                .is_ok()
        );
        if let Some(d) = on.ledgers.durable.as_ref() {
            on.ledgers.note = format!("durable_after_reject_spent={}", d.is_spent(&sid));
        }
    }
}

/// Step 10, repeat request on the consumed entry (`protocol::online::repeat`): refused by the
/// ledgers before any reveal or response.
async fn online_repeat<L: PartyLevel>(
    run: &Run<'_, L>,
    ctx: Ctx<'_, Net<'_>>,
    sid: [u8; 32],
    on: &mut Member,
    report: &mut OnlineReport,
    stage: &mut Vec<String>,
) -> Result<()> {
    let (t0, b0) = (Instant::now(), run.party.bytes_sent());
    let repeat_input = RepeatInput {
        sid,
        signing_set: &on.s_set,
        coordinator: on.coordinator,
        message: REPEAT_MESSAGE,
        rounds: RepeatRounds::NETWORKED_RUN,
    };
    report.repeat = repeat::run(ctx, &repeat_input, &mut on.ledgers)
        .await?
        .to_string();
    mark(stage, "repeat", t0, b0, run.party);
    Ok(())
}

/// The `V535 PARTY ...` result line of a run that reached the online rounds.
fn print_result<L: PartyLevel>(
    run: &Run<'_, L>,
    m: &Measures,
    on: &Member,
    r: &OnlineReport,
    stage: &[String],
) {
    let cli = run.cli;
    let e4q = hash_count_field();
    let groups = format!(
        "send_groups[gen={},offline_consumer={},commit={},round1={},round2={}]",
        m.groups_after_gen - m.groups_start,
        m.groups_after_prep - m.groups_after_gen,
        r.groups_after_commit - m.groups_after_prep,
        r.groups_after_r1 - r.groups_after_commit,
        r.groups_after_r2 - r.groups_after_r1
    );
    println!(
        "V535 PARTY {} seed={} attempt={} entry_cheat={} req_cheat={} in_S={} outcome=[{}] preflight_ok={} rows_sent={} entry_fresh_after_reject={} repeat={} c_tilde8={} r1_cheat={} profile={} keygen=TEST-fixed-key {e4q} {} {} alloc=[{}] post_seal_alloc_refused={} delay_ms={} {groups} gen_ms={:.1} gen_bytes={} gen_cpu_s={:.2} gen_peak_MB={:.1} consumer_cpu_s={:.2} cpu_total_s={:.2} peak_final_MB={:.1} prep_ms={:.1} prep_bytes={} state_bytes={} setup_ms={:.1} {} {}",
        run.id, cli.seed, cli.attempt, cli.entry_cheat, cli.req_cheat, on.in_s, r.outcome, r.preflight_ok, r.rows_sent, r.fresh_after_reject, r.repeat, r.c_hex, cli.r1_cheat, cli.profile,
        on.ledgers.note, r.golden, r.alloc_summary, r.post_seal_refused, cli.flight_delay_ms,
        m.gen_ms, m.gen_bytes, m.gen_cpu, m.gen_peak, r.consumer_cpu, cpu_s(), peak_mb(), m.prep_ms, m.prep_bytes, r.state_bytes, run.setup_ms, m.gen_note, stage.join(" ")
    );
}

/// The expected outcome of the run's test switches at a member of the signing set: the repeat
/// request refused; a preflight rejection that sent no row and consumed nothing; an altered
/// reveal ending honest members' round 1; the durable ledger refusing the repeat; a correct
/// `w1` and a signature or a rejected response (honest run), or the decoder's rejection
/// (`cor_nonbit`).
fn check_expectations<L: PartyLevel>(
    run: &Run<'_, L>,
    on: &Member,
    r: &OnlineReport,
    no_w1: bool,
) -> Result<()> {
    let cli = run.cli;
    if !on.in_s {
        return Ok(());
    }
    let (outcome, durable_note) = (&r.outcome, &on.ledgers.note);
    ensure!(
        r.repeat == "REFUSED-REPLAY",
        "repeat request was not refused"
    );
    if cli.req_cheat != "none" {
        let want = match cli.req_cheat.as_str() {
            "msg" => "message",
            "sid" => "sid",
            _ => "quorum",
        };
        ensure!(
            *outcome == format!("PREFLIGHT-REJECT reason={want}"),
            "preflight did not reject the altered {want}: {outcome}"
        );
        ensure!(
            r.rows_sent == 0 && r.fresh_after_reject == "true",
            "rejection sent rows or consumed the entry"
        );
        ensure!(
            durable_note == "durable_after_reject_spent=false",
            "durable tombstone written before/despite a preflight rejection: {durable_note}"
        );
        ensure!(
            no_w1,
            "a Round-1 word was decoded after a preflight rejection"
        );
        return Ok(());
    }
    if cli.r1_cheat != "none" {
        if run.id != run.roles.revealer() {
            let want = if cli.r1_cheat == "leaf" {
                "ROUND1-LEAF-ABORT"
            } else {
                "ROUND1-MISSING-REVEAL"
            };
            ensure!(
                outcome.starts_with(want),
                "honest member did not end Round 1 with {want}: {outcome}"
            );
            ensure!(
                no_w1 && r.c_hex == "none",
                "honest member decoded a word or computed a challenge under --r1-cheat"
            );
        }
        return Ok(());
    }
    if cli.ledger_dir.is_some() {
        ensure!(
            durable_note.contains("durable_repeat=Err(Replay)"),
            "durable ledger did not refuse the repeat: {durable_note}"
        );
    }
    match cli.entry_cheat.as_str() {
        "none" => {
            ensure!(
                os_randomness() || r.golden == "w1_vs_fips_mismatches=0",
                "decoded w1 differs from FIPS HighBits(A y)"
            );
            if run.id == run.roles.coordinator() {
                ensure!(
                    outcome == "SIGNED fips_verify=true" || outcome.starts_with("ROUND2-REJECT"),
                    "unexpected outcome {outcome}"
                );
            }
        }
        _ => ensure!(
            outcome.starts_with("ROUND1-REJECT decoder=NonBit { index: 0"),
            "cor_nonbit was not rejected by the decoder"
        ),
    }
    Ok(())
}

/// The message of the repeat request (step 10), a test fixture: any message other than the
/// entry's own shows that the ledger refuses the entry whatever is to be signed.
const REPEAT_MESSAGE: &[u8] = b"a second message";
/// Bytes of the challenge `c~` printed in the result line (`c_tilde8=`).
const CHALLENGE_PREFIX_BYTES: usize = 8;

/// The protocol context of the entry and the online rounds, with the entry, request and Round-1
/// switches when built with them.
fn round1_ctx<'a, L: PartyLevel>(net: &'a Net<'a>, t: usize) -> Result<Ctx<'a, Net<'a>>> {
    let ctx = protocol_ctx::<L>(net, t)?;
    #[cfg(feature = "fault-injection")]
    let ctx = ctx.with_faults(fault_switches::round1());
    Ok(ctx)
}

// The durable one-use ledger is talus_mpc::durable_ledger. This binary keeps the capture of
// its own message file; the ledger probe and the test writers of `--probe-fault` are in
// `networked_party/ledger_probe.rs`, part of `test_paths` (test builds only).

/// The largest message file a member reads (1 MiB). Source: the harness's bound.
const MAX_MESSAGE_BYTES: u64 = 1 << 20;
/// Entries a one-use ledger holds (in memory and durable): the per-key cap of the level
/// (`talus_mpc::nonce_ledger::q_s_cap`: `2^14` at ML-DSA-65, the harness's cap, and ML-DSA-87;
/// `2^13` at ML-DSA-44).
fn ledger_cap<L: MlDsaLevel>() -> usize {
    usize::try_from(talus_mpc::nonce_ledger::q_s_cap::<L>()).expect("the cap fits usize")
}

/// capture this member's own local input ONCE (regular file, bounded, size stable while reading).
fn capture_message(p: &std::path::Path) -> Result<Vec<u8>> {
    use std::io::Read;
    let lmd =
        std::fs::symlink_metadata(p).with_context(|| format!("--msg-file {}", p.display()))?;
    ensure!(
        !lmd.file_type().is_symlink(),
        "--msg-file must not be a symlink"
    );
    let f = std::fs::File::open(p).with_context(|| format!("open --msg-file {}", p.display()))?;
    let md = f.metadata().context("--msg-file metadata")?;
    ensure!(
        md.is_file() && md.len() <= MAX_MESSAGE_BYTES,
        "--msg-file must be a regular file of at most 1 MiB"
    );
    let mut b = Vec::new();
    f.take(MAX_MESSAGE_BYTES + 1)
        .read_to_end(&mut b)
        .context("read --msg-file")?;
    ensure!(
        b.len() as u64 <= MAX_MESSAGE_BYTES && b.len() as u64 == md.len(),
        "--msg-file changed while it was read"
    );
    Ok(b)
}

#[cfg(test)]
mod fault_switch_tests {
    use super::*;

    #[test]
    fn only_the_fault_binary_accepts_the_library_fault_switches() {
        let fault_binary = env!("CARGO_BIN_NAME") == FAULT_BINARY;
        assert_eq!(
            ACCEPTS_FAULT_SWITCHES,
            fault_binary && cfg!(feature = "fault-injection")
        );
        assert!(same_name("networked_party", "networked_party"));
        assert!(!same_name("networked_party", FAULT_BINARY));
        assert!(!same_name("networked_party_fault", FAULT_BINARY));
    }

    #[test]
    fn the_roles_of_the_harness_committee_are_the_frozen_parties() {
        let roles = Roles::new(5, default_signing_set(3)).expect("roles");
        assert_eq!(roles.signing_set, [1, 2, 3]);
        assert_eq!((roles.last, roles.second_last, roles.first), (5, 4, 1));
        assert_eq!(
            (roles.coordinator(), roles.revealer(), roles.row_cheater()),
            (1, 2, 3)
        );
        assert_eq!(roles.other_quorum(), [1, 2, 4]);
        assert_eq!((roles.nonce_word(0, 5), roles.nonce_word(1, 5)), (4, 9));
        assert!(expected_nonce_detection(
            &roles,
            "nq",
            "n_qbit2",
            "REJECT",
            "stage=nq_bitness nonbit_words=[9]"
        ));
        assert!(expected_nonce_detection(
            &roles,
            "masked",
            "n_cancel",
            "REJECT",
            "stage=sigma_range flagged=[(0, 4), (0, 5)]"
        ));
        assert!(expected_nonce_detection(
            &roles,
            "dp",
            "n_lo",
            "REJECT",
            "stage=dlink_link nonzero_residual_words=[4]"
        ));
    }

    /// The arguments every run needs, under `profile`, followed by `extra`, with the defaults of
    /// ML-DSA-65.
    fn cli_of(profile: &str, extra: &[&str]) -> Cli {
        raw_cli_of(profile, extra).with_level_defaults::<MlDsa65>()
    }

    /// The arguments every run needs, under `profile`, followed by `extra`, as parsed.
    fn raw_cli_of(profile: &str, extra: &[&str]) -> Cli {
        let required = [
            "networked_party",
            "--config",
            "c.toml",
            "--config-sha3",
            "00",
            "--certs-dir",
            "certs",
            "--profile",
            profile,
        ];
        Cli::parse_from(required.iter().chain(extra))
    }

    #[test]
    fn the_defaults_are_the_measured_configuration() {
        let cli = cli_of("os-model", &[]);
        let profile = (
            cli.k,
            cli.kn,
            cli.ncheck.as_str(),
            cli.qmask,
            cli.gate.as_str(),
            cli.mask_mode.as_str(),
            cli.bit_check.as_str(),
        );
        assert_eq!(profile, (1536, 1280, "nq", true, "field", "dabit2", "agg"));
        check_os_model_arguments::<MlDsa65>(&cli).expect("os-model accepts the defaults");
        require_checked_nonce::<MlDsa65>(&cli).expect("the defaults give a checked nonce");
        assert!(cli_of("test-deterministic", &["--qmask"]).qmask);
        assert!(!cli_of("test-deterministic", &["--qmask", "false"]).qmask);
    }

    #[test]
    fn the_level_sets_the_default_dimensions() {
        let cli = raw_cli_of("os-model", &[]);
        assert_eq!(cli.level, 65, "the default level is ML-DSA-65");
        let at = |cli: &Cli| (cli.k, cli.kn);
        assert_eq!(
            at(&raw_cli_of("os-model", &[]).with_level_defaults::<MlDsa65>()),
            (1536, 1280)
        );
        let at_44 = raw_cli_of("os-model", &["--level", "44"]).with_level_defaults::<MlDsa44>();
        assert_eq!((at_44.level, at(&at_44)), (44, (1024, 1024)));
        let at_87 = raw_cli_of("os-model", &["--level", "87"]).with_level_defaults::<MlDsa87>();
        assert_eq!((at_87.level, at(&at_87)), (87, (2048, 1792)));
        check_os_model_arguments::<MlDsa44>(&at_44).expect("full ML-DSA-44 dimensions");
        check_os_model_arguments::<MlDsa87>(&at_87).expect("full ML-DSA-87 dimensions");
        // the ML-DSA-65 shape is not the full shape of another level
        let wrong = raw_cli_of("os-model", &["--k", "1536", "--kn", "1280"])
            .with_level_defaults::<MlDsa87>();
        assert!(check_os_model_arguments::<MlDsa87>(&wrong).is_err());
        let explicit =
            raw_cli_of("test-deterministic", &["--kn", "32"]).with_level_defaults::<MlDsa44>();
        assert_eq!(at(&explicit), (1024, 32));
    }

    #[test]
    fn the_test_profile_exists_only_in_a_test_build() {
        check_profile(&cli_of("os-model", &[])).expect("os-model is always accepted");
        let test_profile = check_profile(&cli_of("test-deterministic", &[]));
        assert_eq!(test_profile.is_ok(), cfg!(feature = "test-deterministic"));
        assert!(check_profile(&cli_of("deterministic", &[])).is_err());
        if !cfg!(feature = "test-deterministic") {
            // the profile switch is never set here: a default build draws from the OS regardless
            assert!(
                os_randomness(),
                "a build without the test profile takes every stream from the OS"
            );
        }
    }

    #[test]
    fn the_ledger_probe_exists_only_in_a_test_build() {
        let cli = cli_of(
            "os-model",
            &["--ledger-probe", "open", "--probe-fault", "persist-fail"],
        );
        // a default build gives the probe no exemption from the os-model check, and refuses it
        let checked = check_os_model_arguments::<MlDsa65>(&cli);
        assert_eq!(checked.is_ok(), cfg!(feature = "test-deterministic"));
        if !cfg!(feature = "test-deterministic") {
            let refused = test_paths::ledger_probe::<MlDsa65>(&cli, "open").expect_err("refused");
            assert!(refused.to_string().contains("test-deterministic"));
        }
    }

    #[test]
    fn a_nonce_check_without_a_checked_nonce_exists_only_in_the_fault_build() {
        for extra in [
            &["--ncheck", "masked"][..],
            &["--ncheck", "dp"],
            &["--kn", "32"],
        ] {
            let refused =
                require_checked_nonce::<MlDsa65>(&cli_of("test-deterministic", extra)).is_err();
            assert_eq!(refused, !cfg!(feature = "fault-injection"), "{extra:?}");
        }
    }

    #[test]
    fn a_partial_range_check_runs_only_with_the_test_masks() {
        let refused = |extra: &[&str]| {
            require_test_masks_for_partial_check::<MlDsa65>(&cli_of("test-deterministic", extra))
                .is_err()
        };
        assert!(refused(&["--kn", "32"]));
        assert!(!refused(&["--kn", "32", "--qmask", "false"]));
        assert!(!refused(&["--kn", "32", "--ncheck-only"]));
        assert!(!refused(&[]));
        assert!(!refused(&[
            "--ncheck", "masked", "--kn", "32", "--qmask", "false"
        ]));
    }

    #[test]
    fn the_roles_follow_another_committee_and_signing_set() {
        let roles = Roles::new(7, vec![2, 3, 5, 7]).expect("roles");
        assert_eq!((roles.last, roles.second_last, roles.first), (7, 6, 1));
        assert_eq!(
            (roles.coordinator(), roles.revealer(), roles.row_cheater()),
            (2, 3, 7)
        );
        assert_eq!(roles.other_quorum(), [1, 2, 3, 5]);
        assert_eq!(
            Roles::new(3, vec![1, 2, 3]).expect("roles").other_quorum(),
            [1, 2]
        );
        assert!(expected_nonce_detection(
            &roles,
            "nq",
            "n_hi",
            "REJECT",
            "stage=nq_range flagged=[(0, 7)]"
        ));
    }
}

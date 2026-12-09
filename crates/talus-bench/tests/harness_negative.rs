//! Negative-test matrix for the frozen networked harness (`e2e_v651_tags`).
//!
//! Every fault-injection switch of the harness is run on localhost (five processes) and the
//! test asserts, per party, the exit status and the line that records the detection and its
//! stage. Honest control runs of the test variants show that the same checks accept when no
//! fault is injected. The matrix with the stages is documented in `docs/NEGATIVE_TESTS.md`;
//! keep the two in sync.
//!
//! Slow (56 five-party runs, about 5 minutes on 3 cores): ignored by default. Run with
//!
//! ```text
//! cargo test --release -p talus-bench --test harness_negative -- --ignored --nocapture --test-threads 1
//! ```
//!
//! Environment:
//! * `TALUS_NEG_FILTER=<substring>` runs only the matching cases;
//! * `TALUS_NEG_DISCOVER=1` prints each party's outcome without asserting (to build the table);
//! * `TALUS_NEG_PORT_BASE`: run k uses base + 10k (default: the first five bindable ports in
//!   the harness port window, per run);
//! * `TALUS_NEG_TIMEOUT_SECS`: hard limit per run (default 600);
//! * `TALUS_NEG_SETTLE_SECS`: grace period for the cases that expect a stalled party
//!   (default 60);
//! * `TALUS_NEG_WORK`: work directory;
//! * `TALUS_PARTY_BINARY=networked_party` runs the cases against `networked_party` (the steps
//!   moved into the library so far) instead of the frozen harness (unset, empty or
//!   `e2e_v651_tags`: the frozen harness; any other value is refused). The log names the binary
//!   that ran. The expectations are the
//!   frozen harness's, except where a case states its own for that binary
//!   (`Case::library_expect`: `five honest`, because that binary runs the conversion only with
//!   `--qmask` and so stops the honest `--mask-mode five` run at step 6 with its own error). The
//!   switches of the moved steps (`--cheat n_*`, `--chunk-cheat`, `--agg-fault`, `--qcheat
//!   q_sqbad|q_nonsq|q_s0|q_mref`, `--entry-cheat`, `--req-cheat`, `--r1-cheat`) act through
//!   the library's `FaultInjector` and exist only in the test binary `networked_party_faults`,
//!   which Cargo builds only with `--features fault-injection`; with the feature this variable
//!   selects that binary, without it `networked_party`, which refuses those switches.
//!
//! With `--features fault-injection`, `library_fault_points_are_detected` runs the cases that
//! only the library path has, against `networked_party_faults`: `--conversion-fault skew`
//! (decomposition and clearance).
//!
//! Most switches are only accepted under `--profile test-deterministic` (the os-model profile
//! refuses all of them, which `os_profile_rejects_secret_exposing_and_fixed_rng_branches`
//! checks in the binary's unit tests).

mod harness_support;

use std::time::Duration;

use harness_support::{
    env_or, fresh_work_dir, looks_like_mesh_failure, port_base, run_parties_of, wait_for_parties,
    PartyBinary, PartyRun, RunLimits, CHECK_LINE_PREFIX, FULL_ARGS, N_PARTIES, PARTY_BINARY_ENV,
    RESULT_LINE_PREFIX,
};

/// Number of cases in the matrix (53 fault switches and branch fixtures, 3 honest controls).
/// `docs/NEGATIVE_TESTS.md` and the CI comment quote it.
const CASE_COUNT: usize = 56;

/// Hard limit per five-party run.
const DEFAULT_TIMEOUT_SECS: u64 = 600;
/// Grace period after the first failing party for cases with `settle: true`. The detecting
/// parties exit within seconds of the fault; the frozen harness's own round timeout is 300 s.
const DEFAULT_SETTLE_SECS: u64 = 60;
/// Extra tries of a case whose run failed at mesh bring-up (busy or reserved port).
const MESH_RETRIES: u32 = 2;
/// Result lines are cut to this many characters in failure reports.
const REPORT_LINE_CHARS: usize = 240;

/// Which configuration a case starts from.
#[derive(Clone, Copy)]
enum Base {
    /// The measured configuration (nq nonce check, F_q masks, daBit-direct, field gates,
    /// aggregate bit check), full ML-DSA-65 shape, `--seed 2` (passes clearance).
    Full,
    /// Test variant: masked nonce check, mask-mode five (party-1 daBit dealer), small shape
    /// (k = 64, kn = 32), bit gates, the original bit check. Every value is explicit, since
    /// `networked_party`'s defaults are the Full configuration's (the frozen harness's are
    /// these); for `networked_party` also `--qmask false`. k = 64 because with the default k = 16 the harness's daBit bank is
    /// sized for 18-bit words while the masked link check takes 23-bit words, so even an honest
    /// run stops with a daBit shortage before the checks. An honest run of this variant still
    /// stops later, at a GF(2^8) triple shortage in the conversion (step 6); every fault below
    /// is detected before that point.
    Masked,
    /// Test variant: dp nonce check, small shape (k = 64, kn = 32), field gates, mask-mode five,
    /// the original bit check (explicit, as for `Masked`). With bit gates the dp range check fails
    /// on an ill-typed opening even in an honest run.
    Dp,
}

impl Base {
    /// The arguments of the configuration for `binary`.
    fn args(self, binary: PartyBinary) -> Vec<String> {
        let mut args: Vec<&str> = match self {
            Base::Full => FULL_ARGS
                .iter()
                .copied()
                .chain(["--seed", "2", "--attempt", "0"])
                .collect(),
            Base::Masked => {
                vec![
                    "--profile",
                    "test-deterministic",
                    "--ncheck",
                    "masked",
                    "--k",
                    "64",
                    "--kn",
                    "32",
                    "--gate",
                    "bit",
                    "--mask-mode",
                    "five",
                    "--bit-check",
                    "orig",
                    "--seed",
                    "1",
                ]
            }
            Base::Dp => vec![
                "--profile",
                "test-deterministic",
                "--ncheck",
                "dp",
                "--k",
                "64",
                "--kn",
                "32",
                "--gate",
                "field",
                "--mask-mode",
                "five",
                "--bit-check",
                "orig",
                "--seed",
                "1",
            ],
        };
        let test_variant = !matches!(self, Base::Full);
        if test_variant && binary != PartyBinary::Frozen {
            // networked_party's full-field masks are on by default; the frozen harness takes
            // `--qmask` only as a flag and has them off by default.
            args.extend(["--qmask", "false"]);
        }
        args.into_iter().map(String::from).collect()
    }
}

/// Expected result of one party, with a substring of its log that records the outcome.
#[derive(Clone, Copy)]
enum Expect {
    /// Exits with status 0 and logs the line.
    Succeeds(&'static str),
    /// Exits with a non-zero status and logs the line.
    Fails(&'static str),
    /// Either fails as in `Fails`, or is still waiting when the settle period ends and is
    /// killed by the launcher (only for cases with `settle: true`).
    FailsOrStalls(&'static str),
}

use Expect::{Fails, FailsOrStalls, Succeeds};

struct Case {
    name: &'static str,
    base: Base,
    args: &'static [&'static str],
    /// One expectation per party 1..=5.
    expect: [Expect; 5],
    /// The expectations for `networked_party` and `networked_party_faults` where they differ
    /// from the frozen harness's by design (each such case is documented in
    /// `docs/NEGATIVE_TESTS.md`); `None` means the same as `expect`.
    library_expect: Option<[Expect; 5]>,
    /// A substring that at least one party's log must contain (for outcomes whose reporting
    /// party is timing-dependent, and for branch fixtures).
    any: Option<&'static str>,
    /// Stop the run `TALUS_NEG_SETTLE_SECS` after the first failing party (see
    /// [`RunLimits::settle`]).
    settle: bool,
}

const fn every_party(e: Expect) -> [Expect; 5] {
    [e, e, e, e, e]
}

/// A run that still signs: party 1 aggregates, 2 and 3 send responses, 4 and 5 are not in S.
const SIGNS: [Expect; 5] = [
    Succeeds("outcome=[SIGNED fips_verify=true]"),
    Succeeds("outcome=[ROUND2-SENT]"),
    Succeeds("outcome=[ROUND2-SENT]"),
    Succeeds("outcome=[not-in-S]"),
    Succeeds("outcome=[not-in-S]"),
];

/// Parties 1-3 (the signing set) log `line`; parties 4 and 5 are not in S.
const fn signers_report(line: &'static str) -> [Expect; 5] {
    [
        Succeeds(line),
        Succeeds(line),
        Succeeds(line),
        Succeeds("outcome=[not-in-S]"),
        Succeeds("outcome=[not-in-S]"),
    ]
}

type Args = &'static [&'static str];

fn case(name: &'static str, base: Base, args: Args, expect: [Expect; 5]) -> Case {
    Case {
        name,
        base,
        args,
        expect,
        library_expect: None,
        any: None,
        settle: false,
    }
}

impl Case {
    /// The expectations of this case for `binary`.
    fn expect_for(&self, binary: PartyBinary) -> [Expect; 5] {
        match (binary, self.library_expect) {
            (PartyBinary::Frozen, _) | (_, None) => self.expect,
            (_, Some(library)) => library,
        }
    }
}

/// Where `networked_party` stops a run of the `--mask-mode five` test variant: the GF(2^8)
/// bit-gate conversion of that variant is not part of the library (the library converts only
/// on F_q masks), so the run ends at step 6, right after the opening of `B'`, with
/// this error. The frozen harness ends at the same point with a GF(2^8) triple shortage.
const LIBRARY_STOPS_AT_THE_CONVERSION: &str =
    "the conversion runs only on F_q masks: run with --qmask";

/// Every party exits 0 and logs `line`.
fn all_report(name: &'static str, base: Base, args: Args, line: &'static str) -> Case {
    case(name, base, args, every_party(Succeeds(line)))
}

/// Every party exits with an error that contains `line`.
fn all_fail(name: &'static str, base: Base, args: Args, line: &'static str) -> Case {
    case(name, base, args, every_party(Fails(line)))
}

fn cases() -> Vec<Case> {
    let mut all = honest_controls();
    all.extend(nonce_check_cases());
    all.extend(mask_link_cases());
    all.extend(online_cases());
    all.extend(allocator_cases());
    all.extend(generator_cases());
    all
}

/// Honest runs of the test variants: the checks the fault cases exercise accept when no fault
/// is injected.
fn honest_controls() -> Vec<Case> {
    vec![
        all_report(
            "masked honest (nonce check only)",
            Base::Masked,
            &["--ncheck-only"],
            "cheat=none ncheck=masked kn=32 NONCE-ACCEPT",
        ),
        all_report(
            "dp honest (nonce check only)",
            Base::Dp,
            &["--ncheck-only"],
            "cheat=none ncheck=dp kn=32 NONCE-ACCEPT",
        ),
        // The honest masked run passes the nonce check (step 1b), the mask-link check (3b), the
        // range check (4) and the opening of B' (5), and then stops at the conversion (6) for
        // lack of GF(2^8) triples. A failure in any earlier check would end the run there, with
        // a different error, so this shortage shows that the link and range checks accepted.
        // networked_party stops at the same point with its own error (it has no GF(2^8)
        // conversion), which shows the same.
        Case {
            library_expect: Some(every_party(Fails(LIBRARY_STOPS_AT_THE_CONVERSION))),
            ..all_fail(
                "five honest (link and range checks pass)",
                Base::Masked,
                &[],
                "allocator: GF shortage in bank 0 (747 requested, 706 left)",
            )
        },
    ]
}

fn nonce_check_cases() -> Vec<Case> {
    let full = |name, cheat, line| all_report(name, Base::Full, cheat, line);
    let masked = |name, cheat, line| all_report(name, Base::Masked, cheat, line);
    let dp = |name, cheat, line| all_report(name, Base::Dp, cheat, line);
    let nq_link = "NONCE-REJECT stage=nq_link nonzero_residual_words=[4]";
    let sigma_5 = "NONCE-REJECT stage=sigma_range flagged=[(0, 5)]";
    let dlink = "NONCE-REJECT stage=dlink_link nonzero_residual_words=[4]";
    vec![
        // the measured path (nq), full shape
        full("nq n_lo", &["--cheat", "n_lo"], nq_link),
        full(
            "nq n_hi",
            &["--cheat", "n_hi"],
            "NONCE-REJECT stage=nq_range flagged=[(0, 5)]",
        ),
        full("nq n_wrap", &["--cheat", "n_wrap"], nq_link),
        full(
            "nq n_badshare",
            &["--cheat", "n_badshare"],
            "NONCE-ABORT stage=nq_resid_open reason=[InconsistentShares(1)]",
        ),
        full("nq n_cancel", &["--cheat", "n_cancel"], nq_link),
        full(
            "nq n_cancelpoly",
            &["--cheat", "n_cancelpoly"],
            "NONCE-ABORT stage=nq_resid_open reason=[InconsistentShares(4)]",
        ),
        full("nq n_maskmis", &["--cheat", "n_maskmis"], nq_link),
        full(
            "nq n_qbit2",
            &["--cheat", "n_qbit2"],
            "NONCE-REJECT stage=nq_bitness nonbit_words=[9]",
        ),
        full(
            "nq n_qbitm1",
            &["--cheat", "n_qbitm1"],
            "NONCE-REJECT stage=nq_bitness nonbit_words=[9]",
        ),
        // masked (test variant)
        masked("masked n_lo", &["--cheat", "n_lo"], sigma_5),
        masked("masked n_hi", &["--cheat", "n_hi"], sigma_5),
        masked("masked n_wrap", &["--cheat", "n_wrap"], sigma_5),
        masked(
            "masked n_badshare",
            &["--cheat", "n_badshare"],
            "NONCE-ABORT stage=beta_open reason=[InconsistentShares(1)]",
        ),
        masked(
            "masked n_cancel",
            &["--cheat", "n_cancel"],
            "NONCE-REJECT stage=sigma_range flagged=[(0, 4), (0, 5)]",
        ),
        masked(
            "masked n_cancelpoly",
            &["--cheat", "n_cancelpoly"],
            "NONCE-ABORT stage=beta_open reason=[InconsistentShares(4)]",
        ),
        masked(
            "masked n_maskmis",
            &["--cheat", "n_maskmis"],
            "NONCE-REJECT stage=nlink_link nonzero_residual_words=[4]",
        ),
        // dp (test variant)
        dp("dp n_lo", &["--cheat", "n_lo"], dlink),
        dp(
            "dp n_hi",
            &["--cheat", "n_hi"],
            "NONCE-REJECT stage=dp_range flagged=[(0, 5)]",
        ),
        dp("dp n_wrap", &["--cheat", "n_wrap"], dlink),
        dp(
            "dp n_badshare",
            &["--cheat", "n_badshare"],
            "NONCE-ABORT stage=dlink_residual_open reason=[InconsistentShares(1)]",
        ),
        dp("dp n_cancel", &["--cheat", "n_cancel"], dlink),
        dp(
            "dp n_cancelpoly",
            &["--cheat", "n_cancelpoly"],
            "NONCE-ABORT stage=dlink_residual_open reason=[InconsistentShares(4)]",
        ),
        dp("dp n_maskmis", &["--cheat", "n_maskmis"], dlink),
        // The F_q bit-decomposition switches act only on the nq check; the dp variant deals
        // other words and must ignore them. The nonce check then accepts and every party
        // refuses the run because a nonce switch was set.
        all_fail(
            "dp n_qbit2 (no effect)",
            Base::Dp,
            &["--cheat", "n_qbit2"],
            "nonce cheat n_qbit2 was accepted",
        ),
        all_fail(
            "dp n_qbitm1 (no effect)",
            Base::Dp,
            &["--cheat", "n_qbitm1"],
            "nonce cheat n_qbitm1 was accepted",
        ),
    ]
}

/// Mask link and range check, `--mask-mode five` (test variant).
fn mask_link_cases() -> Vec<Case> {
    let masked = |name, cheat, line| all_report(name, Base::Masked, cheat, line);
    let wrong_point = Succeeds(
        "LINK-ABORT stage=e_open reason=[open_bits: declared point != authenticated sender]",
    );
    let own_wrong_point =
        Succeeds("LINK-ABORT stage=e_open reason=[this party sent a wrong declared point]");
    vec![
        masked("five link", &["--cheat", "link"], "LINK-REJECT nonzero residual (lane, dealer) = [(0, 5)]"),
        masked(
            "five nonbit",
            &["--cheat", "nonbit"],
            "LINK-ABORT stage=e_open reason=[open_bits[92]: InvalidParameter(\"bopen_bit: opened boolean value is not in {0,1}",
        ),
        masked(
            "five badpoly",
            &["--cheat", "badpoly"],
            "LINK-ABORT stage=e_open reason=[open_bits[92]: InconsistentShares(1)]",
        ),
        masked(
            "five badarith",
            &["--cheat", "badarith"],
            "LINK-ABORT stage=residual_open reason=[InconsistentShares(1)]",
        ),
        masked(
            "five cancel",
            &["--cheat", "cancel"],
            "LINK-REJECT nonzero residual (lane, dealer) = [(0, 4), (0, 5)]",
        ),
        masked(
            "five cancelpoly",
            &["--cheat", "cancelpoly"],
            "LINK-ABORT stage=residual_open reason=[InconsistentShares(4)]",
        ),
        case(
            "five badpoint",
            Base::Masked,
            &["--cheat", "badpoint"],
            [wrong_point, wrong_point, wrong_point, wrong_point, own_wrong_point],
        ),
        masked("five alias", &["--cheat", "alias"], "RANGE-ABORT flagged (lane, dealer) = [(0, 5)]"),
    ]
}

/// Entry, request and Round 1 (full shape, signed seed).
fn online_cases() -> Vec<Case> {
    let round1_partial = |line| {
        [
            Succeeds(line),
            Succeeds("outcome=[ROUND2-SENT]"),
            Succeeds(line),
            Succeeds("outcome=[not-in-S]"),
            Succeeds("outcome=[not-in-S]"),
        ]
    };
    vec![
        case(
            "entry cor_nonbit",
            Base::Full,
            &["--entry-cheat", "cor_nonbit"],
            signers_report(
                "outcome=[ROUND1-REJECT decoder=NonBit { index: 0, value: 3 } challenge_computed=false z_sent=false]",
            ),
        ),
        case(
            "req msg",
            Base::Full,
            &["--req-cheat", "msg"],
            signers_report("outcome=[PREFLIGHT-REJECT reason=message] preflight_ok=false rows_sent=0"),
        ),
        case(
            "req sid",
            Base::Full,
            &["--req-cheat", "sid"],
            signers_report("outcome=[PREFLIGHT-REJECT reason=sid] preflight_ok=false rows_sent=0"),
        ),
        case(
            "req quorum",
            Base::Full,
            &["--req-cheat", "quorum"],
            signers_report("outcome=[PREFLIGHT-REJECT reason=quorum] preflight_ok=false rows_sent=0"),
        ),
        case(
            "r1 tag",
            Base::Full,
            &["--r1-cheat", "tag"],
            round1_partial(
                "outcome=[ROUND1-MISSING-REVEAL missing=[2] rejected=[(2, BadMu)] challenge_computed=false z_sent=false]",
            ),
        ),
        case(
            "r1 leaf",
            Base::Full,
            &["--r1-cheat", "leaf"],
            round1_partial("outcome=[ROUND1-LEAF-ABORT sender=2 reason=LeafMismatch(2)"),
        ),
    ]
}

/// Allocator of the generated banks (full shape).
fn allocator_cases() -> Vec<Case> {
    let full_fail = |name, cheat, line| all_fail(name, Base::Full, cheat, line);
    vec![
        // `short` truncates the GF(2^8) triple bank, which is empty in the measured
        // configuration (alloc=[... b0:gf=0/0 ...]): the switch is inert there and the run signs.
        // The shortage refusal itself is covered by the built-in control `shortage=true`.
        case("alloc short (inert, see NEGATIVE_TESTS.md)", Base::Full, &["--alloc-cheat", "short"], SIGNS),
        full_fail(
            "alloc replay",
            &["--alloc-cheat", "replay"],
            "allocator: phase 2|0|b0|nq_bitness already allocated (replay refused)",
        ),
        full_fail(
            "alloc qshort",
            &["--alloc-cheat", "qshort"],
            "allocator: F_q triple shortage in bank 0 (6144 requested, 6143 left)",
        ),
        case(
            "alloc point",
            Base::Full,
            &["--alloc-cheat", "point"],
            [
                Fails("allocator: point 1 != own point 2"),
                Fails("allocator: point 2 != own point 3"),
                Fails("allocator: point 3 != own point 4"),
                Fails("allocator: point 4 != own point 5"),
                Fails("allocator: point 5 != own point 1"),
            ],
        ),
        full_fail(
            "alloc stale",
            &["--alloc-cheat", "stale"],
            "allocator: context (entry 2, attempt 0) != current (2, 1): stale attempt or context mismatch refused",
        ),
    ]
}

/// Chunked flights, aggregate bit check, F_q random bits and the GF(2^8) bridge (full shape).
fn generator_cases() -> Vec<Case> {
    let full_fail = |name, cheat, line| all_fail(name, Base::Full, cheat, line);
    vec![
        // Party 1 corrupts its chunks; the receivers abort and party 1 then fails on a closed
        // link. Which party reports the detection first is timing-dependent, so the detection
        // line is required from at least one party and every party must exit with an error.
        Case {
            any: Some("chunk 1 from 1: offset 0 != expected 65536 (duplicate or gap)"),
            ..all_fail("chunk dup", Base::Full, &["--chunk-cheat", "dup", "--chunk-bytes", "65536"], "Error")
        },
        // Party 1 truncates its last chunk; parties 2-5 detect it and exit. Party 1 then waits
        // for their next message, which never comes: the mesh does not report a closed link to
        // a waiting receiver, so it would only give up at the harness's fixed 300 s round
        // timeout. The run is stopped after the settle period instead.
        Case {
            name: "chunk trunc",
            base: Base::Full,
            args: &["--chunk-cheat", "trunc"],
            expect: [
                FailsOrStalls("Error"),
                Fails("logical message from 1: assembled 155184 B != declared 155185 B (truncated)"),
                Fails("logical message from 1: assembled 155184 B != declared 155185 B (truncated)"),
                Fails("logical message from 1: assembled 155184 B != declared 155185 B (truncated)"),
                Fails("logical message from 1: assembled 155184 B != declared 155185 B (truncated)"),
            ],
            library_expect: None,
            any: None,
            settle: true,
        },
        // aggregate bit-bank check
        full_fail(
            "agg badd",
            &["--agg-fault", "badd"],
            "bit bank not usable: Some(\"aggregate residual check failed (q false, gf false)\")",
        ),
        case(
            "agg zsplit",
            Base::Full,
            &["--agg-fault", "zsplit"],
            [
                Fails("bit bank not usable: Some(\"aggregate residual check failed (q false, gf true)\")"),
                Fails("bit bank not usable"),
                Fails("bit bank not usable"),
                Fails("bit bank not usable"),
                Fails("bit bank not usable"),
            ],
        ),
        // F_q random bits and the GF(2^8) bridge
        full_fail("q q_sqbad", &["--qcheat", "q_sqbad"], "stage=qbit_square_open reason=[InconsistentShares(5)]"),
        full_fail("q q_dbad", &["--qcheat", "q_dbad"], "stage=qbridge_delta_open reason=[InconsistentShares(5)]"),
        full_fail(
            "q q_nonsq",
            &["--qcheat", "q_nonsq"],
            "stage=qbit_nonsquare: opened square is not a square mod q (abort)",
        ),
        // Branch fixtures, not faults: they force a retry path and the run must still sign.
        Case {
            any: Some("qbits_r0[n=70656,zero_retries=1,retry_passes=1]"),
            ..case("q q_s0 (branch)", Base::Full, &["--qcheat", "q_s0"], SIGNS)
        },
        Case { any: Some("qmask_rounds=2"), ..case("q q_mref (branch)", Base::Full, &["--qcheat", "q_mref"], SIGNS) },
    ]
}

fn check_party(expect: Expect, run: &PartyRun) -> Result<(), String> {
    let (want_ok, stall_allowed, line) = match expect {
        Succeeds(line) => (true, false, line),
        Fails(line) => (false, false, line),
        FailsOrStalls(line) => (false, true, line),
    };
    if run.stalled {
        return if stall_allowed {
            Ok(())
        } else {
            Err("stalled and was killed".into())
        };
    }
    if run.ok != want_ok {
        let got = if run.ok { "0" } else { "non-zero" };
        let want = if want_ok { "0" } else { "non-zero" };
        return Err(format!("exit status {got} (expected {want})"));
    }
    if !run.log.contains(line) {
        return Err(format!("log lacks {line:?}"));
    }
    Ok(())
}

fn summary_lines(log: &str) -> Vec<String> {
    log.lines()
        .filter(|l| {
            l.starts_with(CHECK_LINE_PREFIX)
                || l.starts_with(RESULT_LINE_PREFIX)
                || l.starts_with("Error")
                || l.contains("panicked")
        })
        .map(|l| l.chars().take(REPORT_LINE_CHARS).collect())
        .collect()
}

/// A file-name-safe form of a case name.
fn slug(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// Run one case with `binary`, retrying on a mesh bring-up failure. `Err` on a timeout.
fn run_case(
    binary: PartyBinary,
    case: &Case,
    work: &std::path::Path,
    slot: &mut u16,
    limits: RunLimits,
) -> Result<Vec<PartyRun>, String> {
    let mut args = case.base.args(binary);
    args.extend(case.args.iter().map(|s| s.to_string()));
    let mut attempt = 0;
    loop {
        let dir = work.join(format!("{}_{attempt}", slug(case.name)));
        *slot += 1;
        let runs = run_parties_of(
            binary,
            &dir,
            port_base("TALUS_NEG_PORT_BASE", *slot),
            &args,
            &[],
            limits,
        )?;
        let mesh_failed = runs
            .iter()
            .any(|p| !p.ok && looks_like_mesh_failure(&p.log));
        if attempt < MESH_RETRIES && mesh_failed {
            eprintln!("[{}] mesh failure, retrying on new ports", case.name);
            attempt += 1;
            continue;
        }
        return Ok(runs);
    }
}

fn print_discovery(case: &Case, binary: PartyBinary, runs: &[PartyRun]) {
    let mut args = case.base.args(binary);
    args.extend(case.args.iter().map(|s| s.to_string()));
    println!("=== {} ({})", case.name, args.join(" "));
    for (k, run) in runs.iter().enumerate() {
        println!(
            "  party {} exit_ok={} stalled={}",
            k + 1,
            run.ok,
            run.stalled
        );
        for line in summary_lines(&run.log) {
            println!("    {line}");
        }
    }
}

/// The failures of one case run with `binary`, one string per problem.
fn case_failures(case: &Case, binary: PartyBinary, runs: &[PartyRun]) -> Vec<String> {
    let mut failures = Vec::new();
    let expect = case.expect_for(binary);
    for (k, run) in runs.iter().enumerate() {
        if let Err(why) = check_party(expect[k], run) {
            let lines = summary_lines(&run.log);
            failures.push(format!(
                "[{}] party {}: {why}; result lines: {lines:?}",
                case.name,
                k + 1
            ));
        }
    }
    if let Some(line) = case.any {
        if !runs.iter().any(|r| r.log.contains(line)) {
            failures.push(format!("[{}] no party log contains {line:?}", case.name));
        }
    }
    failures
}

#[test]
#[ignore = "slow: 56 five-party harness runs; see docs/NEGATIVE_TESTS.md"]
fn harness_fault_switches_are_detected() {
    assert_eq!(
        N_PARTIES as usize, 5,
        "the expectations are written for five parties"
    );
    let discover = std::env::var("TALUS_NEG_DISCOVER").is_ok_and(|v| v == "1");
    let filter = std::env::var("TALUS_NEG_FILTER").unwrap_or_default();
    let timeout = Duration::from_secs(env_or("TALUS_NEG_TIMEOUT_SECS", DEFAULT_TIMEOUT_SECS));
    let settle = Duration::from_secs(env_or("TALUS_NEG_SETTLE_SECS", DEFAULT_SETTLE_SECS));
    let work = fresh_work_dir("TALUS_NEG_WORK", "talus-negative");
    let mut failures = Vec::new();
    let mut ran = 0usize;
    let mut slot: u16 = 0;
    let binary = PartyBinary::from_env();
    // the log records which binary ran the matrix, and why
    eprintln!(
        "party binary: {} ({}); {}={:?}",
        binary.name(),
        binary.path(),
        PARTY_BINARY_ENV,
        std::env::var(PARTY_BINARY_ENV).ok()
    );
    for case in cases()
        .into_iter()
        .filter(|c| c.name.contains(filter.as_str()))
    {
        ran += 1;
        let limits = RunLimits {
            timeout,
            settle: case.settle.then_some(settle),
        };
        let runs = match run_case(binary, &case, &work, &mut slot, limits) {
            Ok(runs) => runs,
            Err(why) => {
                failures.push(format!("[{}] {why}", case.name));
                continue;
            }
        };
        if discover {
            print_discovery(&case, binary, &runs);
            continue;
        }
        failures.extend(case_failures(&case, binary, &runs));
        eprintln!("[{}] done", case.name);
    }
    assert!(ran > 0, "no case matched TALUS_NEG_FILTER={filter:?}");
    assert!(
        failures.is_empty(),
        "{} failure(s) (logs in {}):\n{}",
        failures.len(),
        work.display(),
        failures.join("\n")
    );
}

/// Cases for fault points that only `networked_party` offers (through the library's
/// `FaultInjector`; the binary must be built with the `fault-injection` feature).
#[cfg(feature = "fault-injection")]
fn library_cases() -> Vec<Case> {
    vec![
        // Party 5 skews the first share it sends in each checked opening of the step-6
        // decomposition and clearance circuit; every party detects it at the first opening.
        all_fail(
            "conversion skew",
            Base::Full,
            &["--conversion-fault", "skew"],
            "checked opening failed at round 1400000000",
        ),
    ]
}

/// The library-only cases against `networked_party`. Run with
/// `cargo test --release -p talus-bench --features fault-injection --test harness_negative -- --ignored`.
#[cfg(feature = "fault-injection")]
#[test]
#[ignore = "slow: five-party runs of networked_party"]
fn library_fault_points_are_detected() {
    let timeout = Duration::from_secs(env_or("TALUS_NEG_TIMEOUT_SECS", DEFAULT_TIMEOUT_SECS));
    let work = fresh_work_dir("TALUS_NEG_WORK", "talus-negative-library");
    let filter = std::env::var("TALUS_NEG_FILTER").unwrap_or_default();
    let mut failures = Vec::new();
    let mut slot: u16 = 0;
    for case in library_cases()
        .into_iter()
        .filter(|c| c.name.contains(filter.as_str()))
    {
        let limits = RunLimits {
            timeout,
            settle: None,
        };
        match run_case(
            PartyBinary::LibraryWithFaults,
            &case,
            &work,
            &mut slot,
            limits,
        ) {
            Ok(runs) => {
                failures.extend(case_failures(&case, PartyBinary::LibraryWithFaults, &runs))
            }
            Err(why) => failures.push(format!("[{}] {why}", case.name)),
        }
        eprintln!("[{}] done", case.name);
    }
    assert!(
        failures.is_empty(),
        "{} failure(s) (logs in {}):
{}",
        failures.len(),
        work.display(),
        failures.join(
            "
"
        )
    );
}

#[test]
fn every_case_has_a_unique_name() {
    let names: Vec<&str> = cases().iter().map(|c| c.name).collect();
    let mut sorted = names.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(
        sorted.len(),
        names.len(),
        "duplicate case names make the work directories collide"
    );
    assert_eq!(
        names.len(),
        CASE_COUNT,
        "update CASE_COUNT and the docs when cases are added or removed"
    );
}

#[test]
fn only_five_honest_expects_another_outcome_on_the_library_binary() {
    let differing: Vec<&str> = cases()
        .iter()
        .filter(|c| c.library_expect.is_some())
        .map(|c| c.name)
        .collect();
    assert_eq!(differing, ["five honest (link and range checks pass)"]);
    let five = cases()
        .into_iter()
        .find(|c| c.name.starts_with("five honest"))
        .expect("case");
    let frozen = five.expect_for(PartyBinary::Frozen);
    let library = five.expect_for(PartyBinary::library_for_faults());
    assert!(matches!(frozen[0], Fails(line) if line.contains("GF shortage")));
    assert!(matches!(library[0], Fails(line) if line == LIBRARY_STOPS_AT_THE_CONVERSION));
}

/// Environment variable that turns this test binary into a helper process for the settle
/// test below: `stall` sleeps, `fail` exits with status 1.
const HELPER_ENV: &str = "TALUS_NEG_HELPER";
const HELPER_STALL: Duration = Duration::from_secs(120);

#[test]
fn helper_process() {
    match std::env::var(HELPER_ENV).as_deref() {
        Ok("stall") => std::thread::sleep(HELPER_STALL),
        Ok("fail") => std::process::exit(1),
        _ => {}
    }
}

fn spawn_helper(mode: &str) -> std::process::Child {
    std::process::Command::new(std::env::current_exe().expect("test binary path"))
        .args(["--exact", "helper_process", "--nocapture"])
        .env(HELPER_ENV, mode)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("spawn helper")
}

#[test]
fn settle_period_stops_a_party_that_outlives_a_failure() {
    let mut children = vec![spawn_helper("fail"), spawn_helper("stall")];
    let limits = RunLimits {
        timeout: Duration::from_secs(60),
        settle: Some(Duration::from_secs(1)),
    };
    let started = std::time::Instant::now();
    let stalled = wait_for_parties(&mut children, limits).expect("no timeout");
    assert_eq!(stalled, vec![false, true]);
    assert!(
        started.elapsed() < HELPER_STALL / 2,
        "the stalled helper was not stopped early"
    );
}

#[test]
fn without_settle_a_stall_runs_into_the_timeout() {
    let mut children = vec![spawn_helper("fail"), spawn_helper("stall")];
    let limits = RunLimits::timeout(Duration::from_secs(2));
    assert!(wait_for_parties(&mut children, limits).is_err());
}

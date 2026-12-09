//! Shared launcher for the opt-in tests that run the networked party binaries
//! (`harness_golden.rs`, `harness_negative.rs`): fixture generation, five party processes on
//! localhost, time limits, and the per-party logs. The binary is the frozen harness
//! `e2e_v651_tags` or `networked_party`, which runs the steps already moved into the library
//! ([`PartyBinary`]).

#![allow(dead_code)]

#[path = "../common/mod.rs"]
mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Committee size of the frozen harness (it refuses any other `n`).
pub const N_PARTIES: u32 = 5;
/// The message every harness run signs.
pub const MSG: &str = "hello TALUS";

/// Prefix of the frozen harness's final result line, one per party and run.
pub const RESULT_LINE_PREFIX: &str = "V535 PARTY";
/// Prefix of the frozen harness's line for runs that end at a nonce, mask-link or range check.
pub const CHECK_LINE_PREFIX: &str = "V505 PARTY";

/// The measured configuration of `scripts/e2e_localhost.sh`, under the test profile.
pub const FULL_ARGS: &[&str] = &[
    "--profile",
    "test-deterministic",
    "--k",
    "1536",
    "--kn",
    "1280",
    "--ncheck",
    "nq",
    "--qmask",
    "--gate",
    "field",
    "--mask-mode",
    "dabit2",
    "--bit-check",
    "agg",
];

/// Localhost port window for harness runs. It lies below the dynamic port range
/// (49152-65535), where Windows places most of its excluded port ranges;
/// `common::free_port_base` skips any busy or excluded port that remains.
const PORT_WINDOW_START: u16 = 47_000;
const PORT_WINDOW_END: u16 = 48_900;
/// Distance between the port bases of consecutive runs when the base is set explicitly.
const PORT_STRIDE: u16 = 10;
/// How often the launcher polls the party processes for exit.
const POLL_INTERVAL: Duration = Duration::from_millis(200);

/// Which party binary a run starts. Both take the same arguments and print the same lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartyBinary {
    /// The frozen paper harness `e2e_v651_tags`.
    Frozen,
    /// `networked_party`: the same pipeline, with the steps moved so far run by `talus-mpc`.
    Library,
    /// `networked_party_faults`: `networked_party` with the fault switches that act through
    /// the library's `FaultInjector` (built only with the `fault-injection` feature).
    #[cfg(feature = "fault-injection")]
    LibraryWithFaults,
}

/// Environment variable that selects the binary of the negative matrix: `networked_party`
/// for [`PartyBinary::Library`] (with the `fault-injection` feature, its fault-switch build
/// `networked_party_faults`); unset, empty or `e2e_v651_tags` for the frozen harness. Any other
/// value is refused, so a misspelt name (for example `networked_party_faults`) cannot run the
/// frozen harness in its place.
pub const PARTY_BINARY_ENV: &str = "TALUS_PARTY_BINARY";

impl PartyBinary {
    /// The binary named by [`PARTY_BINARY_ENV`]. Panics on a value it does not know.
    pub fn from_env() -> Self {
        match std::env::var(PARTY_BINARY_ENV) {
            Ok(name) if name == "networked_party" => PartyBinary::library_for_faults(),
            Ok(name) if name.is_empty() || name == "e2e_v651_tags" => PartyBinary::Frozen,
            Err(std::env::VarError::NotPresent) => PartyBinary::Frozen,
            other => panic!(
                "{PARTY_BINARY_ENV}={other:?}: expected networked_party, or e2e_v651_tags or \
                 unset for the frozen harness"
            ),
        }
    }

    /// The library-path binary that runs fault cases: `networked_party_faults` when this test
    /// is built with the `fault-injection` feature, `networked_party` otherwise (which refuses
    /// the switches that act through the library).
    pub fn library_for_faults() -> Self {
        #[cfg(feature = "fault-injection")]
        return PartyBinary::LibraryWithFaults;
        #[cfg(not(feature = "fault-injection"))]
        return PartyBinary::Library;
    }

    /// The path of the built binary.
    pub fn path(self) -> &'static str {
        match self {
            PartyBinary::Frozen => env!("CARGO_BIN_EXE_e2e_v651_tags"),
            PartyBinary::Library => env!("CARGO_BIN_EXE_networked_party"),
            #[cfg(feature = "fault-injection")]
            PartyBinary::LibraryWithFaults => env!("CARGO_BIN_EXE_networked_party_faults"),
        }
    }

    /// The binary's name, for messages.
    pub fn name(self) -> &'static str {
        match self {
            PartyBinary::Frozen => "e2e_v651_tags",
            PartyBinary::Library => "networked_party",
            #[cfg(feature = "fault-injection")]
            PartyBinary::LibraryWithFaults => "networked_party_faults",
        }
    }
}

/// One party's result.
pub struct PartyRun {
    /// The process exited by itself with status 0.
    pub ok: bool,
    /// The launcher killed the process because it was still running after the settle period
    /// (see [`RunLimits::settle`]). `ok` is then `false`.
    pub stalled: bool,
    /// Combined stdout and stderr.
    pub log: String,
}

/// Time limits for one five-party run.
#[derive(Clone, Copy)]
pub struct RunLimits {
    /// Hard limit for the whole run. Exceeding it is an error (`run_parties` returns `Err`).
    pub timeout: Duration,
    /// If set: once some party has exited with an error, parties still running after this
    /// grace period are killed and reported as `stalled`. Used for faults after which the
    /// injecting party waits for messages that its aborted peers will never send.
    pub settle: Option<Duration>,
}

impl RunLimits {
    /// Only the hard timeout, no early stop.
    pub fn timeout(timeout: Duration) -> Self {
        Self {
            timeout,
            settle: None,
        }
    }
}

/// The workspace root (two levels above this crate's manifest).
pub fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

/// The value of environment variable `key` parsed as `T`, or `default` if it is unset or does
/// not parse.
pub fn env_or<T: std::str::FromStr>(key: &str, default: T) -> T {
    std::env::var(key)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

/// A port base for one five-party run. With `var` set (for example `TALUS_GOLDEN_PORT_BASE`)
/// the base is `var + PORT_STRIDE * slot`; otherwise the first range of five bindable ports
/// in the port window.
pub fn port_base(var: &str, slot: u16) -> u16 {
    match std::env::var(var).ok().and_then(|v| v.parse::<u16>().ok()) {
        Some(base) => base + PORT_STRIDE * slot,
        None => common::free_port_base(PORT_WINDOW_START, PORT_WINDOW_END, N_PARTIES as u16),
    }
}

/// Read a text file with CRLF normalised to LF.
pub fn read_text(p: &Path) -> String {
    fs::read_to_string(p)
        .unwrap_or_else(|e| panic!("read {}: {e}", p.display()))
        .replace("\r\n", "\n")
}

/// The work directory named by environment variable `var`, or a new, unique path
/// `<prefix>-<pid>-<nanos>` under the system temp dir. The directory is not created here.
pub fn fresh_work_dir(var: &str, prefix: &str) -> PathBuf {
    std::env::var_os(var).map(PathBuf::from).unwrap_or_else(|| {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        std::env::temp_dir().join(format!("{prefix}-{}-{nanos}", std::process::id()))
    })
}

fn kill_and_reap(child: &mut Child) {
    let _ = child.kill();
    let _ = child.wait();
}

/// Generate the fixture (configuration, PKI, pin) for `N_PARTIES` parties on `port_base` in
/// `dir`, which must not exist yet, and write the message file.
fn prepare_run_dir(dir: &Path, port_base: u16) {
    let fixture_bin = env!("CARGO_BIN_EXE_gen_bound_fixture_v441");
    assert!(
        !dir.exists(),
        "run directory {} already exists",
        dir.display()
    );
    fs::create_dir_all(dir.join("logs")).expect("create run dir");
    let status = Command::new(fixture_bin)
        .current_dir(dir)
        .args(["fixture", &port_base.to_string(), &N_PARTIES.to_string()])
        .stdout(Stdio::null())
        .status()
        .expect("run gen_bound_fixture_v441");
    assert!(status.success(), "fixture generation failed");
    fs::write(dir.join("msg.txt"), MSG).expect("write msg.txt");
}

/// Start party `id` of `binary` in `dir` with `args` plus its fixture, message and ledger
/// arguments; stdout and stderr go to `logs/party<id>.log`.
fn spawn_party(
    binary: PartyBinary,
    dir: &Path,
    id: u32,
    pin: &str,
    args: &[String],
    env: &[(&str, &str)],
) -> std::io::Result<Child> {
    let bin = binary.path();
    let log = fs::File::create(dir.join("logs").join(format!("party{id}.log")))?;
    let log_err = log.try_clone()?;
    let mut cmd = Command::new(bin);
    cmd.current_dir(dir)
        .args(args)
        .args(["--config", "fixture/talus65.toml", "--config-sha3", pin])
        .args([
            "--id",
            &id.to_string(),
            "--certs-dir",
            &format!("fixture/p{id}"),
        ])
        .args([
            "--msg-file",
            "msg.txt",
            "--ledger-dir",
            &format!("ledger/p{id}"),
        ])
        .stdout(Stdio::from(log))
        .stderr(Stdio::from(log_err));
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.spawn()
}

/// Run the five parties of the frozen harness; see [`run_parties_of`].
pub fn run_parties(
    dir: &Path,
    port_base: u16,
    args: &[String],
    env: &[(&str, &str)],
    limits: RunLimits,
) -> Result<Vec<PartyRun>, String> {
    run_parties_of(PartyBinary::Frozen, dir, port_base, args, env, limits)
}

/// Run the five parties of `binary` in `dir` (which must not exist yet) with `args` plus the
/// per-party fixture, message and ledger arguments. `env` is set on every party.
///
/// Returns `Err` only when the run exceeds `limits.timeout`; party failures and stalled
/// parties (see [`RunLimits::settle`]) are reported in the results, in party order.
pub fn run_parties_of(
    binary: PartyBinary,
    dir: &Path,
    port_base: u16,
    args: &[String],
    env: &[(&str, &str)],
    limits: RunLimits,
) -> Result<Vec<PartyRun>, String> {
    prepare_run_dir(dir, port_base);
    let pin = read_text(&dir.join("fixture").join("pin65.txt"))
        .trim()
        .to_string();

    let mut children = Vec::new();
    for id in 1..=N_PARTIES {
        match spawn_party(binary, dir, id, &pin, args, env) {
            Ok(child) => children.push(child),
            Err(e) => {
                children.iter_mut().for_each(kill_and_reap);
                panic!("spawn party {id}: {e}");
            }
        }
    }
    let stalled = wait_for_parties(&mut children, limits)?;

    let runs = (0..children.len())
        .map(|k| {
            let log_path = dir.join("logs").join(format!("party{}.log", k + 1));
            let exited_ok = !stalled[k]
                && children[k]
                    .try_wait()
                    .ok()
                    .flatten()
                    .is_some_and(|s| s.success());
            PartyRun {
                ok: exited_ok,
                stalled: stalled[k],
                log: read_text(&log_path),
            }
        })
        .collect();
    Ok(runs)
}

/// Wait until every child has exited, enforcing `limits`. Returns, per child, whether it was
/// killed as stalled. On a timeout every child is killed and an error is returned.
pub fn wait_for_parties(children: &mut [Child], limits: RunLimits) -> Result<Vec<bool>, String> {
    let start = Instant::now();
    let mut first_failure: Option<Instant> = None;
    let mut exited = vec![false; children.len()];
    let mut stalled = vec![false; children.len()];
    while exited.iter().any(|&e| !e) {
        for (k, child) in children.iter_mut().enumerate() {
            if exited[k] {
                continue;
            }
            if let Some(status) = child.try_wait().expect("try_wait") {
                exited[k] = true;
                if !status.success() {
                    first_failure.get_or_insert_with(Instant::now);
                }
            }
        }
        if start.elapsed() > limits.timeout {
            children.iter_mut().for_each(kill_and_reap);
            return Err(format!("timeout after {:?}", limits.timeout));
        }
        let settle_over = match (limits.settle, first_failure) {
            (Some(grace), Some(failed_at)) => failed_at.elapsed() > grace,
            _ => false,
        };
        if settle_over {
            for (k, child) in children.iter_mut().enumerate() {
                if !exited[k] {
                    kill_and_reap(child);
                    exited[k] = true;
                    stalled[k] = true;
                }
            }
            break;
        }
        std::thread::sleep(POLL_INTERVAL);
    }
    Ok(stalled)
}

/// Heuristic for a transient failure of the mesh bring-up (busy or reserved port, refused
/// connection), as opposed to a protocol outcome: the log names a bind or connect failure and
/// the party never printed a check or result line.
pub fn looks_like_mesh_failure(log: &str) -> bool {
    const MESH_ERRORS: &[&str] = &[
        "address already in use",
        "os error 10048", // WSAEADDRINUSE
        "os error 10013", // WSAEACCES, e.g. a port in an excluded range
        "connection refused",
        "os error 10061", // WSAECONNREFUSED
        "establish",
        "bind",
    ];
    let lower = log.to_ascii_lowercase();
    MESH_ERRORS.iter().any(|s| lower.contains(s))
        && !log.contains(CHECK_LINE_PREFIX)
        && !log.contains(RESULT_LINE_PREFIX)
}

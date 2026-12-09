//! One-command quick start: threshold-sign a message with TALUS in a single process.
//!
//!     cargo quickstart
//!     cargo quickstart --t 5 --seed 1
//!     cargo run --release -p talus-mpc --example quickstart -- --t 5 --seed 1
//!
//! (The alias `cargo quickstart` already ends in `--`: options follow it directly.) Every member
//! of the committee runs on its own thread of this one process, connected by an in-process
//! network, and runs the protocol steps of a networked member (`talus_mpc::local`), with the
//! preprocessing module the networked binary `networked_party` also runs
//! (`talus_mpc::preprocessing`):
//!
//! 1. `dealer_free_keygen` for a T-of-n committee, `n = 2T - 1` (in this one process: a test
//!    fixture that holds every share, unlike a deployment);
//! 2. per attempt, the preprocessing of `talus_mpc::preprocessing`: the verified bank of Beaver
//!    triples and daBits, each member's nonce contribution with its range check, `[W] = A [Y]`,
//!    the full-field masks, the masked opening of `B'`, the exact FIPS 204 decomposition on
//!    shares and the clearance bit (most attempts fail it and are discarded before anything is
//!    committed), and the GF(2^8) bridge of `w1`;
//! 3. the entry and the two online rounds of `talus_mpc::attempt`: round 1 consumes the entry in
//!    each member's one-use ledger before it reveals `w1`; round 2 sends the partial responses,
//!    which the coordinator combines and verifies;
//! 4. verification with the FIPS 204 verifier of `talus-core`, plus a tampered message.
//!
//! Options (all optional): `--t T` (default 3), `--n N` (default and only value `2T - 1`),
//! `--level 44 | 65 | 87` (the parameter set, default 65, the only one whose committee parameters
//! are derived), `--seed U64` (a reproducible TEST run: every share follows from the seed; the
//! default draws OS entropy), `--iter K` (sign K times under one key; default 1). The library
//! refuses committees other than ML-DSA-65 with `T` in 2, 3, 5, 10 before any work, so ML-DSA-44
//! and ML-DSA-87 are refused today; the quick start then exits with status 2.
//!
//! The wall times are those of one process running every member on this machine's cores: they
//! are not the latency of a networked deployment. Each attempt costs the full preprocessing,
//! whether it signs or not.

use std::process::ExitCode;
use std::time::{Duration, Instant};

use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
use talus_mpc::local::{self, AttemptOutcome, Committee, Key, Request};
use talus_mpc::preprocessing::Randomness;
use talus_mpc::protocol::online::AggregateOutcome;

/// Upper bound on attempts per signature. The clearance bit passes about one attempt in three
/// (`scripts/bcc_rate.py`: 0.317 at ML-DSA-65), so 64 attempts all fail with probability below
/// `0.69^64`, about `2^-34`.
const MAX_ATTEMPTS: u64 = 64;
/// Exit status of a committee the library refuses (bad arguments and failures exit with 1).
const REFUSED: u8 = 2;
/// The parameter sets `--level` accepts (FIPS 204: ML-DSA-44, ML-DSA-65, ML-DSA-87).
const LEVELS: [u32; 3] = [44, 65, 87];
/// The message the quick start signs.
const MESSAGE: &[u8] = b"hello TALUS";
/// A different message the signature must not verify for.
const TAMPERED: &[u8] = b"hello TALUs";

struct Args {
    t: usize,
    n: Option<usize>,
    level: u32,
    seed: Option<u64>,
    iter: u64,
}

fn usage() -> &'static str {
    "usage: quickstart [--t T] [--n N] [--level 44|65|87] [--seed U64] [--iter K]\n\
     defaults: --t 3 --n 2T-1 --level 65 --iter 1; the library admits ML-DSA-65 with\n\
     n = 2T - 1 for T = 2, 3, 5, 10"
}

fn parse_args() -> Result<Args, String> {
    let mut args = Args {
        t: 3,
        n: None,
        level: 65,
        seed: None,
        iter: 1,
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        if flag == "-h" || flag == "--help" {
            return Err(String::new());
        }
        let value = it
            .next()
            .ok_or_else(|| format!("missing value for {flag}"))?;
        let bad = |_| format!("bad value for {flag}: {value}");
        match flag.as_str() {
            "--t" => args.t = value.parse().map_err(bad)?,
            "--n" => args.n = Some(value.parse().map_err(bad)?),
            "--level" => args.level = value.parse().map_err(bad)?,
            "--seed" => args.seed = Some(value.parse().map_err(bad)?),
            "--iter" => args.iter = value.parse().map_err(bad)?,
            _ => return Err(format!("unknown option {flag}")),
        }
    }
    if args.iter < 1 {
        return Err("--iter must be at least 1".into());
    }
    if !LEVELS.contains(&args.level) {
        return Err(format!("--level {}: 44, 65 or 87", args.level));
    }
    Ok(args)
}

fn secs(d: Duration) -> String {
    format!("{:.2} s", d.as_secs_f64())
}

/// The committee of `args`: `n` defaults to `2T - 1`.
fn committee(args: &Args) -> Committee {
    let parties = args.n.unwrap_or((2 * args.t).saturating_sub(1));
    Committee {
        parties,
        threshold: args.t,
    }
}

fn run<L>(args: &Args) -> Result<(), String>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    let committee = committee(args);
    let randomness = match args.seed {
        Some(seed) => Randomness::Seeded(seed),
        None => Randomness::Os,
    };
    println!("TALUS quick start (one process, one thread per member, in-process network)");
    println!(
        "  committee  : {}-of-{}, ML-DSA-{}",
        committee.threshold, committee.parties, args.level
    );
    match args.seed {
        Some(seed) => {
            println!("  randomness : TEST seed {seed} (reproducible; every share follows from it)")
        }
        None => println!("  randomness : OS entropy"),
    }
    let total = Instant::now();
    let started = Instant::now();
    let key = local::keygen::<L>(committee, randomness).map_err(|e| e.to_string())?;
    println!(
        "[keygen]     {} (public key {} bytes)",
        secs(started.elapsed()),
        key.public_key.to_bytes().len()
    );
    for entry in 0..args.iter {
        sign_one(&key, randomness, entry, args.iter)?;
    }
    println!("             total wall time: {}", secs(total.elapsed()));
    Ok(())
}

/// Signs [`MESSAGE`] once as entry `entry`, prints every attempt and checks the signature.
fn sign_one<L>(
    key: &Key<L>,
    randomness: Randomness,
    entry: u64,
    iterations: u64,
) -> Result<(), String>
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    if iterations > 1 {
        println!("== signature {} of {iterations}", entry + 1);
    }
    let request = Request {
        message: MESSAGE,
        randomness,
        entry,
        signing_set: None,
        max_attempts: MAX_ATTEMPTS,
    };
    let signed = local::sign(key, &request).map_err(|e| e.to_string())?;
    for report in &signed.attempts {
        let outcome = match &report.outcome {
            AttemptOutcome::ClearanceRejected => "clearance bit 0, discarded".to_string(),
            AttemptOutcome::ResponseRejected(why) => {
                format!("response rejected ({why}), discarded")
            }
            AttemptOutcome::Signed => "signed".to_string(),
        };
        let most = report.bytes_sent.iter().max().copied().unwrap_or(0);
        println!(
            "[attempt {}]  {} : {outcome}; at most {most} B sent by one member",
            report.attempt,
            secs(report.wall)
        );
    }
    let signature = &signed.signature;
    println!(
        "[signature]  {} bytes, FIPS 204 verify: {}",
        signature.to_bytes().len(),
        signature.verify(&key.public_key, MESSAGE)
    );
    if signature.verify(&key.public_key, TAMPERED) {
        return Err("the signature verifies for a different message".into());
    }
    println!("             a tampered message is rejected");
    Ok(())
}

fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(args) => args,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("error: {e}");
            }
            eprintln!("{}", usage());
            return ExitCode::FAILURE;
        }
    };
    match args.level {
        44 => main_at::<MlDsa44>(&args),
        87 => main_at::<MlDsa87>(&args),
        _ => main_at::<MlDsa65>(&args),
    }
}

/// The quick start at the parameter set `L`. A committee the library does not admit is refused
/// before any work, with exit status 2.
fn main_at<L>(args: &Args) -> ExitCode
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    if let Err(e) = local::check::<L>(committee(args)) {
        eprintln!("error: refused: {e}");
        return ExitCode::from(REFUSED);
    }
    match run::<L>(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

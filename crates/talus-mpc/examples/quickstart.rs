//! One-command quick start: threshold-sign a message with TALUS in a single process.
//!
//!     cargo run --release --example quickstart
//!     cargo run --release --example quickstart -- --t 3 --n 5 --level 65
//!
//! All parties are simulated in this one process: there is no network, no PKI
//! fixture and no second process. The steps are the library's own:
//!
//! 1. `dealer_free_keygen` for a T-of-n committee (no trusted dealer);
//! 2. `preprocess_one`, repeated until a raw attempt passes the offline checks
//!    (most attempts fail the boundary-clearance test and are discarded);
//! 3. the two online rounds: Round 1 opens the committed `w1` and the quorum
//!    checks it agrees on one view (echo digest); Round 2 releases the partial
//!    responses `z_i`, which `mpc_online_sign` aggregates into the signature;
//! 4. verification with the crate's FIPS 204 verifier, plus a tampered message.
//!
//! The nonce ledger guard from `TalusSession::sign` is applied before any `z_i`
//! is released. Wall times are printed as measured on this machine; this process
//! simulates every party's work serially per gate, so they are not a latency
//! measurement of a networked deployment. Failed attempts show as near-instant
//! because the single-process reference decides them with a plaintext shortcut
//! before the on-shares MPC (see `preprocess_one_with_nonce`); in a deployment a
//! failed attempt costs as much as a passing one.
//!
//! Options (all optional): `--t T` (default 3), `--n N` (default 5, needs
//! N >= 2T-1), `--level 44|65|87` (default 65), `--seed U64` (reproducible run;
//! the default draws OS entropy), `--iter K` (sign K times under one key, then print
//! mean wall times; default 1). The preprocessing uses rayon; set
//! `RAYON_NUM_THREADS` to limit the cores it uses.

use std::collections::HashMap;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_core::{
    level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel},
    mldsa::sample_challenge_poly,
    sharing::PartyId,
    types::compute_challenge_hash,
};
use talus_mpc::{
    dealer_free_keygen,
    nonce_ledger::{q_s_cap, sid_from_commitment, ConsumedLedger},
    preprocess::preprocess_one,
    sign::{
        compute_partial_response_mpc, echo_admits, echo_digest, mpc_online_sign, MpcSignResult,
    },
    w1_commit::verify_w1_opening,
};

/// Upper bound on raw preprocessing attempts (about one in three passes).
const MAX_ATTEMPTS: usize = 64;

struct Args {
    t: usize,
    n: usize,
    level: u32,
    seed: Option<u64>,
    iter: usize,
}

fn usage() -> &'static str {
    "usage: quickstart [--t T] [--n N] [--level 44|65|87] [--seed U64] [--iter K]\n\
     defaults: --t 3 --n 5 --level 65 --iter 1; requires 1 <= T and N >= 2T-1"
}

fn parse_args() -> Result<Args, String> {
    let mut a = Args {
        t: 3,
        n: 5,
        level: 65,
        seed: None,
        iter: 1,
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        if flag == "-h" || flag == "--help" {
            return Err(String::new());
        }
        let val = it
            .next()
            .ok_or_else(|| format!("missing value for {flag}"))?;
        let bad = |_| format!("bad value for {flag}: {val}");
        match flag.as_str() {
            "--t" => a.t = val.parse().map_err(bad)?,
            "--n" => a.n = val.parse().map_err(bad)?,
            "--level" => a.level = val.parse().map_err(bad)?,
            "--seed" => a.seed = Some(val.parse().map_err(bad)?),
            "--iter" => a.iter = val.parse().map_err(bad)?,
            _ => return Err(format!("unknown option {flag}")),
        }
    }
    if a.t < 1 {
        return Err("--t must be at least 1".into());
    }
    if a.n < 2 * a.t - 1 {
        return Err(format!(
            "--n {} is too small for --t {}: the committee needs N >= 2T-1 = {}",
            a.n,
            a.t,
            2 * a.t - 1
        ));
    }
    if a.n > 255 {
        return Err("--n must be at most 255".into());
    }
    if a.iter < 1 {
        return Err("--iter must be at least 1".into());
    }
    if ![44, 65, 87].contains(&a.level) {
        return Err(format!("--level must be 44, 65 or 87, not {}", a.level));
    }
    Ok(a)
}

fn secs(d: Duration) -> String {
    format!("{:.1} s", d.as_secs_f64())
}

fn run<P: MlDsaLevel>(args: &Args) -> Result<(), String> {
    let (t, n) = (args.t, args.n);
    let mut rng = match args.seed {
        Some(s) => ChaCha20Rng::seed_from_u64(s),
        None => ChaCha20Rng::from_entropy(),
    };
    let message: &[u8] = b"hello TALUS";
    let total = Instant::now();

    println!("TALUS quick start (one process, simulated parties, no network)");
    println!(
        "  parameters : ML-DSA-{}, threshold T = {t}, committee n = {n}",
        args.level
    );
    println!(
        "  rng        : {}",
        match args.seed {
            Some(s) => format!("ChaCha20 seeded with {s} (reproducible, test only)"),
            None => "ChaCha20 seeded from OS entropy".to_string(),
        }
    );
    println!("  message    : {:?}", String::from_utf8_lossy(message));

    // 1. Dealer-free key generation.
    let t0 = Instant::now();
    let (coord, signers) = dealer_free_keygen::<P>(t, n, &mut rng);
    let pk = coord.pk.clone();
    println!(
        "[keygen]     dealer-free DKG done; public key {} bytes ({})",
        pk.to_bytes().len(),
        secs(t0.elapsed())
    );

    let signers: HashMap<PartyId, _> = signers.into_iter().map(|s| (s.party_id, s)).collect();
    let quorum: Vec<PartyId> = (1..=t as PartyId).collect();
    let mut ledgers: HashMap<PartyId, ConsumedLedger> = quorum
        .iter()
        .map(|&p| (p, ConsumedLedger::new(q_s_cap::<P>())))
        .collect();
    println!("             signing quorum S = {quorum:?}");

    // Per signature: (raw attempts, online rejections, preprocessing wall time of all
    // attempts, wall time of the passing attempt, online wall time of rounds 1 and 2).
    let mut stats: Vec<(usize, usize, Duration, Duration, Duration)> = Vec::new();
    for it in 1..=args.iter {
        if args.iter > 1 {
            println!("== signature {it} of {}", args.iter);
        }
        let mut attempts = 0usize;
        let mut online_rejects = 0usize;
        let mut pre_total = Duration::ZERO;
        let sig = loop {
            // 2. Preprocessing: raw attempts until one passes the offline checks.
            let t1 = Instant::now();
            let (nonce, pass_time) = loop {
                if attempts >= MAX_ATTEMPTS {
                    return Err(format!(
                        "no preprocessed entry after {MAX_ATTEMPTS} raw attempts"
                    ));
                }
                attempts += 1;
                let ta = Instant::now();
                match preprocess_one::<P>(&coord, &quorum, &mut rng) {
                    Some(nonce) => {
                        let pass_time = ta.elapsed();
                        println!(
                            "[preprocess] attempt {attempts}: passed clearance ({})",
                            secs(ta.elapsed())
                        );
                        break (nonce, pass_time);
                    }
                    None => println!(
                        "[preprocess] attempt {attempts}: failed clearance, discarded ({})",
                        secs(ta.elapsed())
                    ),
                }
            };
            let pre_time = t1.elapsed();
            pre_total += pre_time;

            let t2 = Instant::now();
            // Nonce-reuse guard: every quorum member consumes this entry's sid before
            // releasing anything that depends on its nonce share.
            let sid = sid_from_commitment(&nonce.com_w1);
            for &pid in &quorum {
                ledgers
                    .get_mut(&pid)
                    .expect("ledger for every quorum member")
                    .try_consume(&sid, &nonce.signing_set, &quorum)
                    .map_err(|r| format!("nonce ledger refused party {pid}: {r:?}"))?;
            }

            // Online Round 1: open the committed w1; each quorum member checks the
            // opening and the echo digests must agree.
            let mut digests = Vec::with_capacity(quorum.len());
            for _ in &quorum {
                if !verify_w1_opening::<P>(&nonce.w1, &nonce.w1_opening, &nonce.com_w1) {
                    return Err("Round 1: w1 opening does not match the commitment".into());
                }
                digests.push(echo_digest::<P>(&nonce.w1, &nonce.com_w1, message));
            }
            if !digests.iter().all(|d| echo_admits(d, &digests)) {
                return Err("Round 1: echo digests disagree, abort".into());
            }
            println!("[online]     round 1 done: w1 opened and checked, echo digests agree");

            // Online Round 2: partial responses z_i = y_i + c * s1_i, then aggregation.
            let c_tilde = compute_challenge_hash::<P>(&nonce.w1, message, &pk);
            let c_poly = sample_challenge_poly(c_tilde.as_ref(), P::TAU);
            let mut z_shares = HashMap::new();
            for &pid in &quorum {
                let y_i = nonce.y_shares.get(&pid).ok_or("missing nonce share")?;
                z_shares.insert(
                    pid,
                    compute_partial_response_mpc::<P>(&signers[&pid], y_i, &c_poly),
                );
            }
            let result = mpc_online_sign::<P>(&nonce, message, &z_shares, &coord);
            let online_time = t2.elapsed();
            match result {
                MpcSignResult::Success(sig) => {
                    println!(
                        "[online]     round 2 done: {} partial responses aggregated ({})",
                        quorum.len(),
                        secs(online_time)
                    );
                    println!(
                        "             preprocessing wall time for this entry: {}",
                        secs(pre_time)
                    );
                    stats.push((attempts, online_rejects, pre_total, pass_time, online_time));
                    break sig;
                }
                other => {
                    // Standard ML-DSA norm/hint rejection after Round 2: the entry is
                    // spent (z_i were released), so start over with a fresh one.
                    online_rejects += 1;
                    let why = match other {
                        MpcSignResult::ZBoundFail => "z norm check",
                        MpcSignResult::HintFail => "hint count check",
                        _ => "post-signing verification",
                    };
                    println!("[online]     round 2 rejected by the {why}; entry spent, preprocessing a fresh one");
                }
            }
        };

        // 3. Verification with the crate's FIPS 204 verifier (empty context).
        let sig_bytes = sig.to_bytes();
        let ok = sig.verify(&pk, message);
        let tampered = sig.verify(&pk, b"hello TALUS!");
        println!(
            "[result]     signature {} bytes (FIPS 204 encoding)",
            sig_bytes.len()
        );
        println!(
            "             verify: {}",
            if ok { "accepted" } else { "REJECTED" }
        );
        println!(
            "             tampered message: {}",
            if tampered {
                "ACCEPTED (unexpected)"
            } else {
                "rejected"
            }
        );
        println!(
        "             preprocessing attempts: {attempts} raw, {online_rejects} online rejection(s)"
    );
        if !ok || tampered {
            return Err("verification check failed".into());
        }
    }

    if args.iter > 1 {
        type Stat = (usize, usize, Duration, Duration, Duration);
        let k = stats.len() as f64;
        let mean = |f: &dyn Fn(&Stat) -> f64| stats.iter().map(f).sum::<f64>() / k;
        println!(
            "== summary over {} signatures (wall time of this single-process simulation)",
            stats.len()
        );
        println!(
            "             raw preprocessing attempts per signature: mean {:.2}",
            mean(&|s| s.0 as f64)
        );
        println!(
            "             online rejections in total: {}",
            stats.iter().map(|s| s.1).sum::<usize>()
        );
        println!(
            "             preprocessing per signature (all attempts): mean {:.2} s",
            mean(&|s| s.2.as_secs_f64())
        );
        println!(
            "             passing preprocessing attempt: mean {:.2} s",
            mean(&|s| s.3.as_secs_f64())
        );
        println!(
            "             online rounds 1 and 2 (in process, no network): mean {:.1} ms",
            mean(&|s| s.4.as_secs_f64() * 1e3)
        );
    }
    println!("             total wall time: {}", secs(total.elapsed()));
    Ok(())
}

fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(a) => a,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("error: {e}");
            }
            eprintln!("{}", usage());
            return if e.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(2)
            };
        }
    };
    let res = match args.level {
        44 => run::<MlDsa44>(&args),
        65 => run::<MlDsa65>(&args),
        _ => run::<MlDsa87>(&args),
    };
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

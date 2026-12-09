//! The `distributed_setup` binary: `n` committee parties,
//! each its OWN OS process, jointly run the networked TALUS preprocess over real
//! mutually-authenticated TLS and measure the real cross-process cost.
//!
//! Deployment configuration is a SINGLE unified file ([`talus_bench::net_config`],
//! TOML) — committee size/threshold/level, every peer's real `host:port`, the TLS
//! cert directory, and the liveness bound — the same file on every node, with this
//! node's `id` supplied by the file or a `--id` override. (No per-flag scatter, no
//! hardcoded localhost.)
//!
//! Each process establishes its view of the full mesh, then runs:
//!   * Phase A — the networked nonce-DKG ([`net_nonce`](talus_bench::net_nonce)): a distributed phase
//!     whose pooled shares reconstruct `Σ_h ŷ_h` (its output is not used by Phase B).
//!   * Phase B — `--coords` networked CEF coordinates
//!     ([`net_pipeline::preprocess_coord_networked`](talus_bench::net_pipeline::preprocess_coord_networked)): a jointly-sampled mask
//!     and a shared-`B` open, each self-verified against plaintext `HighBits` of a
//!     PUBLIC demo fixture.
//!
//! Each process then prints its wall-clock + on-wire bytes.
//!
//! Scope note (the paper's statements govern): `ρ_h` is jointly
//! sampled via [`net_and::sample_rho`](talus_bench::net_and::sample_rho) and `B` is opened from summed shares, but the
//! Beaver triples come from `deal_triples`, a CENTRAL test pool dealt from a PUBLIC
//! shared seed, so every party can know all triple masks; "no party knows or steers
//! `ρ_h`" is therefore NOT established by this binary. Phase B's per-party inputs
//! `r0_h`/`w1h_h` come from a PUBLIC deterministic fixture (`what`), NOT from Phase A's
//! nonce output. Not covered: malicious generation, seed secrecy, typed ownership/
//! range/binding checks, the clearance test (the CEF's `x` is discarded), the
//! commitment/online preparation and pool integration. This demo binary runs
//! ML-DSA-44.

use std::net::SocketAddr;
use std::path::PathBuf;
use std::time::Instant;

use anyhow::{ensure, Context, Result};
use clap::Parser;
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use tokio::net::TcpListener;

use talus_bench::net_add::open_int;
use talus_bench::net_and::deal_triples;
use talus_bench::net_config::DeploymentConfig;
use talus_bench::net_mesh::Party;
use talus_bench::net_nonce::nonce_dkg;
use talus_bench::net_pipeline::preprocess_coord_networked;
use talus_core::level::MlDsa44;
use talus_core::mldsa::decompose;

#[derive(Parser, Debug)]
#[command(
    name = "distributed_setup",
    about = "TALUS networked preprocess across n processes"
)]
struct Cli {
    /// Unified deployment config (TOML). See `talus_bench::net_config`.
    #[arg(long)]
    config: PathBuf,
    /// This node's party id (overrides the config's `id`; one shared file, per-node id).
    #[arg(long)]
    id: Option<u32>,
    /// Number of CEF coordinates to run (the full preprocess loops all n_l·k).
    #[arg(long, default_value_t = 1)]
    coords: usize,
    /// Shared public seed for the deterministically pre-shared demo inputs.
    #[arg(long, default_value_t = 0xC205)]
    seed: u64,
    /// pinned SHA3-256 (hex) of the config file, from the authenticated provisioning
    /// channel; required for a BOUND config (one carrying certificate fingerprints).
    #[arg(long)]
    config_sha3: Option<String>,
    /// per-node override of the config's `[tls] certs_dir` (this party's own leaves).
    #[arg(long)]
    certs_dir: Option<PathBuf>,
    /// startup deadline for establishing the mesh, in seconds.
    #[arg(long, default_value_t = 60)]
    setup_timeout_secs: u64,
    /// TEST-ONLY: run an UNBOUND config (shared PKI, claimed peer ids). The only fallback.
    #[arg(long, default_value_t = false)]
    test_identities: bool,
}

fn main() -> Result<()> {
    // Explicit large stack: see `talus_bench::big_stack`.
    talus_bench::big_stack::run_tokio(async_main)
}

async fn async_main() -> Result<()> {
    let cli = Cli::parse();
    let pinned = cli
        .config_sha3
        .as_deref()
        .map(talus_bench::tls::parse_hex32)
        .transpose()
        .context("--config-sha3")?;
    let cfg = DeploymentConfig::load_pinned(&cli.config, pinned.as_ref())
        .context("load deployment config")?;
    let binding = cfg.cert_binding()?;
    if binding.is_some() {
        ensure!(pinned.is_some(), "a BOUND config requires --config-sha3 (pinned digest from the authenticated provisioning channel)");
        ensure!(
            !cli.test_identities,
            "--test-identities conflicts with a BOUND config"
        );
    } else {
        ensure!(
            cli.test_identities,
            "config has no certificate binding: refusing to run without --test-identities (TEST-ONLY shared PKI, claimed peer ids)"
        );
        eprintln!("WARNING: TEST-ONLY mesh (shared PKI, claimed peer ids); not for deployment");
    }
    let certs_dir = cli
        .certs_dir
        .clone()
        .unwrap_or_else(|| cfg.tls.certs_dir.clone());
    let id = cfg.resolved_id(cli.id)?;
    let (n, t) = (cfg.parties(), cfg.threshold());
    ensure!(
        cfg.committee.level == "ML-DSA-44",
        "this demo binary runs ML-DSA-44; config level is {} (full level dispatch is deployment work)",
        cfg.committee.level
    );

    let addrs = cfg.peer_addrs()?;
    let my_addr: SocketAddr = addrs[&id];
    let listener = TcpListener::bind(my_addr)
        .await
        .with_context(|| format!("bind {my_addr}"))?;

    let mut party = Party::establish_bound(
        id,
        n,
        listener,
        &addrs,
        &certs_dir,
        binding.as_ref(),
        Some(std::time::Duration::from_secs(cli.setup_timeout_secs)),
    )
    .await
    .context("establish mesh")?;
    party.set_round_timeout(cfg.round_timeout());
    eprintln!(
        "party {id} mesh up ({} peers, level {})",
        party.peers().len(),
        cfg.committee.level
    );

    // ── Phase A: networked nonce-DKG (real distributed phase) ──
    let quorum: Vec<u32> = (1..=t as u32).collect();
    let mut nd_rng = ChaCha20Rng::seed_from_u64(cli.seed ^ 0x1 ^ id as u64);
    let a0_bytes = party.bytes_sent();
    let a0 = Instant::now();
    let _out = nonce_dkg::<MlDsa44>(&party, 0, &quorum, t, n, &mut nd_rng)
        .await
        .context("nonce-DKG")?;
    let nonce_bytes = party.bytes_sent() - a0_bytes;
    let nonce_ms = a0.elapsed().as_millis();

    // ── Phase B: networked CEF coordinates (byte-exact self-check) ──
    // Each coordinate runs `net_pipeline::preprocess_coord_networked`: a jointly-
    // sampled mask + a shared-`B` open (triples from a public-seed test pool, see the
    // scope note). Each party's `r0_h`/`w1h_h` come from the PUBLIC demo fixture
    // below, not from Phase A's nonce output.
    let gamma2 = 95_232u64;
    let alpha = 2 * gamma2;
    let q = 8_380_417u64;
    let committee = n;
    let idx = (id - 1) as usize;

    let b0 = party.bytes_sent();
    let bstart = Instant::now();
    for c in 0..cli.coords {
        // Deterministic per-h contributions ŵ_h (public in this self-check demo);
        // each party uses only its own (index `idx`) below.
        let what: Vec<u64> = (0..committee)
            .map(|h| (q / 2) + (h as u64) * 700_003 + (c as u64) * 13)
            .collect();
        let w_sum: u128 = what.iter().map(|&v| v as u128).sum();
        let w1_expected = decompose((w_sum % q as u128) as u32, gamma2 as u32).0 as u64;

        let wv = what[idx];
        let (r0, w1h) = (wv % alpha, wv / alpha);

        let mut srng = ChaCha20Rng::seed_from_u64(cli.seed.wrapping_add(0xC0FFEE + c as u64));
        let triples = deal_triples(32_000, t, n, &mut srng)?;
        let mut rng = ChaCha20Rng::seed_from_u64(cli.seed ^ 0x5A5A ^ ((c as u64) << 8) ^ id as u64);

        let round_base = 10_000_000u64 * (c as u64 + 1);
        let w1 = preprocess_coord_networked(
            &party,
            round_base,
            r0,
            w1h,
            alpha,
            q,
            gamma2,
            committee,
            t,
            &triples[idx],
            &mut rng,
        )
        .await
        .with_context(|| format!("networked coord {c}"))?;
        let w1_val = open_int(&party, round_base + 8_000_000, &w1, t).await?;
        ensure!(
            w1_val == w1_expected,
            "coord {c}: w1 {w1_val} != HighBits {w1_expected}"
        );
    }
    let cef_bytes = party.bytes_sent() - b0;
    let cef_ms = bstart.elapsed().as_millis();

    println!(
        "PARTY {} OK  |C|={} T={} coords={}  nonce-DKG={}B/{}ms  CEF={}B/{}ms  total_sent={}B",
        id,
        n,
        t,
        cli.coords,
        nonce_bytes,
        nonce_ms,
        cef_bytes,
        cef_ms,
        party.bytes_sent(),
    );
    Ok(())
}

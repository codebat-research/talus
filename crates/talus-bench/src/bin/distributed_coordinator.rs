//! TALUS distributed coordinator binary.
//!
//! Uses ML-DSA-65 by default. For other levels, modify the type alias below.
//!
//! each signer channel is a mutually-authenticated TLS connection.
//! This coordinator acts as the TLS *client*: it presents its own certificate
//! and verifies each signer's certificate against the shared CA (matching the
//! signer server name / SNI).

use anyhow::{Context, Result};
use clap::Parser;
use std::collections::HashMap;
use std::path::PathBuf;
use std::time::{Duration, Instant};
use tokio::net::TcpStream;
use tokio_rustls::client::TlsStream;
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::TlsConnector;

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::party_auth;
use talus_bench::protocol::{CoordMessage, SignerMessage};
use talus_bench::tls;
use talus_core::{
    level::{MlDsa65, MlDsaLevel},
    sharing::PartyId,
};
use talus_mpc::{
    blame::verify_echo,
    blame::verify_identity,
    keygen::MpcCoordinatorState,
    legacy_cef::preprocess::MpcPreprocessedNonce,
    legacy_cef::{mpc_online_sign, MpcSignResult},
    sign::echo_digest,
    w1_commit::verify_w1_opening,
};

type Level = MlDsa65;

/// Mutually-authenticated TLS stream to a signer (client side of the handshake).
type SignerStream = TlsStream<TcpStream>;

#[derive(Parser, Debug)]
#[command(
    name = "distributed_coordinator",
    about = "TALUS distributed coordinator"
)]
struct Cli {
    #[arg(long)]
    state: PathBuf,

    #[arg(long)]
    nonce: PathBuf,

    /// index of the entry in each signer's loaded, filename-sorted nonce directory,
    /// sent in the existing SignRequest field. It is NOT a cryptographic identity and there is
    /// no automatic synchronisation: it must name the same entry as --nonce. A mismatch is
    /// caught before any response by the echo-digest comparison below; a consumed entry is
    /// never retried.
    #[arg(long, default_value_t = 0)]
    nonce_index: u32,

    #[arg(long)]
    signers: String,

    #[arg(long, default_value = "Hello TALUS")]
    message: String,

    #[arg(long, default_value_t = 10)]
    connect_timeout: u64,

    /// Directory holding the mTLS PEM files (CA + coordinator cert/key).
    /// Generate a TEST-ONLY set with the `gen_certs` binary; a deployment
    /// supplies its own.
    #[arg(long, default_value = "certs")]
    certs: PathBuf,

    /// the public identity registry (TOML `[[identity]] id, ed25519`).
    #[arg(long)]
    registry: Option<PathBuf>,

    /// pinned SHA3-256 (hex) of the registry file, from the authenticated
    /// provisioning channel.
    #[arg(long)]
    registry_sha3: Option<String>,

    /// TEST-ONLY: use the public harness identity derivation. The only fallback.
    #[arg(long, default_value_t = false)]
    test_identities: bool,
}

fn main() -> Result<()> {
    // Explicit large stack: see `talus_bench::big_stack`.
    talus_bench::big_stack::run_tokio(async_main)
}

async fn async_main() -> Result<()> {
    let cli = Cli::parse();

    let coord_bytes = std::fs::read(&cli.state)
        .with_context(|| format!("Cannot read {}", cli.state.display()))?;
    let coordinator: MpcCoordinatorState<Level> =
        bincode::deserialize(&coord_bytes).context("Deserialize coordinator state")?;

    let nonce_bytes = std::fs::read(&cli.nonce)
        .with_context(|| format!("Cannot read {}", cli.nonce.display()))?;
    let nonce: MpcPreprocessedNonce<Level> =
        bincode::deserialize(&nonce_bytes).context("Deserialize nonce")?;
    // the coordinator stores no nonce share; refuse anything else (e.g. a legacy
    // replicated pool file).
    if !nonce.is_coordinator_export() {
        anyhow::bail!(
            "{} is not a coordinator export (nonce shares, Ay/w1 shares or r0 present, e.g. a legacy replicated pool file); refusing to load",
            cli.nonce.display()
        );
    }
    // validate the coordinator's own export before any SignRequest (previously checked
    // only after the responses were collected).
    anyhow::ensure!(
        verify_w1_opening::<Level>(&nonce.w1, &nonce.w1_opening, &nonce.com_w1),
        "{}: stored w1 does not open the entry commitment com_w1; no request sent",
        cli.nonce.display()
    );

    // the identity registry, resolved BEFORE connecting: private (pinned file that
    // must cover every party 1..=num_parties) or the explicit TEST mode.
    let registry = if cli.test_identities {
        anyhow::ensure!(
            cli.registry.is_none() && cli.registry_sha3.is_none(),
            "--test-identities conflicts with a private registry"
        );
        eprintln!("WARNING: TEST-ONLY identities (public harness derivation): anyone can derive every party's identity key; not for deployment");
        party_auth::harness_registry(coordinator.num_parties)
    } else {
        let (reg, pin) = match (&cli.registry, &cli.registry_sha3) {
            (Some(a), Some(b)) => (a, b),
            _ => anyhow::bail!(
                "identity inputs missing: pass --registry and --registry-sha3 (or --test-identities for the TEST-ONLY harness)"
            ),
        };
        let pin = tls::parse_hex32(pin).context("--registry-sha3")?;
        let reg = party_auth::LoadedRegistry::load(reg, &pin)?;
        let all: Vec<PartyId> = (1..=coordinator.num_parties as PartyId).collect();
        reg.registry_for(&all)
            .context("registry does not cover every party")?
    };

    let message = cli.message.as_bytes().to_vec();

    let signer_addrs: Vec<&str> = cli.signers.split(',').map(|s| s.trim()).collect();
    println!(
        "Connecting to {} signers: {:?}",
        signer_addrs.len(),
        signer_addrs
    );

    // build the mutual-TLS client config (presents the coordinator
    // cert, verifies each signer against the shared CA under a fixed server
    // name / SNI).
    let tls_config = tls::client_config(&cli.certs)
        .with_context(|| format!("Build mTLS client config from {}", cli.certs.display()))?;
    let connector = TlsConnector::from(tls_config);
    let server_name = ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string())
        .context("Invalid signer server name")?;

    let deadline = Instant::now() + Duration::from_secs(cli.connect_timeout);
    let mut streams: Vec<(SignerStream, u32)> = Vec::new();

    for addr in &signer_addrs {
        let addr = addr.to_string();
        let tcp = loop {
            match TcpStream::connect(&addr).await {
                Ok(s) => break s,
                Err(e) => {
                    if Instant::now() >= deadline {
                        anyhow::bail!("Timeout connecting to {}: {}", addr, e);
                    }
                    tokio::time::sleep(Duration::from_millis(500)).await;
                }
            }
        };
        let stream = connector
            .connect(server_name.clone(), tcp)
            .await
            .with_context(|| format!("mTLS handshake with {addr}"))?;
        println!("  Connected to {addr} (mTLS established)");
        streams.push((stream, 0));
    }

    // Identity binding: the coordinator holds the registry of every party's public
    // identity key, challenges each connection, and verifies the signer's proof against the
    // registered key for the party_id it claims — so a signer cannot claim an id whose key it
    // does not hold (no impersonation), regardless of the shared signer TLS cert.
    // `registry` was resolved before connecting (private registry or explicit TEST mode).
    for (stream, party_id) in &mut streams {
        let challenge: [u8; 32] = rand::random();
        send_msg(stream, &CoordMessage::Hello { challenge })
            .await
            .context("send Hello")?;
        let msg: SignerMessage = recv_msg(stream).await.context("recv Ready")?;
        match msg {
            SignerMessage::Ready {
                party_id: pid,
                proof,
            } => {
                if !verify_identity(&registry, pid, &challenge, &proof) {
                    anyhow::bail!(
                        "signer identity proof failed for claimed party_id={pid} — rejecting connection"
                    );
                }
                *party_id = pid;
                println!(
                    "  Signer party_id={} is ready (identity authenticated)",
                    pid
                );
            }
            _ => anyhow::bail!("Expected Ready message"),
        }
    }

    // the authenticated Ready roster must be EXACTLY the entry's bound quorum S
    // (one connection per member, no duplicate, no outsider) before any SignRequest is
    // sent, so no signer consumes an entry for a mis-assembled roster.
    let mut roster: Vec<PartyId> = streams.iter().map(|(_, pid)| *pid).collect();
    roster.sort_unstable();
    let connected = roster.len();
    roster.dedup();
    let mut bound_s: Vec<PartyId> = nonce.signing_set.clone();
    bound_s.sort_unstable();
    anyhow::ensure!(
        roster.len() == connected && roster == bound_s,
        "authenticated signer roster is not exactly the bound quorum {:?} (connected ids in connection order: {:?}); no request sent",
        bound_s,
        streams.iter().map(|(_, pid)| *pid).collect::<Vec<_>>()
    );

    // Each signer derives w1 / commitment / sid from its OWN copy of the nonce, so the
    // coordinator only names the pool entry and the message. This binary loads a single
    // nonce, so it performs exactly ONE signature; a throughput/latency benchmark over
    // many signatures must supply a pool of DISTINCT nonces (one per signature).
    let quorum: Vec<u32> = nonce.signing_set.clone();

    println!("\nSigning once (a nonce is single-use under the nonce ledger) ...");

    let t_start = Instant::now();

    // ── Round 1: the request names the nonce (nonce_index) + its bound quorum + the
    // message; the signer derives w1 / commitment / sid from its own stored nonce.
    let req = CoordMessage::SignRequest {
        nonce_index: cli.nonce_index,
        quorum: quorum.clone(),
        message: message.clone(),
    };
    for (stream, _) in &mut streams {
        send_msg(stream, &req).await.context("send SignRequest")?;
    }

    // ── Echo round: collect each signer's SIGNED echo, relay the full set back so every
    // signer can authenticate the others and check agreement before releasing z_i.
    let mut echoes: Vec<talus_bench::protocol::SignedEcho> = Vec::with_capacity(streams.len());
    for (stream, pid) in &mut streams {
        match recv_msg(stream).await.context("recv Echo")? {
            SignerMessage::Echo { echo } => {
                anyhow::ensure!(
                    echo.party_id == *pid,
                    "echo on the connection of party {} claims party {}; EchoSet not relayed",
                    pid,
                    echo.party_id
                );
                echoes.push(echo)
            }
            SignerMessage::Abort { party_id, reason } => {
                anyhow::bail!("signer {party_id} aborted in Round 1: {reason}")
            }
            _ => anyhow::bail!("Expected Echo"),
        }
    }
    // (honest-coordinator input validation): before relaying the set that lets the
    // signers release z_i, require exactly one echo per member of the bound quorum S, each
    // received on that member's authenticated connection (above), validly signed under the
    // registry, and equal to the digest of THIS coordinator's own entry and message. A
    // different locally stored w1/commitment, or a different --nonce-index entry, at any
    // signer fails here, before any honest SignResponse. A malicious coordinator can skip
    // this check; the signers keep their own exact-S echo guard.
    let mut echo_ids: Vec<PartyId> = echoes.iter().map(|e| e.party_id).collect();
    echo_ids.sort_unstable();
    echo_ids.dedup();
    anyhow::ensure!(
        echo_ids.len() == echoes.len() && echo_ids == bound_s,
        "collected echoes are not exactly the bound quorum {:?}; EchoSet not relayed",
        bound_s
    );
    if let Some(e) = echoes
        .iter()
        .find(|e| !verify_echo(&registry, e.party_id, &e.digest, &e.signature))
    {
        anyhow::bail!(
            "echo from party {} failed signature check; EchoSet not relayed",
            e.party_id
        );
    }
    let expected = echo_digest::<Level>(&nonce.w1, &nonce.com_w1, &message);
    if let Some(e) = echoes.iter().find(|e| e.digest != expected) {
        anyhow::bail!(
            "echo from party {} does not match the coordinator's own entry and message; EchoSet not relayed, no response requested",
            e.party_id
        );
    }
    let echo_set = CoordMessage::EchoSet { echoes };
    for (stream, _) in &mut streams {
        send_msg(stream, &echo_set).await.context("send EchoSet")?;
    }

    // ── Round 2: partial responses (only sent after each signer agreed).
    let mut z_shares: HashMap<PartyId, <Level as MlDsaLevel>::S1Vec> = HashMap::new();
    for (stream, pid) in &mut streams {
        match recv_msg(stream).await.context("recv SignResponse")? {
            SignerMessage::SignResponse {
                party_id,
                z_i_bytes,
            } => {
                let z_i: <Level as MlDsaLevel>::S1Vec =
                    bincode::deserialize(&z_i_bytes).context("Deserialize z_i")?;
                z_shares.insert(party_id, z_i);
                let _ = pid;
            }
            SignerMessage::Abort { party_id, reason } => {
                anyhow::bail!("signer {party_id} aborted in echo round: {reason}")
            }
            _ => anyhow::bail!("Expected SignResponse"),
        }
    }

    let t_network = t_start.elapsed();

    let result = mpc_online_sign::<Level>(&nonce, &message, &z_shares, &coordinator);
    let t_total = t_start.elapsed();

    let mut verified = false;
    match result {
        MpcSignResult::Success(sig) => {
            verified = sig.verify(&coordinator.pk, &message);
            println!(
                "  network={:.3}ms total={:.3}ms verify={}",
                t_network.as_secs_f64() * 1000.0,
                t_total.as_secs_f64() * 1000.0,
                if verified { "OK" } else { "FAIL" }
            );
        }
        MpcSignResult::ZBoundFail => println!("  ZBoundFail"),
        MpcSignResult::HintFail => println!("  HintFail"),
        MpcSignResult::VerifyFail => println!("  VerifyFail"),
    }

    for (stream, _) in &mut streams {
        let _ = send_msg(stream, &CoordMessage::Done).await;
    }

    println!("\n=== Online-sign latency (single signature) ===");
    println!(
        "Network round-trips: {:.3}ms",
        t_network.as_secs_f64() * 1000.0
    );
    println!(
        "Total (incl. combine): {:.3}ms",
        t_total.as_secs_f64() * 1000.0
    );
    println!(
        "Signature verified: {}",
        if verified { "yes" } else { "no" }
    );
    println!(
        "\nNote: one nonce signs exactly once. To benchmark throughput over many\n\
         signatures, supply a pool of distinct preprocessed nonces (one per signature)."
    );

    Ok(())
}

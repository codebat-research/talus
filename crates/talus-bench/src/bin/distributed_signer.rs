//! TALUS distributed signer binary.
//!
//! Uses ML-DSA-65 by default. For other levels, modify the type alias below.
//!
//! the coordinator/signer channel is a mutually-authenticated TLS
//! connection. This signer acts as the TLS *server*: it presents its own
//! certificate and requires + verifies the coordinator's client certificate
//! against the shared CA before serving any request.

use anyhow::{Context, Result};
use clap::Parser;
use std::collections::HashSet;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use tokio::net::TcpListener;
use tokio_rustls::TlsAcceptor;

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::party_auth;
use talus_bench::protocol::{CoordMessage, SignedEcho, SignerMessage};
use talus_bench::tls;
use talus_core::{
    level::{MlDsa65, MlDsaLevel},
    mldsa::sample_challenge_poly,
    types::compute_challenge_hash,
};
use talus_mpc::{
    blame::{prove_identity, sign_echo, verify_echo},
    keygen::MpcSignerState,
    legacy_cef::preprocess::MpcPreprocessedNonce,
    nonce_ledger::{q_s_cap, sid_from_commitment, ConsumedLedger, LedgerReject, LedgerStore, Sid},
    sign::{compute_partial_response_mpc, echo_admits, echo_digest},
    w1_commit::verify_w1_opening,
};

type Level = MlDsa65;

#[derive(Parser, Debug)]
#[command(name = "distributed_signer", about = "TALUS distributed signer")]
struct Cli {
    #[arg(long)]
    state: PathBuf,

    #[arg(long)]
    nonces: PathBuf,

    #[arg(long, default_value = "0.0.0.0:7001")]
    listen: String,

    /// Directory holding the mTLS PEM files (CA + signer cert/key). Generate a
    /// TEST-ONLY set with the `gen_certs` binary; a deployment supplies its own.
    #[arg(long, default_value = "certs")]
    certs: PathBuf,

    /// Crash-durable consumed-nonce ledger file (nonce-lifecycle rollback
    /// protection). Defaults to `talus_ledger_p<party_id>.log` in the working dir; a
    /// deployment MUST point this at durable, replay-protected storage.
    #[arg(long)]
    ledger: Option<PathBuf>,

    /// this party's PRIVATE Ed25519 identity seed file (32 raw bytes or 64 hex).
    #[arg(long)]
    identity_seed: Option<PathBuf>,

    /// the public identity registry (TOML `[[identity]] id, ed25519`).
    #[arg(long)]
    registry: Option<PathBuf>,

    /// pinned SHA3-256 (hex) of the registry file, from the authenticated
    /// provisioning channel.
    #[arg(long)]
    registry_sha3: Option<String>,

    /// TEST-ONLY: use the public harness identity derivation (anyone can derive every
    /// party's key). The only fallback; never implied by missing inputs.
    #[arg(long, default_value_t = false)]
    test_identities: bool,
}

/// Crash-durable file-backed [`LedgerStore`] realizing the paper's nonce-lifecycle rollback
/// protection. Append-only log of `hex(sid) q_s` lines; each record is flushed and
/// `fsync`'d before it is acknowledged, so a consumed nonce survives a crash/restart.
/// On open, [`load`](LedgerStore::load) replays the log to restore the consumed set +
/// the highest counter.
#[derive(Debug)]
struct FileLedgerStore {
    path: PathBuf,
    file: Option<File>,
}

impl FileLedgerStore {
    fn open(path: PathBuf) -> Self {
        Self { path, file: None }
    }
}

fn encode_hex(b: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn decode_hex32(s: &str) -> Option<Sid> {
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

impl LedgerStore for FileLedgerStore {
    fn load(&mut self) -> (HashSet<Sid>, u64) {
        let mut seen = HashSet::new();
        let mut q_s = 0u64;
        if let Ok(f) = File::open(&self.path) {
            for line in BufReader::new(f).lines().map_while(std::result::Result::ok) {
                let mut it = line.split_whitespace();
                if let (Some(hex), Some(q)) = (it.next(), it.next()) {
                    if let (Some(sid), Ok(qv)) = (decode_hex32(hex), q.parse::<u64>()) {
                        seen.insert(sid);
                        q_s = q_s.max(qv);
                    }
                }
            }
        }
        (seen, q_s)
    }

    fn record(&mut self, sid: &Sid, q_s: u64) -> std::io::Result<()> {
        if self.file.is_none() {
            self.file = Some(
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(&self.path)?,
            );
        }
        let f = self.file.as_mut().expect("just opened");
        writeln!(f, "{} {}", encode_hex(sid), q_s)?;
        f.flush()?;
        f.sync_all()?; // fsync: durable BEFORE try_consume acknowledges the mark
        Ok(())
    }
}

fn main() -> Result<()> {
    // Explicit large stack: see `talus_bench::big_stack`.
    talus_bench::big_stack::run_tokio(async_main)
}

async fn async_main() -> Result<()> {
    let cli = Cli::parse();

    let signer_bytes = std::fs::read(&cli.state)
        .with_context(|| format!("Cannot read {}", cli.state.display()))?;
    let signer: MpcSignerState<Level> =
        bincode::deserialize(&signer_bytes).context("Deserialize signer state")?;

    println!(
        "Signer party_id={} loaded from {}",
        signer.party_id,
        cli.state.display()
    );

    let mut nonce_files: Vec<_> = std::fs::read_dir(&cli.nonces)
        .with_context(|| format!("Cannot read nonce dir {}", cli.nonces.display()))?
        .filter_map(|e| e.ok())
        .filter(|e| e.file_name().to_string_lossy().starts_with("nonce_"))
        .collect();
    nonce_files.sort_by_key(|e| e.file_name());

    let mut nonces: Vec<MpcPreprocessedNonce<Level>> = Vec::with_capacity(nonce_files.len());
    for entry in &nonce_files {
        let bytes = std::fs::read(entry.path())
            .with_context(|| format!("Cannot read {}", entry.path().display()))?;
        let nonce: MpcPreprocessedNonce<Level> = bincode::deserialize(&bytes)
            .with_context(|| format!("Deserialize {}", entry.path().display()))?;
        // load only this signer's export (own nonce share; no r0 / Ay / w1 shares). A
        // legacy replicated pool file carries every quorum member's share and is refused.
        if !nonce.is_signer_export(signer.party_id) {
            anyhow::bail!(
                "{} is not a per-signer export for party {} (other parties' nonce shares, Ay/w1 shares or r0 present, e.g. a legacy replicated pool file); refusing to load",
                entry.path().display(),
                signer.party_id
            );
        }
        nonces.push(nonce);
    }
    println!(
        "Loaded {} nonce(s) from {}",
        nonces.len(),
        cli.nonces.display()
    );

    // identity inputs, resolved BEFORE listening. Private mode: own seed + pinned
    // registry; the seed must match this party's entry and the registry must cover the
    // bound quorum of every loaded entry. TEST mode only with the explicit flag.
    let (identity, private_registry) = if cli.test_identities {
        anyhow::ensure!(
            cli.identity_seed.is_none() && cli.registry.is_none() && cli.registry_sha3.is_none(),
            "--test-identities conflicts with private identity inputs"
        );
        eprintln!("WARNING: TEST-ONLY identities (public harness derivation): anyone can derive every party's identity key; not for deployment");
        (party_auth::harness_identity(signer.party_id), None)
    } else {
        let (seed, reg, pin) = match (&cli.identity_seed, &cli.registry, &cli.registry_sha3) {
            (Some(a), Some(b), Some(c)) => (a, b, c),
            _ => anyhow::bail!(
                "identity inputs missing: pass --identity-seed, --registry and --registry-sha3 (or --test-identities for the TEST-ONLY harness)"
            ),
        };
        let pin = tls::parse_hex32(pin).context("--registry-sha3")?;
        let reg = party_auth::LoadedRegistry::load(reg, &pin)?;
        let kp = party_auth::load_identity_seed(seed, signer.party_id)?;
        anyhow::ensure!(
            reg.public_of(signer.party_id) == Some(&kp.public_key().public),
            "identity seed does not match the registry entry for party {}",
            signer.party_id
        );
        for nonce in &nonces {
            reg.registry_for(&nonce.signing_set)
                .context("registry does not cover a bound quorum")?;
        }
        (kp, Some(reg))
    };

    // build the mutual-TLS server config (requires client auth).
    let tls_config = tls::server_config(&cli.certs)
        .with_context(|| format!("Build mTLS server config from {}", cli.certs.display()))?;
    let acceptor = TlsAcceptor::from(tls_config);

    let listener = TcpListener::bind(&cli.listen)
        .await
        .with_context(|| format!("Cannot bind to {}", cli.listen))?;
    println!("Listening on {} (mTLS) ...", cli.listen);

    let (tcp, peer) = listener.accept().await.context("accept")?;
    let mut stream = acceptor
        .accept(tcp)
        .await
        .with_context(|| format!("mTLS handshake with {peer}"))?;
    println!("Coordinator connected from {peer} (mTLS established)");

    // Identity binding: the coordinator challenges first; this signer proves control of
    // its registered identity key for the party_id it claims. The shared signer TLS cert only
    // proves "a legitimate signer", so this pins WHICH party without trusting a bare claim.
    // `identity` was resolved before listening (private seed or explicit TEST mode).
    let challenge = match recv_msg(&mut stream).await.context("recv Hello")? {
        CoordMessage::Hello { challenge } => challenge,
        _ => anyhow::bail!("expected Hello handshake before Ready"),
    };
    let proof = prove_identity(&identity, &challenge);
    send_msg(
        &mut stream,
        &SignerMessage::Ready {
            party_id: signer.party_id,
            proof,
        },
    )
    .await
    .context("send Ready")?;

    // state carried from Round 1 (SignRequest) to the echo round (EchoSet).
    struct Pending {
        nonce_idx: usize,
        w1: <Level as MlDsaLevel>::S2Vec,
        message: Vec<u8>,
        my_digest: [u8; 32],
    }
    let mut pending: Option<Pending> = None;
    let pid = signer.party_id;
    // per-signer consumed-nonce ledger — the single admission gate for one-time
    // use, quorum binding, the cap, and DURABLE rollback protection. The consumed set +
    // counter are persisted to a crash-durable file so a restart never resurrects a
    // consumed nonce (nonce lifecycle).
    let ledger_path = cli
        .ledger
        .clone()
        .unwrap_or_else(|| PathBuf::from(format!("talus_ledger_p{pid}.log")));
    let mut ledger =
        ConsumedLedger::with_store(q_s_cap::<Level>(), FileLedgerStore::open(ledger_path));
    macro_rules! abort {
        ($reason:expr) => {{
            pending = None;
            send_msg(
                &mut stream,
                &SignerMessage::Abort {
                    party_id: pid,
                    reason: $reason.into(),
                },
            )
            .await
            .context("send Abort")?;
            continue;
        }};
    }

    loop {
        let msg: CoordMessage = match recv_msg(&mut stream).await {
            Ok(m) => m,
            Err(e) => {
                eprintln!("Connection closed or error: {e}");
                break;
            }
        };

        match msg {
            CoordMessage::Done => {
                println!("Received Done, exiting.");
                break;
            }
            // Hello is the one-shot identity handshake, already consumed before this loop; a
            // second Hello mid-session is a protocol violation.
            CoordMessage::Hello { .. } => abort!("unexpected Hello after handshake"),
            // ── Round 1: bind the request to THIS signer's own committed nonce, then send
            // this signer's echo digest.
            CoordMessage::SignRequest {
                nonce_index,
                quorum,
                message,
            } => {
                let nonce_idx = nonce_index as usize;
                if nonce_idx >= nonces.len() {
                    abort!(format!("nonce_index {nonce_idx} out of range"));
                }
                // validate THIS signer's own selected entry BEFORE consuming it: the stored
                // plaintext w1 must open the entry's commitment com_w1 (the helper used by the
                // monolithic sign.rs). A mismatched record is rejected without consuming the entry
                // and without any Echo or SignResponse. This validates the current plaintext
                // reference format; it does not realise secret w1 rows.
                {
                    let e = &nonces[nonce_idx];
                    if !verify_w1_opening::<Level>(&e.w1, &e.w1_opening, &e.com_w1) {
                        abort!("stored w1 does not open the entry commitment com_w1; entry not consumed");
                    }
                }
                // Nonce ledger — the SINGLE admission gate. The sid is derived from
                // THIS signer's OWN committed nonce, never a coordinator label, so a
                // reused nonce_index re-derives the SAME sid → Replay. try_consume also
                // enforces quorum binding (request quorum vs the nonce's bound S) and
                // durably persists the mark. Consume (and succeed) BEFORE emitting.
                let sid = sid_from_commitment(&nonces[nonce_idx].com_w1);
                match ledger.try_consume(&sid, &nonces[nonce_idx].signing_set, &quorum) {
                    Ok(()) => {}
                    Err(LedgerReject::QuorumMismatch) => {
                        abort!("quorum mismatch: request quorum != nonce's bound quorum S")
                    }
                    Err(LedgerReject::Replay) => abort!("nonce already consumed (reuse)"),
                    Err(LedgerReject::CapReached) => {
                        abort!("signature cap reached; key rotation required")
                    }
                    Err(LedgerReject::PersistFailed) => {
                        abort!(
                            "nonce ledger persist failed; refusing to emit z (rollback protection)"
                        )
                    }
                }
                // The signer acts on the plaintext w1 of its OWN per-consumer pool entry (checked
                // against com_w1 above); no w1 is received online. The echo digest binds
                // w1, com_w1 and the message across signers.
                let w1 = nonces[nonce_idx].w1.clone();
                let com = nonces[nonce_idx].com_w1;
                let my_digest = echo_digest::<Level>(&w1, &com, &message);
                pending = Some(Pending {
                    nonce_idx,
                    w1,
                    message,
                    my_digest,
                });
                let echo = SignedEcho {
                    party_id: pid,
                    digest: my_digest,
                    signature: sign_echo(&identity, &my_digest),
                };
                send_msg(&mut stream, &SignerMessage::Echo { echo })
                    .await
                    .context("send Echo")?;
            }
            // ── Echo round: only release z_i if EVERY signer's digest agrees (and
            // this signer's own digest is among them). Catches an equivocating
            // coordinator that fed different (w1, com) to different signers.
            CoordMessage::EchoSet { echoes } => {
                let p = match pending.take() {
                    Some(p) => p,
                    None => abort!("EchoSet without a pending SignRequest"),
                };
                // Authenticate every echo against the quorum's registered identity keys, so a
                // coordinator cannot fabricate a per-signer "consensus" from unsigned digests.
                let registry = match &private_registry {
                    None => party_auth::harness_registry_for(&nonces[p.nonce_idx].signing_set),
                    Some(r) => match r.registry_for(&nonces[p.nonce_idx].signing_set) {
                        Ok(x) => x,
                        Err(_) => abort!("identity registry lacks a member of the bound quorum S"),
                    },
                };
                // Find the first bad echo, then abort OUTSIDE any inner loop (abort! ends
                // with `continue`, which inside `for` would only skip to the next echo).
                if let Some(e) = echoes
                    .iter()
                    .find(|e| !verify_echo(&registry, e.party_id, &e.digest, &e.signature))
                {
                    abort!(format!(
                        "echo from party {} failed signature check",
                        e.party_id
                    ));
                }
                // Input contract: the relayed set must contain EXACTLY one echo from every
                // member of this nonce's bound quorum S (no subset, no duplicate, no outsider), so a
                // coordinator cannot admit a signer on a partial, self-consistent set.
                let mut echo_ids: Vec<u32> = echoes.iter().map(|e| e.party_id).collect();
                echo_ids.sort_unstable();
                echo_ids.dedup();
                let mut bound_s = nonces[p.nonce_idx].signing_set.clone();
                bound_s.sort_unstable();
                if echo_ids.len() != echoes.len() || echo_ids != bound_s {
                    abort!("echo set is not exactly the bound quorum");
                }
                let digests: Vec<[u8; 32]> = echoes.iter().map(|e| e.digest).collect();
                if !echo_admits(&p.my_digest, &digests) {
                    abort!("echo disagreement — equivocation detected");
                }
                let c_tilde = compute_challenge_hash::<Level>(&p.w1, &p.message, &signer.pk);
                let c_poly = sample_challenge_poly(c_tilde.as_ref(), Level::TAU);
                let nonce = &nonces[p.nonce_idx];
                let y_i = match nonce.y_shares.get(&pid) {
                    Some(y) => y,
                    None => abort!(format!("no y_share for party {pid}")),
                };
                let z_i = compute_partial_response_mpc::<Level>(&signer, y_i, &c_poly);
                let z_i_bytes = bincode::serialize(&z_i).context("Serialize z_i")?;
                send_msg(
                    &mut stream,
                    &SignerMessage::SignResponse {
                        party_id: pid,
                        z_i_bytes,
                    },
                )
                .await
                .context("send SignResponse")?;
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use talus_mpc::nonce_ledger::{q_s_cap, ConsumedLedger, LedgerReject, Sid};

    fn temp_path(tag: &str) -> PathBuf {
        std::env::temp_dir().join(format!("talus_ledger_{tag}_{}.log", std::process::id()))
    }

    /// Crash-durability experiment for the REAL `FileLedgerStore` (not the mock):
    /// consume a nonce, DROP the ledger (each record was flush+fsync'd, so this stands
    /// in for a crash), reopen a fresh ledger over the SAME file, and confirm the
    /// consumed nonce is refused as `Replay` and the counter resumed from disk. FAILS if
    /// the store does not actually persist to / reload from the file — the refutation the
    /// mock-backed unit test structurally could not perform.
    #[test]
    fn file_ledger_survives_a_restart() {
        let path = temp_path("restart");
        let _ = std::fs::remove_file(&path);
        let sid: Sid = [0x7fu8; 32];
        let q3 = [1u32, 2, 3];

        // Session 1: consume through the file store, then drop (≈ process exit).
        {
            let mut ledger =
                ConsumedLedger::with_store(q_s_cap::<Level>(), FileLedgerStore::open(path.clone()));
            assert_eq!(ledger.try_consume(&sid, &q3, &q3), Ok(()));
            assert_eq!(ledger.signatures(), 1);
        }
        assert!(
            path.exists(),
            "ledger file must exist on disk after a consume"
        );

        // Session 2 ("after a restart"): a fresh store over the same file reloads it.
        let mut restarted =
            ConsumedLedger::with_store(q_s_cap::<Level>(), FileLedgerStore::open(path.clone()));
        assert_eq!(
            restarted.signatures(),
            1,
            "counter must resume from disk, not reset"
        );
        assert_eq!(
            restarted.try_consume(&sid, &q3, &q3),
            Err(LedgerReject::Replay),
            "a persisted consumed nonce must stay consumed across a restart (rollback protection)"
        );
        // A different nonce is still admitted after the restart.
        assert_eq!(restarted.try_consume(&[0x11u8; 32], &q3, &q3), Ok(()));

        let _ = std::fs::remove_file(&path);
    }

    /// A garbage / truncated line in the ledger file (e.g. a crash mid-append) is
    /// skipped on load, not panicked on, and does not corrupt the consumed set.
    #[test]
    fn file_ledger_load_skips_garbage_lines() {
        let path = temp_path("garbage");
        let sid: Sid = [0x22u8; 32];
        {
            let mut f = File::create(&path).unwrap();
            writeln!(f, "not-a-hex-line 999").unwrap();
            writeln!(f, "{} 1", encode_hex(&sid)).unwrap();
            write!(f, "truncated-final-write-no-newline").unwrap(); // crash mid-append
        }
        let (seen, q_s) = FileLedgerStore::open(path.clone()).load();
        assert!(seen.contains(&sid), "the one valid record must load");
        assert_eq!(seen.len(), 1, "garbage lines must be skipped, not counted");
        assert_eq!(q_s, 1);
        let _ = std::fs::remove_file(&path);
    }

    /// The hex round-trip the store relies on.
    #[test]
    fn hex_round_trip() {
        let sid: Sid = core::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(3));
        assert_eq!(decode_hex32(&encode_hex(&sid)), Some(sid));
        assert_eq!(decode_hex32("tooshort"), None);
    }

    /// REAL crash durability (not a clean drop): a CHILD process consumes a nonce to the
    /// file, then `abort()`s (SIGABRT — no destructors, no clean shutdown, an actual
    /// uncontrolled termination). The PARENT then reopens the ledger and confirms the
    /// consumed nonce is still refused — i.e. the `fsync` in `record()` made it durable
    /// BEFORE the crash. FAILS if the store only survives a clean shutdown.
    #[test]
    fn file_ledger_survives_a_real_crash() {
        let sid: Sid = [0x5cu8; 32];
        let q3 = [1u32, 2, 3];

        // Child mode: env var carries the ledger path. Consume, then crash hard.
        if let Ok(p) = std::env::var("TALUS_LEDGER_CRASH_PATH") {
            let mut ledger =
                ConsumedLedger::with_store(q_s_cap::<Level>(), FileLedgerStore::open(p.into()));
            ledger.try_consume(&sid, &q3, &q3).expect("child consume");
            std::process::abort(); // SIGABRT: no Drop, no clean exit — a real crash
        }

        // Parent: spawn myself as the crashing child, then verify persistence.
        let path = temp_path("crash");
        let _ = std::fs::remove_file(&path);
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "--nocapture",
                "tests::file_ledger_survives_a_real_crash",
            ])
            .env("TALUS_LEDGER_CRASH_PATH", &path)
            .output()
            .expect("spawn crashing child");
        assert!(
            !out.status.success(),
            "child must have CRASHED (abort), not exited cleanly"
        );
        assert!(
            path.exists(),
            "the fsync'd record must be on disk after the crash"
        );

        // Reopen after the crash: the consumed nonce must still be refused.
        let mut ledger =
            ConsumedLedger::with_store(q_s_cap::<Level>(), FileLedgerStore::open(path.clone()));
        assert_eq!(
            ledger.try_consume(&sid, &q3, &q3),
            Err(LedgerReject::Replay),
            "a consumed nonce must survive a HARD CRASH (fsync durability), not just a clean restart"
        );
        let _ = std::fs::remove_file(&path);
    }
}

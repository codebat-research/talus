//! TEST-ONLY: local input validation of the online binaries.
//! (1) a signer validates its OWN selected entry (w1 opens com_w1) before consuming it;
//! (2) the coordinator validates its own export before any request and compares the collected
//!     authenticated echoes with the digest of its own entry and message before relaying them;
//! (3) `--nonce-index` names the entry in each signer's sorted directory (default 0).
//! Real `setup`, `distributed_signer` and `distributed_coordinator` processes on localhost with
//! fresh PRIVATE identity fixtures. Mechanism evidence, not an unforgeability proof.

use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use rand::rngs::OsRng;
use rand::RngCore;
use tokio::net::TcpStream;
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::TlsConnector;

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::protocol::{CoordMessage, SignedEcho, SignerMessage};
use talus_bench::tls;
use talus_core::level::MlDsa65;
use talus_core::level::PolyVecOps;
use talus_mpc::blame::{sign_echo, IdentityKeypair};
use talus_mpc::legacy_cef::preprocess::MpcPreprocessedNonce;
use talus_mpc::sign::echo_digest;
use talus_mpc::w1_commit::{commit_w1, verify_w1_opening};

type L = MlDsa65;

struct Fx {
    dir: PathBuf,
    certs: PathBuf,
    state: PathBuf,
    seeds: Vec<[u8; 32]>,
    reg: PathBuf,
    pin: String,
    files: Vec<String>, // coordinator export file names, in the signers' sorted order
    port: u16,
}

fn fixture() -> Fx {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("talus_t_{}_{nanos}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let certs = dir.join("certs");
    tls::generate_test_pki(&certs).unwrap();
    let state = dir.join("state");
    let o = Command::new(env!("CARGO_BIN_EXE_setup"))
        .args([
            "-t",
            "3",
            "-n",
            "5",
            "-o",
            state.to_str().unwrap(),
            "-s",
            "454",
            "--batch",
            "24",
            "-l",
            "65",
        ])
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let mut reg = String::new();
    let mut seeds = Vec::new();
    for id in 1..=5u32 {
        let mut s = [0u8; 32];
        OsRng.fill_bytes(&mut s);
        std::fs::write(dir.join(format!("seed_{id}.hex")), hex::encode(s)).unwrap();
        let pk = IdentityKeypair::from_seed(id, &s).public_key().public;
        reg.push_str(&format!(
            "[[identity]]\nid = {id}\ned25519 = \"{}\"\n",
            hex::encode(pk)
        ));
        seeds.push(s);
    }
    let regp = dir.join("registry.toml");
    std::fs::write(&regp, &reg).unwrap();
    let pin = hex::encode(tls::sha3_256(reg.as_bytes()));
    // the signers sort their directory by file name; use the same order
    let mut files: Vec<String> = std::fs::read_dir(state.join("coordinator_nonces"))
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.starts_with("nonce_"))
        .collect();
    files.sort();
    assert!(
        files.len() >= 4,
        "fixture needs at least 4 pooled entries, got {}",
        files.len()
    );
    let port = 41_000 + (std::process::id() % 2_000) as u16; // below the Windows dynamic exclusions
    Fx {
        dir,
        certs,
        state,
        seeds,
        reg: regp,
        pin,
        files,
        port,
    }
}

fn next_port(fx: &mut Fx) -> u16 {
    fx.port += 1;
    fx.port
}

fn load(p: &Path) -> MpcPreprocessedNonce<L> {
    bincode::deserialize(&std::fs::read(p).unwrap()).unwrap()
}
fn store(p: &Path, n: &MpcPreprocessedNonce<L>) {
    std::fs::write(p, bincode::serialize(n).unwrap()).unwrap();
}
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        std::fs::copy(e.path(), to.join(e.file_name())).unwrap();
    }
}

fn signer(fx: &Fx, id: u32, port: u16, nonces: &Path, ledger: &Path) -> Child {
    let mut c = Command::new(env!("CARGO_BIN_EXE_distributed_signer"))
        .args([
            "--state",
            fx.state.join(format!("signer_{id}.bin")).to_str().unwrap(),
            "--nonces",
            nonces.to_str().unwrap(),
            "--listen",
            &format!("127.0.0.1:{port}"),
            "--certs",
            fx.certs.to_str().unwrap(),
            "--ledger",
            ledger.to_str().unwrap(),
            "--identity-seed",
            fx.dir.join(format!("seed_{id}.hex")).to_str().unwrap(),
            "--registry",
            fx.reg.to_str().unwrap(),
            "--registry-sha3",
            &fx.pin,
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let out = c.stdout.take().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for l in BufReader::new(out).lines().map_while(Result::ok) {
            let _ = tx.send(l);
        }
    });
    loop {
        match rx.recv_timeout(Duration::from_secs(180)) {
            Ok(l) if l.contains("Listening") => break,
            Ok(_) => continue,
            Err(_) => {
                let mut e = String::new();
                c.stderr.take().unwrap().read_to_string(&mut e).unwrap();
                panic!("signer {id} did not start: {e}");
            }
        }
    }
    c
}

fn finish(mut c: Child) -> bool {
    let deadline = Instant::now() + Duration::from_secs(60);
    loop {
        if let Some(s) = c.try_wait().unwrap() {
            return s.success();
        }
        if Instant::now() > deadline {
            let _ = c.kill();
            return false;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

fn coordinator(fx: &Fx, ports: &[u16], nonce_file: &Path, index: u32) -> (bool, String) {
    let signers: Vec<String> = ports.iter().map(|p| format!("127.0.0.1:{p}")).collect();
    let o = Command::new(env!("CARGO_BIN_EXE_distributed_coordinator"))
        .args([
            "--state",
            fx.state.join("coordinator.bin").to_str().unwrap(),
            "--nonce",
            nonce_file.to_str().unwrap(),
            "--nonce-index",
            &index.to_string(),
            "--signers",
            &signers.join(","),
            "--certs",
            fx.certs.to_str().unwrap(),
            "--registry",
            fx.reg.to_str().unwrap(),
            "--registry-sha3",
            &fx.pin,
            "--message",
            "input-guard-test",
        ])
        .output()
        .unwrap();
    let txt = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (
        o.status.success() && txt.contains("Signature verified: yes"),
        txt,
    )
}

fn ledger_lines(p: &Path) -> usize {
    std::fs::read_to_string(p)
        .map(|s| s.lines().filter(|l| !l.trim().is_empty()).count())
        .unwrap_or(0)
}

/// Run one round with three real signers (own export dirs, given ledgers) and the real coordinator.
fn round(fx: &mut Fx, coord_file: &Path, index: u32, ledgers: &[PathBuf]) -> (bool, String) {
    let mut kids = Vec::new();
    let mut ports = Vec::new();
    for id in 1..=3u32 {
        let p = next_port(fx);
        let dir = fx.state.join(format!("signer_{id}_nonces"));
        kids.push(signer(fx, id, p, &dir, &ledgers[id as usize - 1]));
        ports.push(p);
    }
    let r = coordinator(fx, &ports, coord_file, index);
    for k in kids {
        let _ = finish(k);
    }
    r
}

/// Fake coordinator: Hello/Ready, SignRequest, then whatever `script` does; finally Done and
/// drain the FULL stream until terminal closure, returning every message received.
fn drive<F>(fx: &Fx, port: u16, index: u32, script: F) -> Vec<SignerMessage>
where
    F: FnOnce(&SignerMessage) -> Option<CoordMessage>,
{
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(async {
        let cfg = tls::client_config(&fx.certs).unwrap();
        let tcp = TcpStream::connect(("127.0.0.1", port)).await.unwrap();
        let name = ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).unwrap();
        let mut s = TlsConnector::from(cfg).connect(name, tcp).await.unwrap();
        send_msg(
            &mut s,
            &CoordMessage::Hello {
                challenge: [7u8; 32],
            },
        )
        .await
        .unwrap();
        let mut got = Vec::new();
        got.push(recv_msg::<_, SignerMessage>(&mut s).await.unwrap()); // Ready
        send_msg(
            &mut s,
            &CoordMessage::SignRequest {
                nonce_index: index,
                quorum: vec![1, 2, 3],
                message: b"input-guard-test".to_vec(),
            },
        )
        .await
        .unwrap();
        let first = recv_msg::<_, SignerMessage>(&mut s).await.unwrap();
        let follow = script(&first);
        got.push(first);
        if let Some(m) = follow {
            send_msg(&mut s, &m).await.unwrap();
            got.push(recv_msg::<_, SignerMessage>(&mut s).await.unwrap());
        }
        send_msg(&mut s, &CoordMessage::Done).await.unwrap();
        // drain through terminal closure: nothing else may arrive
        while let Ok(m) = tokio::time::timeout(
            Duration::from_secs(30),
            recv_msg::<_, SignerMessage>(&mut s),
        )
        .await
        .expect("signer did not close the stream")
        {
            got.push(m);
        }
        got
    })
}

fn no_response(msgs: &[SignerMessage]) -> bool {
    !msgs
        .iter()
        .any(|m| matches!(m, SignerMessage::SignResponse { .. }))
}

#[test]
fn local_input_guards() {
    let mut fx = fixture();
    let cdir = fx.state.join("coordinator_nonces");
    let led = |fx: &Fx, tag: &str| -> Vec<PathBuf> {
        (1..=3)
            .map(|i| fx.dir.join(format!("ledger_{tag}_{i}.log")))
            .collect()
    };

    // A. legal signature, entry 0 (default index).
    let la = led(&fx, "main");
    let f0 = cdir.join(&fx.files[0]);
    let (ok, t) = round(&mut fx, &f0, 0, &la);
    assert!(ok, "honest index-0 signature: {t}");
    assert!(la.iter().all(|l| ledger_lines(l) == 1));
    println!("[PASS] honest signature at --nonce-index 0 (private identities)");

    // B. index 1 with the matching second entry signs once; repeating it is refused by the
    //    persistent ledger (restarted signers, same ledger files).
    let f1 = cdir.join(&fx.files[1]);
    let (ok, t) = round(&mut fx, &f1, 1, &la);
    assert!(ok, "index-1 signature: {t}");
    assert!(la.iter().all(|l| ledger_lines(l) == 2));
    let (ok, t) = round(&mut fx, &f1, 1, &la);
    assert!(
        !ok && t.contains("nonce already consumed"),
        "repeat of index 1 must be refused: {t}"
    );
    assert!(
        la.iter().all(|l| ledger_lines(l) == 2),
        "a refused replay consumes nothing"
    );
    println!("[PASS] --nonce-index 1 signs once; the repeat is refused by the persistent ledger");

    // C. coordinator and signers select DIFFERENT valid entries (coordinator file 2, index 3):
    //    the coordinator's digest comparison stops before EchoSet; signers consumed entry 3
    //    (post-consumption abort leaves it consumed) and released nothing.
    let lc = led(&fx, "mismatch");
    let f2 = cdir.join(&fx.files[2]);
    let (ok, t) = round(&mut fx, &f2, 3, &lc);
    assert!(
        !ok && t.contains("does not match the coordinator's own entry"),
        "{t}"
    );
    assert!(
        !t.contains("Signature verified"),
        "no signature on mismatch: {t}"
    );
    assert!(
        lc.iter().all(|l| ledger_lines(l) == 1),
        "entry consumed before the coordinator check"
    );
    println!("[PASS] coordinator/signers different valid entries: rejected before EchoSet (entry stays consumed)");

    // D. coordinator export with a broken commitment opening: refused before any request.
    let bad = fx.dir.join("bad_coord_nonce.bin");
    let mut n = load(&cdir.join(&fx.files[0]));
    n.w1_opening[0] ^= 1;
    store(&bad, &n);
    let (ok, t) = coordinator(&fx, &[1], &bad, 0);
    assert!(
        !ok && t.contains("does not open the entry commitment"),
        "{t}"
    );
    println!("[PASS] coordinator refuses its own broken export before connecting");

    // E. a signer's OWN record altered (w1 of another entry / opening / commitment): Abort before
    //    Echo, ledger untouched, nothing else until closure.
    let sdir = fx.state.join("signer_2_nonces");
    let files = fx.files.clone();
    let other = load(&sdir.join(&files[1]));
    let labels = [
        "w1 swapped from another entry",
        "opening flipped",
        "commitment flipped",
        "non-canonical alias of w1, commitment and opening kept",
    ];
    for (k, label) in labels.iter().enumerate() {
        let tdir = fx.dir.join(format!("tamper_{k}"));
        copy_dir(&sdir, &tdir);
        let p = tdir.join(&files[0]);
        let mut n = load(&p);
        match k {
            0 => n.w1 = other.w1.clone(),
            1 => n.w1_opening[5] ^= 0x80,
            2 => n.com_w1[9] ^= 0x01,
            _ => {
                // c_i' = c_i + (c_{i+1} << 4), c_{i+1}' = 0 packs to the same bytes at ML-DSA-65
                let p0 = n.w1.poly_mut(0);
                let i = (0..255)
                    .find(|&i| p0.coeffs[i + 1] != 0)
                    .expect("a nonzero coefficient");
                p0.coeffs[i] += p0.coeffs[i + 1] << 4;
                p0.coeffs[i + 1] = 0;
                assert_eq!(
                    commit_w1::<L>(&n.w1, &n.w1_opening),
                    n.com_w1,
                    "alias keeps the stored commitment"
                );
            }
        }
        store(&p, &n);
        let ledger = fx.dir.join(format!("ledger_tamper_{k}.log"));
        let port = next_port(&mut fx);
        let c = signer(&fx, 2, port, &tdir, &ledger);
        let msgs = drive(&fx, port, 0, |_| None);
        assert!(
            matches!(&msgs[1], SignerMessage::Abort { reason, .. } if reason.contains("does not open")),
            "{label}: {msgs:?}"
        );
        assert_eq!(
            msgs.len(),
            2,
            "{label}: only Ready and Abort, then closure: {msgs:?}"
        );
        assert!(no_response(&msgs));
        assert!(finish(c), "{label}: signer exits cleanly");
        assert_eq!(
            ledger_lines(&ledger),
            0,
            "{label}: rejected BEFORE consumption"
        );
        println!("[PASS] signer own record altered ({label}): Abort before Echo, not consumed, drained to closure");
    }

    // F. signer-side exact-S guard unchanged: missing / duplicate / outsider echo sets are refused
    //    (post-consumption: the entry stays consumed), drained to closure.
    let d0 = {
        let e = load(&sdir.join(&fx.files[0]));
        assert!(verify_w1_opening::<L>(&e.w1, &e.w1_opening, &e.com_w1));
        echo_digest::<L>(&e.w1, &e.com_w1, b"input-guard-test")
    };
    let seeds = fx.seeds.clone();
    let kp = |id: u32| IdentityKeypair::from_seed(id, &seeds[id as usize - 1]);
    let se = |id: u32| SignedEcho {
        party_id: id,
        digest: d0,
        signature: sign_echo(&kp(id), &d0),
    };
    // the outsider's echo is validly signed under the private registry but is not in S's
    // registry, so the signature check fires first; both guards stay as they were.
    let sets: Vec<(&str, Vec<SignedEcho>, &str)> = vec![
        (
            "missing member 3",
            vec![se(1), se(2)],
            "not exactly the bound quorum",
        ),
        (
            "duplicate member 1",
            vec![se(1), se(1), se(2), se(3)],
            "not exactly the bound quorum",
        ),
        (
            "outsider 4 instead of 3",
            vec![se(1), se(2), se(4)],
            "failed signature check",
        ),
    ];
    for (label, set, want) in sets {
        let ledger = fx.dir.join(format!("ledger_echo_{}.log", label.len()));
        let port = next_port(&mut fx);
        let c = signer(&fx, 2, port, &sdir, &ledger);
        let set2 = set.clone();
        let msgs = drive(&fx, port, 0, move |m| match m {
            SignerMessage::Echo { .. } => Some(CoordMessage::EchoSet { echoes: set2 }),
            _ => None,
        });
        assert!(
            matches!(&msgs[1], SignerMessage::Echo { .. }),
            "{label}: {msgs:?}"
        );
        assert!(
            matches!(&msgs[2], SignerMessage::Abort { reason, .. } if reason.contains(want)),
            "{label}: {msgs:?}"
        );
        assert_eq!(
            msgs.len(),
            3,
            "{label}: nothing after the Abort until closure: {msgs:?}"
        );
        assert!(no_response(&msgs));
        assert!(finish(c));
        assert_eq!(
            ledger_lines(&ledger),
            1,
            "{label}: consumed before the echo round, stays consumed"
        );
        println!("[PASS] signer exact-S guard unchanged ({label}); entry stays consumed");
    }

    // G. overhead of the added local checks and wire size of the request.
    let e = load(&cdir.join(&fx.files[0]));
    let t0 = Instant::now();
    for _ in 0..1000 {
        assert!(verify_w1_opening::<L>(&e.w1, &e.w1_opening, &e.com_w1));
    }
    let v = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    for _ in 0..1000 {
        std::hint::black_box(echo_digest::<L>(&e.w1, &e.com_w1, b"input-guard-test"));
    }
    let d = t0.elapsed().as_secs_f64() * 1e3;
    let r0 = bincode::serialize(&CoordMessage::SignRequest {
        nonce_index: 0,
        quorum: vec![1, 2, 3],
        message: b"input-guard-test".to_vec(),
    })
    .unwrap()
    .len();
    let r1 = bincode::serialize(&CoordMessage::SignRequest {
        nonce_index: 1,
        quorum: vec![1, 2, 3],
        message: b"input-guard-test".to_vec(),
    })
    .unwrap()
    .len();
    assert_eq!(r0, r1, "index does not change the request size");
    println!("COST verify_w1_opening {:.4} ms/call, echo_digest {:.4} ms/call (1000 calls each); SignRequest {r0} bytes at index 0 and 1; no new frame or round", v / 1000.0, d / 1000.0);
    let _ = std::fs::remove_dir_all(&fx.dir);
}

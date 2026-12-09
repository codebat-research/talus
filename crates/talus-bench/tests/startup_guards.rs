//! TEST-ONLY: the two amended startup guards.
//! (1) `distributed_setup --id 0 / --id n+1` -> clean error, no panic, before listening.
//! (2) the coordinator's authenticated Ready roster must be EXACTLY the bound quorum S:
//!     a duplicate member, a PRIVATE-valid non-member and a missing member are refused
//!     BEFORE any SignRequest (no signer ledger is written).

mod common;

use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use rand::rngs::OsRng;
use rand::RngCore;
use talus_bench::tls;
use talus_mpc::blame::IdentityKeypair;

#[test]
fn setup_id_range() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("talus_tid_{}_{nanos}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let mut t = String::from("[committee]\nparties = 5\nthreshold = 3\nlevel = \"ML-DSA-44\"\n");
    for i in 1..=5 {
        t.push_str(&format!(
            "[[peers]]\nid = {i}\naddr = \"127.0.0.1:{}\"\n",
            45_500 + i
        ));
    }
    t.push_str(&format!(
        "[tls]\ncerts_dir = '{}'\n",
        root.to_str().unwrap()
    ));
    let cfg = root.join("talus.toml");
    std::fs::write(&cfg, t).unwrap();
    for bad in ["0", "6"] {
        let o = Command::new(env!("CARGO_BIN_EXE_distributed_setup"))
            .args([
                "--config",
                cfg.to_str().unwrap(),
                "--id",
                bad,
                "--test-identities",
            ])
            .output()
            .unwrap();
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(!o.status.success(), "--id {bad} must fail");
        assert!(
            e.contains("out of range 1..=5") && !e.contains("panicked"),
            "--id {bad}: {e}"
        );
        println!("[PASS] distributed_setup --id {bad}: clean error, no panic");
    }
    let _ = std::fs::remove_dir_all(&root);
}

struct Fx {
    dir: PathBuf,
    certs: PathBuf,
    state: PathBuf,
    reg: PathBuf,
    pin: String,
}

fn fixture() -> Fx {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("talus_tro_{}_{nanos}", std::process::id()));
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
            "440",
            "--batch",
            "16",
            "-l",
            "65",
        ])
        .output()
        .unwrap();
    assert!(o.status.success());
    std::fs::create_dir_all(dir.join("empty_nonces")).unwrap();
    let mut reg = String::new();
    for id in 1..=5u32 {
        let mut s = [0u8; 32];
        OsRng.fill_bytes(&mut s);
        std::fs::write(dir.join(format!("seed_{id}.hex")), hex::encode(s)).unwrap();
        let pk = IdentityKeypair::from_seed(id, &s).public_key().public;
        reg.push_str(&format!(
            "[[identity]]\nid = {id}\ned25519 = \"{}\"\n",
            hex::encode(pk)
        ));
    }
    let regp = dir.join("registry.toml");
    std::fs::write(&regp, &reg).unwrap();
    let pin = hex::encode(tls::sha3_256(reg.as_bytes()));
    Fx {
        dir,
        certs,
        state,
        reg: regp,
        pin,
    }
}

fn signer(fx: &Fx, id: u32, port: u16) -> (Child, PathBuf) {
    let ledger = fx.dir.join(format!("ledger_{id}_{port}.log"));
    let nonces = if id <= 3 {
        fx.state.join(format!("signer_{id}_nonces"))
    } else {
        fx.dir.join("empty_nonces")
    };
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
        match rx.recv_timeout(Duration::from_secs(120)) {
            Ok(l) if l.contains("Listening") => break,
            Ok(_) => continue,
            Err(_) => {
                let mut e = String::new();
                c.stderr.take().unwrap().read_to_string(&mut e).unwrap();
                panic!("signer {id} did not start: {e}");
            }
        }
    }
    (c, ledger)
}

fn ledger_untouched(p: &Path) -> bool {
    std::fs::metadata(p).map(|m| m.len() == 0).unwrap_or(true)
}

#[test]
fn coordinator_ready_roster() {
    let fx = fixture();
    let base: u16 = common::free_port_base(46_000, 61_000, 23);
    let cases: Vec<(&str, Vec<u32>)> = vec![
        (
            "duplicate member (two signer-1 processes) + 2",
            vec![1, 1, 2],
        ),
        ("private-valid non-member 4 instead of 3", vec![1, 2, 4]),
        ("missing member 3", vec![1, 2]),
    ];
    for (k, (label, ids)) in cases.into_iter().enumerate() {
        let mut kids = Vec::new();
        let mut ports = Vec::new();
        for (j, id) in ids.iter().enumerate() {
            let port = base + 10 * k as u16 + j as u16;
            kids.push(signer(&fx, *id, port));
            ports.push(port);
        }
        let signers: Vec<String> = ports.iter().map(|p| format!("127.0.0.1:{p}")).collect();
        let o = Command::new(env!("CARGO_BIN_EXE_distributed_coordinator"))
            .args([
                "--state",
                fx.state.join("coordinator.bin").to_str().unwrap(),
                "--nonce",
                fx.state
                    .join("coordinator_nonces")
                    .join("nonce_0.bin")
                    .to_str()
                    .unwrap(),
                "--signers",
                &signers.join(","),
                "--certs",
                fx.certs.to_str().unwrap(),
                "--registry",
                fx.reg.to_str().unwrap(),
                "--registry-sha3",
                &fx.pin,
            ])
            .output()
            .unwrap();
        let e = String::from_utf8_lossy(&o.stderr);
        let so = String::from_utf8_lossy(&o.stdout);
        assert!(
            !o.status.success() && e.contains("not exactly the bound quorum"),
            "{label}: {so} {e}"
        );
        assert!(
            !so.contains("Signing once"),
            "{label}: no request phase reached"
        );
        for (mut c, ledger) in kids {
            let _ = c.wait();
            assert!(
                ledger_untouched(&ledger),
                "{label}: a signer ledger was written"
            );
        }
        println!("[PASS] coordinator refused roster: {label}; no SignRequest, no ledger written");
    }
    let _ = std::fs::remove_dir_all(&fx.dir);
}

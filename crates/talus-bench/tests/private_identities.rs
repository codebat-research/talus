//! TEST-ONLY: PRIVATE identity inputs of the online binaries and the
//! BOUND offline mesh, with fresh per-run PRIVATE fixtures (OsRng Ed25519 seeds; per-party TLS
//! leaves from one test CA). Real `setup`, `distributed_signer`, `distributed_coordinator` and
//! `distributed_setup` processes on localhost. Mechanism evidence, not an unforgeability proof.

mod common;

use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use rand::rngs::OsRng;
use rand::RngCore;
use rcgen::{
    BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, KeyPair,
    KeyUsagePurpose,
};
use tokio::net::TcpStream;
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::TlsConnector;

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::party_auth;
use talus_bench::protocol::{CoordMessage, SignedEcho, SignerMessage};
use talus_bench::tls;
use talus_mpc::blame::{sign_echo, verify_identity, IdentityKeypair};

const N: u32 = 5;

struct Fx {
    dir: PathBuf,
    certs: PathBuf,
    state: PathBuf,
    seeds: Vec<[u8; 32]>, // index 0 = party 1
    reg: PathBuf,
    pin: String,
    port_base: u16,
}

fn write_registry(path: &Path, entries: &[(u32, [u8; 32])]) -> String {
    let mut t = String::new();
    for (id, pk) in entries {
        t.push_str(&format!(
            "[[identity]]\nid = {id}\ned25519 = \"{}\"\n",
            hex::encode(pk)
        ));
    }
    std::fs::write(path, &t).unwrap();
    hex::encode(tls::sha3_256(t.as_bytes()))
}

fn pk_of(id: u32, seed: &[u8; 32]) -> [u8; 32] {
    IdentityKeypair::from_seed(id, seed).public_key().public
}

fn fixture() -> Fx {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("talus_tit_{}_{nanos}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let certs = dir.join("certs");
    tls::generate_test_pki(&certs).unwrap(); // online TLS stays the existing (shared) PKI
    let state = dir.join("state");
    let out = Command::new(env!("CARGO_BIN_EXE_setup"))
        .args([
            "-t",
            "3",
            "-n",
            "5",
            "-o",
            state.to_str().unwrap(),
            "-s",
            "439",
            "--batch",
            "16",
            "-l",
            "65",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "setup: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut seeds = Vec::new();
    for id in 1..=N {
        let mut s = [0u8; 32];
        OsRng.fill_bytes(&mut s);
        std::fs::write(
            dir.join(format!("seed_{id}.hex")),
            format!("{}\n", hex::encode(s)),
        )
        .unwrap();
        seeds.push(s);
    }
    let entries: Vec<(u32, [u8; 32])> = (1..=N)
        .map(|id| (id, pk_of(id, &seeds[id as usize - 1])))
        .collect();
    let reg = dir.join("registry.toml");
    let pin = write_registry(&reg, &entries);
    let port_base: u16 = common::free_port_base(33_000, 53_000, 64);
    Fx {
        dir,
        certs,
        state,
        seeds,
        reg,
        pin,
        port_base,
    }
}

fn signer_cmd(fx: &Fx, id: u32, port: u16, extra: &[String]) -> Command {
    let ledger = fx.dir.join(format!("ledger_{id}_{port}.log"));
    let _ = std::fs::remove_file(&ledger);
    let mut c = Command::new(env!("CARGO_BIN_EXE_distributed_signer"));
    c.args([
        "--state",
        fx.state.join(format!("signer_{id}.bin")).to_str().unwrap(),
        "--nonces",
        fx.state
            .join(format!("signer_{id}_nonces"))
            .to_str()
            .unwrap(),
        "--listen",
        &format!("127.0.0.1:{port}"),
        "--certs",
        fx.certs.to_str().unwrap(),
        "--ledger",
        ledger.to_str().unwrap(),
    ]);
    c.args(extra);
    c.stdout(Stdio::piped()).stderr(Stdio::piped());
    c
}

fn private_args(fx: &Fx, seed_id: u32, reg: &Path, pin: &str) -> Vec<String> {
    vec![
        "--identity-seed".into(),
        fx.dir
            .join(format!("seed_{seed_id}.hex"))
            .to_str()
            .unwrap()
            .into(),
        "--registry".into(),
        reg.to_str().unwrap().into(),
        "--registry-sha3".into(),
        pin.into(),
    ]
}

/// Spawn; wait for "Listening" (Ok(child, stderr-reader)) or exit (Err(stdout+stderr)).
fn start(mut c: Command) -> Result<Child, String> {
    let mut child = c.spawn().unwrap();
    let out = child.stdout.take().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for l in BufReader::new(out).lines().map_while(Result::ok) {
            let _ = tx.send(l);
        }
    });
    let mut seen = String::new();
    loop {
        match rx.recv_timeout(Duration::from_secs(120)) {
            Ok(l) if l.contains("Listening") => return Ok(child),
            Ok(l) => {
                seen.push_str(&l);
                seen.push('\n');
            }
            Err(_) => {
                let st = child.wait().unwrap();
                let mut e = String::new();
                child.stderr.take().unwrap().read_to_string(&mut e).unwrap();
                assert!(!st.success(), "a refused process must exit non-zero");
                return Err(format!("{seen}{e}"));
            }
        }
    }
}

fn stderr_of(mut child: Child) -> (bool, String) {
    let st = child.wait().unwrap();
    let mut e = String::new();
    if let Some(mut s) = child.stderr.take() {
        let _ = s.read_to_string(&mut e);
    }
    (st.success(), e)
}

fn coordinator(fx: &Fx, ports: &[u16], extra: &[String]) -> std::process::Output {
    let signers: Vec<String> = ports.iter().map(|p| format!("127.0.0.1:{p}")).collect();
    Command::new(env!("CARGO_BIN_EXE_distributed_coordinator"))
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
            "--message",
            "private identities test",
            "--certs",
            fx.certs.to_str().unwrap(),
        ])
        .args(extra)
        .output()
        .unwrap()
}

fn refuse(label: &str, r: Result<Child, String>, pat: &str) {
    match r {
        Ok(mut c) => {
            let _ = c.kill();
            panic!("{label}: expected refusal, process is listening");
        }
        Err(e) => {
            assert!(e.contains(pat), "{label}: expected '{pat}' in: {e}");
            println!("[PASS] refused: {label}");
        }
    }
}

#[test]
fn online_private_identities() {
    let fx = fixture();
    let reg_args = |reg: &Path, pin: &str| {
        vec![
            "--registry".to_string(),
            reg.to_str().unwrap().into(),
            "--registry-sha3".into(),
            pin.into(),
        ]
    };

    // 1. honest signature with PRIVATE identities (3 signers + coordinator).
    let ports: Vec<u16> = (1..=3).map(|i| fx.port_base + i).collect();
    let mut kids = Vec::new();
    for id in 1..=3u32 {
        let c = signer_cmd(
            &fx,
            id,
            ports[id as usize - 1],
            &private_args(&fx, id, &fx.reg, &fx.pin),
        );
        kids.push(start(c).expect("private signer starts"));
    }
    let co = coordinator(&fx, &ports, &reg_args(&fx.reg, &fx.pin));
    let co_out = String::from_utf8_lossy(&co.stdout).to_string();
    let co_err = String::from_utf8_lossy(&co.stderr).to_string();
    let mut all_err = co_err.clone();
    for k in kids {
        let (ok, e) = stderr_of(k);
        assert!(ok);
        all_err.push_str(&e);
    }
    assert!(
        co.status.success() && co_out.contains("Signature verified: yes"),
        "honest private run: {co_out} {co_err}"
    );
    assert!(
        !all_err.contains("WARNING"),
        "no TEST-ONLY warning in private mode"
    );
    for s in &fx.seeds {
        assert!(
            !co_out.contains(&hex::encode(s)) && !all_err.contains(&hex::encode(s)),
            "a seed appeared in output"
        );
    }
    for l in co_out
        .lines()
        .filter(|l| l.contains("round-trips") || l.contains("verified"))
    {
        println!("private honest: {}", l.trim());
    }
    println!(
        "[PASS] honest PRIVATE-identity signature verifies; no warning; no seed in any output"
    );

    // 2. signer refusals (each before listening).
    let p = fx.port_base + 20;
    refuse(
        "signer without identity inputs",
        start(signer_cmd(&fx, 1, p, &[])),
        "identity inputs missing",
    );
    refuse(
        "signer 1 with party 2's seed",
        start(signer_cmd(
            &fx,
            1,
            p + 1,
            &private_args(&fx, 2, &fx.reg, &fx.pin),
        )),
        "does not match the registry entry",
    );
    let wrong_pin = hex::encode([7u8; 32]);
    refuse(
        "signer with a wrong pinned registry digest",
        start(signer_cmd(
            &fx,
            1,
            p + 2,
            &private_args(&fx, 1, &fx.reg, &wrong_pin),
        )),
        "does not match the pinned",
    );
    let pks: Vec<[u8; 32]> = (1..=N)
        .map(|id| pk_of(id, &fx.seeds[id as usize - 1]))
        .collect();
    let r_dupid = fx.dir.join("reg_dupid.toml");
    let pin_dupid = write_registry(
        &r_dupid,
        &[(1, pks[0]), (2, pks[1]), (2, pks[2]), (3, pks[2])],
    );
    refuse(
        "registry with a duplicate id",
        start(signer_cmd(
            &fx,
            1,
            p + 3,
            &private_args(&fx, 1, &r_dupid, &pin_dupid),
        )),
        "duplicate",
    );
    let r_dupkey = fx.dir.join("reg_dupkey.toml");
    let pin_dupkey = write_registry(&r_dupkey, &[(1, pks[0]), (2, pks[1]), (3, pks[1])]);
    refuse(
        "registry with a duplicate key",
        start(signer_cmd(
            &fx,
            1,
            p + 4,
            &private_args(&fx, 1, &r_dupkey, &pin_dupkey),
        )),
        "duplicate identity key",
    );
    let r_id0 = fx.dir.join("reg_id0.toml");
    let pin_id0 = write_registry(
        &r_id0,
        &[(0, pks[4]), (1, pks[0]), (2, pks[1]), (3, pks[2])],
    );
    refuse(
        "registry with id 0",
        start(signer_cmd(
            &fx,
            1,
            p + 5,
            &private_args(&fx, 1, &r_id0, &pin_id0),
        )),
        "id 0",
    );
    let r_miss = fx.dir.join("reg_missing3.toml");
    let pin_miss = write_registry(
        &r_miss,
        &[(1, pks[0]), (2, pks[1]), (4, pks[3]), (5, pks[4])],
    );
    refuse(
        "registry lacking party 3 of the bound quorum",
        start(signer_cmd(
            &fx,
            1,
            p + 6,
            &private_args(&fx, 1, &r_miss, &pin_miss),
        )),
        "does not cover a bound quorum",
    );
    let mut both = private_args(&fx, 1, &fx.reg, &fx.pin);
    both.push("--test-identities".into());
    refuse(
        "--test-identities together with private inputs",
        start(signer_cmd(&fx, 1, p + 7, &both)),
        "conflicts",
    );
    std::fs::write(fx.dir.join("seed_bad.hex"), "abcd").unwrap();
    let bad = vec![
        "--identity-seed".to_string(),
        fx.dir.join("seed_bad.hex").to_str().unwrap().into(),
        "--registry".into(),
        fx.reg.to_str().unwrap().into(),
        "--registry-sha3".into(),
        fx.pin.clone(),
    ];
    refuse(
        "malformed seed file",
        start(signer_cmd(&fx, 1, p + 8, &bad)),
        "expected 32 raw bytes or 64 hex",
    );

    // 3. coordinator refusals (before connecting).
    for (label, args, pat) in [
        (
            "coordinator without identity inputs",
            vec![],
            "identity inputs missing",
        ),
        (
            "coordinator with a wrong pinned digest",
            reg_args(&fx.reg, &wrong_pin),
            "does not match the pinned",
        ),
        (
            "coordinator registry lacking party 3 (roster 1..=5)",
            reg_args(&r_miss, &pin_miss),
            "does not cover every party",
        ),
    ] {
        let o = coordinator(&fx, &[p + 30, p + 31, p + 32], &args);
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(!o.status.success() && e.contains(pat), "{label}: {e}");
        println!("[PASS] refused: {label}");
    }

    // 4. outsider / harness-key forged echoes against PRIVATE signers (malicious test coordinator).
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    rt.block_on(async {
        let ports: Vec<u16> = (1..=3).map(|i| fx.port_base + 40 + i).collect();
        let mut kids = Vec::new();
        let mut conns = Vec::new();
        let reg_all = {
            let r = party_auth::LoadedRegistry::load(&fx.reg, &tls::parse_hex32(&fx.pin).unwrap())
                .unwrap();
            r.registry_for(&[1, 2, 3, 4, 5]).unwrap()
        };
        let harness_reg = party_auth::harness_registry(5);
        for id in 1..=3u32 {
            kids.push(
                start(signer_cmd(
                    &fx,
                    id,
                    ports[id as usize - 1],
                    &private_args(&fx, id, &fx.reg, &fx.pin),
                ))
                .unwrap(),
            );
            let cfg = tls::client_config(&fx.certs).unwrap();
            let tcp = TcpStream::connect(("127.0.0.1", ports[id as usize - 1]))
                .await
                .unwrap();
            let name = ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).unwrap();
            let mut s = TlsConnector::from(cfg).connect(name, tcp).await.unwrap();
            let ch = [id as u8; 32];
            send_msg(&mut s, &CoordMessage::Hello { challenge: ch })
                .await
                .unwrap();
            match recv_msg::<_, SignerMessage>(&mut s).await.unwrap() {
                SignerMessage::Ready { party_id, proof } => {
                    assert!(
                        verify_identity(&reg_all, party_id, &ch, &proof),
                        "private proof verifies under the private registry"
                    );
                    assert!(
                        !verify_identity(&harness_reg, party_id, &ch, &proof),
                        "and NOT under the public harness registry"
                    );
                }
                m => panic!("{m:?}"),
            }
            conns.push(s);
        }
        let mut echoes: Vec<SignedEcho> = Vec::new();
        for s in conns.iter_mut() {
            send_msg(
                s,
                &CoordMessage::SignRequest {
                    nonce_index: 0,
                    quorum: vec![1, 2, 3],
                    message: b"private identities test".to_vec(),
                },
            )
            .await
            .unwrap();
            match recv_msg::<_, SignerMessage>(s).await.unwrap() {
                SignerMessage::Echo { echo } => echoes.push(echo),
                m => panic!("{m:?}"),
            }
        }
        let d = echoes[0].digest;
        let harness2 = SignedEcho {
            party_id: 2,
            digest: d,
            signature: sign_echo(&party_auth::harness_identity(2), &d),
        };
        let mut rs = [0u8; 32];
        OsRng.fill_bytes(&mut rs);
        let rogue2 = SignedEcho {
            party_id: 2,
            digest: d,
            signature: sign_echo(&IdentityKeypair::from_seed(2, &rs), &d),
        };
        let cases = [
            (
                0usize,
                vec![echoes[0].clone(), harness2, echoes[2].clone()],
                "public-harness key for party 2",
            ),
            (
                1usize,
                vec![echoes[0].clone(), rogue2, echoes[2].clone()],
                "fresh unregistered key for party 2",
            ),
        ];
        for (i, set, label) in cases {
            send_msg(&mut conns[i], &CoordMessage::EchoSet { echoes: set })
                .await
                .unwrap();
            match recv_msg::<_, SignerMessage>(&mut conns[i]).await.unwrap() {
                SignerMessage::Abort { reason, .. } => {
                    assert!(
                        reason.contains("failed signature check"),
                        "{label}: {reason}"
                    );
                    println!(
                        "[PASS] forged echo rejected by private signer {}: {label}",
                        i + 1
                    );
                }
                m => panic!("{label}: {m:?}"),
            }
        }
        send_msg(
            &mut conns[2],
            &CoordMessage::EchoSet {
                echoes: echoes.clone(),
            },
        )
        .await
        .unwrap();
        match recv_msg::<_, SignerMessage>(&mut conns[2]).await.unwrap() {
            SignerMessage::SignResponse { .. } => {
                println!("[PASS] genuine private echo set admitted by signer 3")
            }
            m => panic!("{m:?}"),
        }
        for s in conns.iter_mut() {
            send_msg(s, &CoordMessage::Done).await.unwrap();
        }
        for k in kids {
            assert!(stderr_of(k).0);
        }
    });

    // 5. explicit TEST mode still runs, with a prominent warning.
    let ports: Vec<u16> = (1..=3).map(|i| fx.port_base + 60 + i).collect();
    let mut kids = Vec::new();
    for id in 1..=3u32 {
        kids.push(
            start(signer_cmd(
                &fx,
                id,
                ports[id as usize - 1],
                &["--test-identities".to_string()],
            ))
            .unwrap(),
        );
    }
    let co = coordinator(&fx, &ports, &["--test-identities".to_string()]);
    let mut warn = String::from_utf8_lossy(&co.stderr).to_string();
    for k in kids {
        warn.push_str(&stderr_of(k).1);
    }
    assert!(String::from_utf8_lossy(&co.stdout).contains("Signature verified: yes"));
    assert!(
        warn.matches("WARNING: TEST-ONLY identities").count() >= 4,
        "every TEST-mode process warns"
    );
    println!(
        "[PASS] explicit --test-identities runs and every process prints the TEST-ONLY warning"
    );
    let _ = std::fs::remove_dir_all(&fx.dir);
}

// ---------------------------------------------------------------- BOUND offline mesh (processes)

fn ca_and_leaves(root: &Path, n: u32) -> Vec<(PathBuf, [u8; 32], [u8; 32])> {
    let ca_key = KeyPair::generate().unwrap();
    let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
    p.distinguished_name
        .push(DnType::CommonName, "TALUS TEST CA");
    p.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    p.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca = p.self_signed(&ca_key).unwrap();
    let mut out = Vec::new();
    for id in 1..=n {
        let key = KeyPair::generate().unwrap();
        let mut lp = CertificateParams::new(vec![tls::SIGNER_SERVER_NAME.to_string()]).unwrap();
        lp.distinguished_name
            .push(DnType::CommonName, format!("party {id}"));
        lp.is_ca = IsCa::ExplicitNoCa;
        lp.key_usages = vec![KeyUsagePurpose::DigitalSignature];
        lp.extended_key_usages = vec![
            ExtendedKeyUsagePurpose::ServerAuth,
            ExtendedKeyUsagePurpose::ClientAuth,
        ];
        let cert = lp.signed_by(&key, &ca, &ca_key).unwrap();
        let fp = tls::sha3_256(cert.der().as_ref());
        let d = root.join(format!("mesh_p{id}"));
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(d.join(tls::CA_CERT_FILE), ca.pem()).unwrap();
        for (c, k) in [
            (tls::SIGNER_CERT_FILE, tls::SIGNER_KEY_FILE),
            (tls::COORDINATOR_CERT_FILE, tls::COORDINATOR_KEY_FILE),
        ] {
            std::fs::write(d.join(c), cert.pem()).unwrap();
            std::fs::write(d.join(k), key.serialize_pem()).unwrap();
        }
        out.push((d, fp, fp));
    }
    out
}

#[test]
fn bound_mesh_processes() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("talus_tmesh_{}_{nanos}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let parties = ca_and_leaves(&root, 5);
    let base: u16 = common::free_port_base(36_000, 56_000, 16);
    let mut toml = String::from("[committee]\nparties = 5\nthreshold = 3\nlevel = \"ML-DSA-44\"\n");
    for (i, (_, s, c)) in parties.iter().enumerate() {
        toml.push_str(&format!(
            "[[peers]]\nid = {}\naddr = \"127.0.0.1:{}\"\nserver_cert_sha3 = \"{}\"\nclient_cert_sha3 = \"{}\"\n",
            i + 1, base + i as u16 + 1, hex::encode(s), hex::encode(c)
        ));
    }
    toml.push_str(&format!(
        "[tls]\ncerts_dir = '{}'\n[liveness]\nround_timeout_secs = 60\n",
        root.to_str().unwrap()
    ));
    let cfg = root.join("talus.toml");
    std::fs::write(&cfg, &toml).unwrap();
    let pin = hex::encode(tls::sha3_256(toml.as_bytes()));
    let bin = env!("CARGO_BIN_EXE_distributed_setup");
    let run = |id: u32, certs: &Path, extra: &[&str]| {
        let mut c = Command::new(bin);
        c.args([
            "--config",
            cfg.to_str().unwrap(),
            "--id",
            &id.to_string(),
            "--coords",
            "1",
            "--seed",
            "777",
            "--certs-dir",
            certs.to_str().unwrap(),
            "--setup-timeout-secs",
            "30",
        ]);
        c.args(extra).stdout(Stdio::piped()).stderr(Stdio::piped());
        c
    };

    // honest BOUND run, 5 processes
    let t0 = std::time::Instant::now();
    let kids: Vec<Child> = (1..=5u32)
        .map(|id| {
            run(id, &parties[id as usize - 1].0, &["--config-sha3", &pin])
                .spawn()
                .unwrap()
        })
        .collect();
    for k in kids {
        let o = k.wait_with_output().unwrap();
        let so = String::from_utf8_lossy(&o.stdout);
        assert!(
            o.status.success() && so.contains(" OK "),
            "bound party: {so} {}",
            String::from_utf8_lossy(&o.stderr)
        );
        if so.contains("PARTY 1 ") {
            println!(
                "bound mesh: {}",
                so.lines()
                    .find(|l| l.contains("PARTY 1"))
                    .unwrap_or("")
                    .trim()
            );
        }
    }
    println!(
        "[PASS] BOUND distributed_setup, 5 processes, all OK ({:.2} s wall)",
        t0.elapsed().as_secs_f64()
    );

    // refusals (each process exits before or at establish)
    let wrong = hex::encode([9u8; 32]);
    let cases: Vec<(&str, u32, PathBuf, Vec<&str>, &str)> = vec![
        (
            "BOUND config without --config-sha3",
            1,
            parties[0].0.clone(),
            vec![],
            "requires --config-sha3",
        ),
        (
            "BOUND config with a wrong pinned digest",
            1,
            parties[0].0.clone(),
            vec!["--config-sha3", &wrong],
            "does not match the pinned",
        ),
        (
            "BOUND config with --test-identities",
            1,
            parties[0].0.clone(),
            vec!["--config-sha3", &pin, "--test-identities"],
            "conflicts",
        ),
        (
            "party 1 with party 2's certificate directory",
            1,
            parties[1].0.clone(),
            vec!["--config-sha3", &pin],
            "own serverAuth certificate does not match",
        ),
    ];
    for (label, id, certs, extra, pat) in cases {
        let o = run(id, &certs, &extra).output().unwrap();
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(!o.status.success() && e.contains(pat), "{label}: {e}");
        println!("[PASS] refused: {label}");
    }
    // an UNBOUND config without the explicit flag
    let unbound = root.join("unbound.toml");
    let mut u = String::from("[committee]\nparties = 5\nthreshold = 3\nlevel = \"ML-DSA-44\"\n");
    for i in 1..=5u16 {
        u.push_str(&format!(
            "[[peers]]\nid = {i}\naddr = \"127.0.0.1:{}\"\n",
            base + 10 + i
        ));
    }
    u.push_str(&format!(
        "[tls]\ncerts_dir = '{}'\n",
        parties[0].0.to_str().unwrap()
    ));
    std::fs::write(&unbound, &u).unwrap();
    let o = Command::new(bin)
        .args(["--config", unbound.to_str().unwrap(), "--id", "1"])
        .output()
        .unwrap();
    let e = String::from_utf8_lossy(&o.stderr);
    assert!(
        !o.status.success() && e.contains("refusing to run without --test-identities"),
        "unbound: {e}"
    );
    println!("[PASS] refused: UNBOUND config without --test-identities");
    let _ = std::fs::remove_dir_all(&root);
}

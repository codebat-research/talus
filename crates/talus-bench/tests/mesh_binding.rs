//! TEST-ONLY: certificate-to-party binding of the mesh.
//! Fresh per-run PKI from ONE test CA (the existing CA model): parties 1, 3, 5 use one dual-EKU
//! leaf for both roles; parties 2, 4 use distinct serverAuth / clientAuth leaves. Every case is
//! mechanism evidence for the configured checks, not an unforgeability proof.

use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use rcgen::{
    BasicConstraints, Certificate, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa,
    KeyPair, KeyUsagePurpose,
};
use serde::Serialize;
use tokio::net::{TcpListener, TcpStream};
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::{TlsAcceptor, TlsConnector};

use talus_bench::framing::send_msg;
use talus_bench::net_config::DeploymentConfig;
use talus_bench::net_mesh::{Party, PeerCertBinding};
use talus_bench::tls;

type Fp = [u8; 32];

struct Ca {
    cert: Certificate,
    key: KeyPair,
}

fn new_ca() -> Ca {
    let key = KeyPair::generate().unwrap();
    let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
    p.distinguished_name
        .push(DnType::CommonName, "TALUS TEST CA");
    p.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    p.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let cert = p.self_signed(&key).unwrap();
    Ca { cert, key }
}

/// A leaf with SAN `signer.talus.test` (unchanged rustls name check) and the given EKUs.
fn leaf(ca: &Ca, cn: &str, ekus: Vec<ExtendedKeyUsagePurpose>) -> (String, String, Fp) {
    let key = KeyPair::generate().unwrap();
    let mut p = CertificateParams::new(vec![tls::SIGNER_SERVER_NAME.to_string()]).unwrap();
    p.distinguished_name.push(DnType::CommonName, cn);
    p.is_ca = IsCa::ExplicitNoCa;
    p.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    p.extended_key_usages = ekus;
    let cert = p.signed_by(&key, &ca.cert, &ca.key).unwrap();
    let fp = tls::sha3_256(cert.der().as_ref());
    (cert.pem(), key.serialize_pem(), fp)
}

fn write_dir(dir: &Path, ca: &Ca, server: &(String, String, Fp), client: &(String, String, Fp)) {
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join(tls::CA_CERT_FILE), ca.cert.pem()).unwrap();
    std::fs::write(dir.join(tls::SIGNER_CERT_FILE), &server.0).unwrap();
    std::fs::write(dir.join(tls::SIGNER_KEY_FILE), &server.1).unwrap();
    std::fs::write(dir.join(tls::COORDINATOR_CERT_FILE), &client.0).unwrap();
    std::fs::write(dir.join(tls::COORDINATOR_KEY_FILE), &client.1).unwrap();
}

struct Fixture {
    root: PathBuf,
    ca: Ca,
    dirs: BTreeMap<u32, PathBuf>,
    fps: BTreeMap<u32, (Fp, Fp)>, // (server, client)
}

fn fixture(tag: &str, n: u32) -> Fixture {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("talus_t_{}_{tag}_{nanos}", std::process::id()));
    let ca = new_ca();
    let mut dirs = BTreeMap::new();
    let mut fps = BTreeMap::new();
    for id in 1..=n {
        let d = root.join(format!("p{id}"));
        if id % 2 == 1 {
            let both = leaf(
                &ca,
                &format!("party {id}"),
                vec![
                    ExtendedKeyUsagePurpose::ServerAuth,
                    ExtendedKeyUsagePurpose::ClientAuth,
                ],
            );
            write_dir(&d, &ca, &both, &both);
            fps.insert(id, (both.2, both.2));
        } else {
            let s = leaf(
                &ca,
                &format!("party {id} server"),
                vec![ExtendedKeyUsagePurpose::ServerAuth],
            );
            let c = leaf(
                &ca,
                &format!("party {id} client"),
                vec![ExtendedKeyUsagePurpose::ClientAuth],
            );
            write_dir(&d, &ca, &s, &c);
            fps.insert(id, (s.2, c.2));
        }
        dirs.insert(id, d);
    }
    Fixture {
        root,
        ca,
        dirs,
        fps,
    }
}

fn binding(f: &Fixture) -> PeerCertBinding {
    let s = f.fps.iter().map(|(k, v)| (*k, v.0)).collect();
    let c = f.fps.iter().map(|(k, v)| (*k, v.1)).collect();
    PeerCertBinding::new(s, c, f.fps.len()).unwrap()
}

async fn listeners(n: u32) -> (BTreeMap<u32, TcpListener>, BTreeMap<u32, SocketAddr>) {
    let mut ls = BTreeMap::new();
    let mut addrs = BTreeMap::new();
    for id in 1..=n {
        let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
        addrs.insert(id, l.local_addr().unwrap());
        ls.insert(id, l);
    }
    (ls, addrs)
}

#[derive(Serialize)]
struct HelloId {
    id: u32,
}

/// A raw (malicious) dialer: TLS client with the clientAuth leaf of `dir`, then HelloId{claim}.
async fn rogue_dial(
    addr: SocketAddr,
    dir: &Path,
    claim: u32,
) -> Option<tokio_rustls::client::TlsStream<TcpStream>> {
    let cfg = tls::client_config(dir).unwrap();
    let tcp = TcpStream::connect(addr).await.ok()?;
    let name = ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).unwrap();
    let mut s = TlsConnector::from(cfg).connect(name, tcp).await.ok()?;
    send_msg(&mut s, &HelloId { id: claim }).await.ok()?;
    Some(s)
}

fn err_has(r: &anyhow::Result<Party>, pat: &str) -> bool {
    match r {
        Ok(_) => false,
        Err(e) => format!("{e:#}").contains(pat),
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn mesh_bound_honest_and_attacks() {
    let to = Some(Duration::from_secs(20));

    // A. honest BOUND mesh, n = 5 (dual-EKU and distinct-leaf parties), plus one exchange.
    let f = fixture("honest", 5);
    let b = binding(&f);
    let (mut ls, addrs) = listeners(5).await;
    let mut tasks = Vec::new();
    for id in 1..=5u32 {
        let (l, a, d, b) = (
            ls.remove(&id).unwrap(),
            addrs.clone(),
            f.dirs[&id].clone(),
            b.clone(),
        );
        tasks.push(tokio::spawn(async move {
            Party::establish_bound(id, 5, l, &a, &d, Some(&b), to).await
        }));
    }
    let mut parties = Vec::new();
    for t in tasks {
        parties.push(t.await.unwrap().expect("honest bound establish"));
    }
    for p in &parties {
        p.broadcast(1, &p.my_id()).await.unwrap();
    }
    for p in &parties {
        let got: std::collections::HashMap<u32, u32> = p.recv_from_all(1).await.unwrap();
        assert!(
            got.iter().all(|(k, v)| k == v) && got.len() == 4,
            "bound links carry the authenticated ids"
        );
    }
    println!("[PASS] A honest BOUND n=5 (parties 1,3,5 dual-EKU; 2,4 distinct leaves) + one broadcast round");
    drop(parties);

    // B. wrong claimed id for a certificate: party 3's client leaf claiming HelloId 2.
    let f = fixture("claim", 3);
    let b = binding(&f);
    let (mut ls, addrs) = listeners(3).await;
    let (l1, a, d1, bb) = (
        ls.remove(&1).unwrap(),
        addrs.clone(),
        f.dirs[&1].clone(),
        b.clone(),
    );
    let h =
        tokio::spawn(async move { Party::establish_bound(1, 3, l1, &a, &d1, Some(&bb), to).await });
    let _rogue = rogue_dial(addrs[&1], &f.dirs[&3], 2).await;
    let r = h.await.unwrap();
    assert!(
        err_has(&r, "inbound HelloId 2 != party 3"),
        "B: {:?}",
        r.err()
    );
    println!("[PASS] B wrong claimed id (cert of party 3, HelloId 2) rejected");

    // C. unknown fingerprint: a CA-valid leaf not in the configuration.
    let extra = leaf(
        &f.ca,
        "party 6 (unconfigured)",
        vec![
            ExtendedKeyUsagePurpose::ServerAuth,
            ExtendedKeyUsagePurpose::ClientAuth,
        ],
    );
    let d6 = f.root.join("p6");
    write_dir(&d6, &f.ca, &extra, &extra);
    let (mut ls, addrs) = listeners(3).await;
    let (l1, a, d1, bb) = (
        ls.remove(&1).unwrap(),
        addrs.clone(),
        f.dirs[&1].clone(),
        b.clone(),
    );
    let h =
        tokio::spawn(async move { Party::establish_bound(1, 3, l1, &a, &d1, Some(&bb), to).await });
    let _rogue = rogue_dial(addrs[&1], &d6, 2).await;
    let r = h.await.unwrap();
    assert!(
        err_has(&r, "not in the configured binding"),
        "C: {:?}",
        r.err()
    );
    println!("[PASS] C unknown fingerprint rejected");

    // D. swapped destination server certificate: party 3 dials party 1's address, where a
    // server presents party 2's serverAuth leaf.
    let (mut ls, addrs) = listeners(3).await;
    let fake = ls.remove(&1).unwrap();
    let acc = TlsAcceptor::from(tls::server_config(&f.dirs[&2]).unwrap());
    tokio::spawn(async move {
        if let Ok((tcp, _)) = fake.accept().await {
            if let Ok(s) = acc.accept(tcp).await {
                tokio::time::sleep(Duration::from_secs(5)).await;
                drop(s);
            }
        }
    });
    let (l3, a, d3, bb) = (
        ls.remove(&3).unwrap(),
        addrs.clone(),
        f.dirs[&3].clone(),
        b.clone(),
    );
    let r = Party::establish_bound(3, 3, l3, &a, &d3, Some(&bb), to).await;
    assert!(
        err_has(&r, "server certificate at party 1's address does not match"),
        "D: {:?}",
        r.err()
    );
    println!("[PASS] D swapped destination server certificate rejected");

    // E. duplicate peer: two links with party 2's client leaf, both claiming 2.
    let (mut ls, addrs) = listeners(3).await;
    let (l1, a, d1, bb) = (
        ls.remove(&1).unwrap(),
        addrs.clone(),
        f.dirs[&1].clone(),
        b.clone(),
    );
    let h =
        tokio::spawn(async move { Party::establish_bound(1, 3, l1, &a, &d1, Some(&bb), to).await });
    let _x = rogue_dial(addrs[&1], &f.dirs[&2], 2).await;
    tokio::time::sleep(Duration::from_millis(300)).await;
    let _y = rogue_dial(addrs[&1], &f.dirs[&2], 2).await;
    let r = h.await.unwrap();
    assert!(
        err_has(&r, "duplicate inbound link for party 2"),
        "E: {:?}",
        r.err()
    );
    println!("[PASS] E duplicate peer rejected");

    // E2. unexpected (lower) id: party 2's cert claiming 2 to party 3 (which expects no inbound).
    // Covered structurally: party n accepts no links. Here: party 2 accepts only {3}; a link
    // with party 1's client leaf claiming 1 is not an expected higher peer.
    let (mut ls, addrs) = listeners(3).await;
    let (l2, a, d2, bb) = (
        ls.remove(&2).unwrap(),
        addrs.clone(),
        f.dirs[&2].clone(),
        b.clone(),
    );
    let h =
        tokio::spawn(async move { Party::establish_bound(2, 3, l2, &a, &d2, Some(&bb), to).await });
    let _z = rogue_dial(addrs[&2], &f.dirs[&1], 1).await;
    let r = h.await.unwrap();
    assert!(
        err_has(&r, "is not an expected higher peer"),
        "E2: {:?}",
        r.err()
    );
    println!("[PASS] E2 lower (unexpected) peer id rejected");

    // F. missing peer: only party 1 runs (n = 3), 3 s startup deadline.
    let (mut ls, addrs) = listeners(3).await;
    let (l1, a, d1, bb) = (
        ls.remove(&1).unwrap(),
        addrs.clone(),
        f.dirs[&1].clone(),
        b.clone(),
    );
    let t0 = Instant::now();
    let r =
        Party::establish_bound(1, 3, l1, &a, &d1, Some(&bb), Some(Duration::from_secs(3))).await;
    let el = t0.elapsed();
    assert!(
        err_has(&r, "mesh setup timed out") && el < Duration::from_secs(6),
        "F: {:?} {el:?}",
        r.err()
    );
    println!(
        "[PASS] F missing peers -> startup deadline error after {:.1} s",
        el.as_secs_f64()
    );

    // H. bad own role certificate: party 1 configured, but its dir holds party 2's leaves;
    // and a dir with party 1's server leaf but party 2's client leaf.
    let (mut ls, addrs) = listeners(3).await;
    let (l1, a, bb) = (ls.remove(&1).unwrap(), addrs.clone(), b.clone());
    let d2 = f.dirs[&2].clone();
    let r = Party::establish_bound(1, 3, l1, &a, &d2, Some(&bb), to).await;
    assert!(
        err_has(&r, "own serverAuth certificate does not match"),
        "H: {:?}",
        r.err()
    );
    let mixd = f.root.join("p1_mixed");
    std::fs::create_dir_all(&mixd).unwrap();
    for (src, name) in [
        (f.dirs[&1].join(tls::CA_CERT_FILE), tls::CA_CERT_FILE),
        (
            f.dirs[&1].join(tls::SIGNER_CERT_FILE),
            tls::SIGNER_CERT_FILE,
        ),
        (f.dirs[&1].join(tls::SIGNER_KEY_FILE), tls::SIGNER_KEY_FILE),
        (
            f.dirs[&2].join(tls::COORDINATOR_CERT_FILE),
            tls::COORDINATOR_CERT_FILE,
        ),
        (
            f.dirs[&2].join(tls::COORDINATOR_KEY_FILE),
            tls::COORDINATOR_KEY_FILE,
        ),
    ] {
        std::fs::copy(src, mixd.join(name)).unwrap();
    }
    let (mut ls, addrs) = listeners(3).await;
    let r = Party::establish_bound(1, 3, ls.remove(&1).unwrap(), &addrs, &mixd, Some(&b), to).await;
    assert!(
        err_has(&r, "own clientAuth certificate does not match"),
        "H2: {:?}",
        r.err()
    );
    println!("[PASS] H bad own role certificates (server and client role) rejected");
    let _ = std::fs::remove_dir_all(&f.root);
}

fn hexs(f: &Fp) -> String {
    hex::encode(f)
}

#[test]
fn config_binding_validation() {
    let f = fixture("cfg", 3);
    let peer = |id: u32, s: &str, c: &str| {
        format!("[[peers]]\nid = {id}\naddr = \"127.0.0.1:{}\"\nserver_cert_sha3 = \"{s}\"\nclient_cert_sha3 = \"{c}\"\n", 40000 + id)
    };
    let head = "[committee]\nparties = 3\nthreshold = 2\nlevel = \"ML-DSA-44\"\n";
    let tail = "[tls]\ncerts_dir = 'x'\n";
    let fp = |id: u32| (hexs(&f.fps[&id].0), hexs(&f.fps[&id].1));
    let good = format!(
        "{head}{}{}{}{tail}",
        peer(1, &fp(1).0, &fp(1).1),
        peer(2, &fp(2).0, &fp(2).1),
        peer(3, &fp(3).0, &fp(3).1)
    );
    let cfg = DeploymentConfig::from_toml(&good).expect("good bound config");
    assert!(cfg.is_bound() && cfg.cert_binding().unwrap().is_some());
    // party 1 and 3 use the SAME dual-EKU fingerprint for both roles: accepted.
    assert_eq!(f.fps[&1].0, f.fps[&1].1);
    println!("[PASS] G good bound config (dual-EKU same-id fingerprint accepted)");
    // mixed: party 3 without fingerprints
    let mixed = format!(
        "{head}{}{}[[peers]]\nid = 3\naddr = \"127.0.0.1:40003\"\n{tail}",
        peer(1, &fp(1).0, &fp(1).1),
        peer(2, &fp(2).0, &fp(2).1)
    );
    let e = DeploymentConfig::from_toml(&mixed).unwrap_err();
    assert!(format!("{e:#}").contains("mixed mesh binding"), "{e:#}");
    // half: party 3 with only a server fingerprint
    let half = format!("{head}{}{}[[peers]]\nid = 3\naddr = \"127.0.0.1:40003\"\nserver_cert_sha3 = \"{}\"\n{tail}", peer(1, &fp(1).0, &fp(1).1), peer(2, &fp(2).0, &fp(2).1), fp(3).0);
    assert!(
        format!("{:#}", DeploymentConfig::from_toml(&half).unwrap_err())
            .contains("mixed mesh binding")
    );
    // alias: party 2's client fingerprint = party 3's server fingerprint
    let alias = format!(
        "{head}{}{}{}{tail}",
        peer(1, &fp(1).0, &fp(1).1),
        peer(2, &fp(2).0, &fp(3).0),
        peer(3, &fp(3).0, &fp(3).1)
    );
    let e = DeploymentConfig::from_toml(&alias).unwrap_err();
    assert!(format!("{e:#}").contains("assigned to parties"), "{e:#}");
    // bad hex
    let bad = format!(
        "{head}{}{}{}{tail}",
        peer(1, "zz", &fp(1).1),
        peer(2, &fp(2).0, &fp(2).1),
        peer(3, &fp(3).0, &fp(3).1)
    );
    assert!(DeploymentConfig::from_toml(&bad).is_err());
    // an unbound config remains valid (TEST mode, selected only by the binary's flag)
    let unbound = format!("{head}[[peers]]\nid = 1\naddr = \"127.0.0.1:40001\"\n[[peers]]\nid = 2\naddr = \"127.0.0.1:40002\"\n[[peers]]\nid = 3\naddr = \"127.0.0.1:40003\"\n{tail}");
    let u = DeploymentConfig::from_toml(&unbound).unwrap();
    assert!(!u.is_bound() && u.cert_binding().unwrap().is_none());
    // PeerCertBinding::new: missing id
    let mut s: BTreeMap<u32, Fp> = f.fps.iter().map(|(k, v)| (*k, v.0)).collect();
    let c: BTreeMap<u32, Fp> = f.fps.iter().map(|(k, v)| (*k, v.1)).collect();
    s.remove(&3);
    assert!(PeerCertBinding::new(s, c, 3).is_err());
    println!("[PASS] G mixed / half / alias / bad-hex / missing-id configurations rejected; unbound config parses (TEST mode)");
    let _ = std::fs::remove_dir_all(&f.root);
}

/// Matched establish time: TEST mode (shared harness PKI, `establish`) vs BOUND mode
/// (per-party PKI, `establish_bound`), n = 5, alternating, release meaningful.
#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn establish_cost() {
    let f = fixture("cost", 5);
    let b = binding(&f);
    let shared = f.root.join("shared");
    tls::generate_test_pki(&shared).unwrap();
    let mut test_ms = Vec::new();
    let mut bound_ms = Vec::new();
    for rep in 0..8 {
        for bound in [rep % 2 == 0, rep % 2 == 1] {
            let (mut ls, addrs) = listeners(5).await;
            let t0 = Instant::now();
            let mut tasks = Vec::new();
            for id in 1..=5u32 {
                let (l, a) = (ls.remove(&id).unwrap(), addrs.clone());
                let (d, bb) = if bound {
                    (f.dirs[&id].clone(), Some(b.clone()))
                } else {
                    (shared.clone(), None)
                };
                tasks.push(tokio::spawn(async move {
                    Party::establish_bound(id, 5, l, &a, &d, bb.as_ref(), None).await
                }));
            }
            let mut ps = Vec::new();
            for t in tasks {
                ps.push(t.await.unwrap().unwrap());
            }
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            assert!(
                ps.iter().all(|p| p.bytes_sent() == 0),
                "no application bytes during establish"
            );
            if bound {
                bound_ms.push(ms)
            } else {
                test_ms.push(ms)
            }
        }
    }
    test_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    bound_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "cost establish n=5 localhost (8 alternating reps each): TEST median {:.2} ms [{:.2}..{:.2}], BOUND median {:.2} ms [{:.2}..{:.2}]; application bytes during establish 0 in both",
        test_ms[4], test_ms[0], test_ms[7], bound_ms[4], bound_ms[0], bound_ms[7]
    );
    let _ = std::fs::remove_dir_all(&f.root);
}

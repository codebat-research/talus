// FROZEN FILE: do not modify.
// This file reproduces the paper's measurements. Everything below this header is
// byte-identical to the measured version (commit 0df74b8). The SHA-256 of the whole file
// and of the code below this header are recorded in tests/frozen_hashes.txt and checked by
// `cargo test -p talus-bench --test frozen_files` (also run in CI). Put new code next to
// this file, not in it; see docs/REFACTOR_PLAN.md ("Freeze").
// ---- end of frozen-file header ----
//! TEST-ONLY helper: fresh per-party TLS credentials from one fresh
//! test CA (dual-EKU leaf per party), and BOUND configs for ML-DSA-44 and ML-DSA-65 with their
//! pins. Writes `<dir>/p<i>/` (PEM files), `<dir>/talus44.toml`, `<dir>/talus65.toml`, `<dir>/pin44.txt`,
//! `<dir>/pin65.txt`.
//! Usage: `gen_bound_fixture_v441 <dir> <port_base> [n]`

use rcgen::{BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, KeyPair, KeyUsagePurpose};
use talus_bench::tls;

fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let dir = std::path::PathBuf::from(&args[1]);
    let port_base: u16 = args[2].parse()?;
    let n: u32 = args.get(3).map(|s| s.parse()).transpose()?.unwrap_or(5);
    anyhow::ensure!(!dir.exists(), "fixture dir must not exist");
    std::fs::create_dir_all(&dir)?;
    let ca_key = KeyPair::generate()?;
    let mut p = CertificateParams::new(Vec::<String>::new())?;
    p.distinguished_name.push(DnType::CommonName, "TALUS TEST CA");
    p.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    p.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca = p.self_signed(&ca_key)?;
    let mut peers = String::new();
    for id in 1..=n {
        let key = KeyPair::generate()?;
        let mut lp = CertificateParams::new(vec![tls::SIGNER_SERVER_NAME.to_string()])?;
        lp.distinguished_name.push(DnType::CommonName, format!("party {id}"));
        lp.is_ca = IsCa::ExplicitNoCa;
        lp.key_usages = vec![KeyUsagePurpose::DigitalSignature];
        lp.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth, ExtendedKeyUsagePurpose::ClientAuth];
        let cert = lp.signed_by(&key, &ca, &ca_key)?;
        let fp = hex::encode(tls::sha3_256(cert.der().as_ref()));
        let d = dir.join(format!("p{id}"));
        std::fs::create_dir_all(&d)?;
        std::fs::write(d.join(tls::CA_CERT_FILE), ca.pem())?;
        for (c, k) in [(tls::SIGNER_CERT_FILE, tls::SIGNER_KEY_FILE), (tls::COORDINATOR_CERT_FILE, tls::COORDINATOR_KEY_FILE)] {
            std::fs::write(d.join(c), cert.pem())?;
            std::fs::write(d.join(k), key.serialize_pem())?;
        }
        peers.push_str(&format!(
            "[[peers]]\nid = {id}\naddr = \"127.0.0.1:{}\"\nserver_cert_sha3 = \"{fp}\"\nclient_cert_sha3 = \"{fp}\"\n",
            port_base + id as u16
        ));
    }
    for lvl in ["44", "65"] {
        let t = format!(
            "[committee]\nparties = {n}\nthreshold = 3\nlevel = \"ML-DSA-{lvl}\"\n{peers}[tls]\ncerts_dir = '{}'\n[liveness]\nround_timeout_secs = 300\n",
            dir.to_str().unwrap()
        );
        std::fs::write(dir.join(format!("talus{lvl}.toml")), &t)?;
        std::fs::write(dir.join(format!("pin{lvl}.txt")), hex::encode(tls::sha3_256(t.as_bytes())))?;
    }
    println!("fixture written to {}", dir.display());
    Ok(())
}

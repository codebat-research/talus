//! Mutual-TLS authenticated channels for the distributed reference.
//!
//! This module provides two things:
//!
//!  1. rustls [`ServerConfig`] / [`ClientConfig`] builders that enforce *mutual*
//!     authentication: the signer (server) requires and verifies a client
//!     certificate, and the coordinator (client) presents a client certificate
//!     while verifying the server certificate — both against the same CA.
//!  2. A helper that mints a throwaway PKI so the reference/benchmark harness
//!     can exercise a real handshake without external provisioning.
//!
//! ## TEST-ONLY certificate provisioning
//!
//! [`generate_test_pki`] creates a self-signed CA plus two end-entity
//! identities (coordinator + signer) purely so the distributed reference can be
//! run and smoke-tested on localhost. It is **NOT** a deployment PKI. A real
//! deployment MUST supply externally provisioned certificates and private keys
//! (issued by a real CA, held in an HSM / secrets manager, rotated, revocable);
//! the config builders below accept any such certs via the on-disk PEM files.
//! Nothing generated here should ever guard a real key share.
//!
//! The `ring` crypto provider is selected explicitly (rather than the default
//! `aws-lc-rs`) so the build needs no C toolchain.

use std::fs;
use std::path::Path;
use std::sync::Arc;

use anyhow::{Context, Result};
use rcgen::{
    BasicConstraints, Certificate, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa,
    KeyPair, KeyUsagePurpose,
};
use tokio_rustls::rustls::{
    crypto::ring,
    pki_types::{
        pem::{self, PemObject},
        CertificateDer, PrivateKeyDer,
    },
    server::WebPkiClientVerifier,
    ClientConfig, RootCertStore, ServerConfig,
};

/// DNS name embedded in the signer's certificate. The coordinator uses this as
/// the TLS server name (SNI) and rustls verifies it against the signer cert's
/// subjectAltName during the handshake.
pub const SIGNER_SERVER_NAME: &str = "signer.talus.test";

/// DNS name embedded in the coordinator's certificate. Informational: the
/// signer authenticates the coordinator by validating its certificate chain
/// against the CA (client-auth), not by name.
pub const COORDINATOR_NAME: &str = "coordinator.talus.test";

/// PEM file names written into the certs directory by [`generate_test_pki`] and
/// loaded by [`server_config`] / [`client_config`].
pub const CA_CERT_FILE: &str = "ca.cert.pem";
pub const SIGNER_CERT_FILE: &str = "signer.cert.pem";
pub const SIGNER_KEY_FILE: &str = "signer.key.pem";
pub const COORDINATOR_CERT_FILE: &str = "coordinator.cert.pem";
pub const COORDINATOR_KEY_FILE: &str = "coordinator.key.pem";

/// Generate the **TEST-ONLY** PKI (CA + signer + coordinator) and write the PEM
/// files into `dir`, creating the directory if needed. Existing files with the
/// same names are overwritten. See the module docs for the production caveat.
pub fn generate_test_pki(dir: &Path) -> Result<()> {
    fs::create_dir_all(dir).with_context(|| format!("create certs dir {}", dir.display()))?;

    // --- Test CA (self-signed, may sign one level of end-entity certs) ---
    let ca_key = KeyPair::generate().context("generate CA key")?;
    let mut ca_params =
        CertificateParams::new(Vec::<String>::new()).context("build CA parameters")?;
    ca_params.distinguished_name.push(
        DnType::CommonName,
        "TALUS TEST CA (do not use in production)",
    );
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca_cert = ca_params.self_signed(&ca_key).context("self-sign CA")?;

    // --- Signer (TLS server) end-entity: serverAuth EKU ---
    let (signer_cert, signer_key) = end_entity(
        SIGNER_SERVER_NAME,
        ExtendedKeyUsagePurpose::ServerAuth,
        &ca_cert,
        &ca_key,
    )?;

    // --- Coordinator (TLS client) end-entity: clientAuth EKU ---
    let (coord_cert, coord_key) = end_entity(
        COORDINATOR_NAME,
        ExtendedKeyUsagePurpose::ClientAuth,
        &ca_cert,
        &ca_key,
    )?;

    write_file(dir, CA_CERT_FILE, &ca_cert.pem())?;
    write_file(dir, SIGNER_CERT_FILE, &signer_cert.pem())?;
    write_file(dir, SIGNER_KEY_FILE, &signer_key.serialize_pem())?;
    write_file(dir, COORDINATOR_CERT_FILE, &coord_cert.pem())?;
    write_file(dir, COORDINATOR_KEY_FILE, &coord_key.serialize_pem())?;
    Ok(())
}

/// Mint a single end-entity certificate for `dns_name` with the given extended
/// key usage, signed by the test CA.
fn end_entity(
    dns_name: &str,
    eku: ExtendedKeyUsagePurpose,
    ca_cert: &Certificate,
    ca_key: &KeyPair,
) -> Result<(Certificate, KeyPair)> {
    let key = KeyPair::generate().context("generate end-entity key")?;
    let mut params = CertificateParams::new(vec![dns_name.to_string()])
        .context("build end-entity parameters")?;
    params.distinguished_name.push(DnType::CommonName, dns_name);
    params.is_ca = IsCa::ExplicitNoCa;
    params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    params.extended_key_usages = vec![eku];
    let cert = params
        .signed_by(&key, ca_cert, ca_key)
        .with_context(|| format!("CA-sign end-entity {dns_name}"))?;
    Ok((cert, key))
}

fn write_file(dir: &Path, name: &str, contents: &str) -> Result<()> {
    let path = dir.join(name);
    fs::write(&path, contents).with_context(|| format!("write {}", path.display()))?;
    Ok(())
}

/// Build the signer's mutual-TLS [`ServerConfig`]: require + verify a client
/// certificate against the CA, and present the signer certificate/key.
///
/// `certs_dir` must contain the PEM files named by the `*_FILE` constants
/// (e.g. produced by [`generate_test_pki`] or supplied by a deployment).
pub fn server_config(certs_dir: &Path) -> Result<Arc<ServerConfig>> {
    let roots = load_root_store(&certs_dir.join(CA_CERT_FILE))?;
    let verifier = WebPkiClientVerifier::builder(Arc::new(roots))
        .build()
        .context("build client-certificate verifier")?;
    let certs = load_certs(&certs_dir.join(SIGNER_CERT_FILE))?;
    let key = load_key(&certs_dir.join(SIGNER_KEY_FILE))?;

    let config = ServerConfig::builder_with_provider(ring_provider())
        .with_safe_default_protocol_versions()
        .context("select TLS protocol versions")?
        .with_client_cert_verifier(verifier)
        .with_single_cert(certs, key)
        .context("load signer certificate and key")?;
    Ok(Arc::new(config))
}

/// Build the coordinator's mutual-TLS [`ClientConfig`]: verify the server
/// certificate against the CA and present the coordinator certificate/key.
pub fn client_config(certs_dir: &Path) -> Result<Arc<ClientConfig>> {
    let roots = load_root_store(&certs_dir.join(CA_CERT_FILE))?;
    let certs = load_certs(&certs_dir.join(COORDINATOR_CERT_FILE))?;
    let key = load_key(&certs_dir.join(COORDINATOR_KEY_FILE))?;

    let config = ClientConfig::builder_with_provider(ring_provider())
        .with_safe_default_protocol_versions()
        .context("select TLS protocol versions")?
        .with_root_certificates(roots)
        .with_client_auth_cert(certs, key)
        .context("load coordinator certificate and key")?;
    Ok(Arc::new(config))
}

/// The `ring` crypto provider (no C toolchain needed). rustls 0.23.48 deprecates
/// `ring::default_provider` because `ring` offers no post-quantum (hybrid) key exchange; this
/// transport uses classical TLS key exchange, as before. Moving to a post-quantum key exchange
/// means switching to the `aws-lc-rs` provider, which needs a C toolchain.
#[allow(deprecated)]
fn ring_provider() -> Arc<tokio_rustls::rustls::crypto::CryptoProvider> {
    Arc::new(ring::default_provider())
}

fn load_certs(path: &Path) -> Result<Vec<CertificateDer<'static>>> {
    let data = fs::read(path).with_context(|| format!("read certificate {}", path.display()))?;
    let certs = CertificateDer::pem_slice_iter(&data)
        .collect::<std::result::Result<Vec<_>, _>>()
        .with_context(|| format!("parse certificates from {}", path.display()))?;
    if certs.is_empty() {
        anyhow::bail!("no certificates found in {}", path.display());
    }
    Ok(certs)
}

fn load_key(path: &Path) -> Result<PrivateKeyDer<'static>> {
    let data = fs::read(path).with_context(|| format!("read private key {}", path.display()))?;
    match PrivateKeyDer::from_pem_slice(&data) {
        Ok(key) => Ok(key),
        Err(pem::Error::NoItemsFound) => {
            anyhow::bail!("no private key found in {}", path.display())
        }
        Err(e) => Err(e).with_context(|| format!("parse private key from {}", path.display())),
    }
}

fn load_root_store(ca_path: &Path) -> Result<RootCertStore> {
    let mut roots = RootCertStore::empty();
    for cert in load_certs(ca_path)? {
        roots
            .add(cert)
            .with_context(|| format!("add CA certificate from {}", ca_path.display()))?;
    }
    Ok(roots)
}

/// SHA3-256 of `bytes` (leaf-certificate fingerprints of the mesh binding and the
/// pinned digests of provisioning files). `sha3` is an existing dependency.
pub fn sha3_256(bytes: &[u8]) -> [u8; 32] {
    use sha3::{Digest, Sha3_256};
    Sha3_256::digest(bytes).into()
}

/// parse a 64-hex-character string into 32 bytes.
pub fn parse_hex32(s: &str) -> Result<[u8; 32]> {
    let s = s.trim();
    anyhow::ensure!(s.len() == 64, "expected 64 hex characters, got {}", s.len());
    let mut out = [0u8; 32];
    hex::decode_to_slice(s, &mut out).map_err(|_| anyhow::anyhow!("not valid hex"))?;
    Ok(out)
}

/// fingerprints (SHA3-256 of the leaf DER) of THIS party's own serverAuth leaf
/// (`SIGNER_CERT_FILE`) and clientAuth leaf (`COORDINATOR_CERT_FILE`) in `certs_dir`.
pub fn own_leaf_sha3(certs_dir: &Path) -> Result<([u8; 32], [u8; 32])> {
    let s = load_certs(&certs_dir.join(SIGNER_CERT_FILE))?;
    let c = load_certs(&certs_dir.join(COORDINATOR_CERT_FILE))?;
    Ok((sha3_256(s[0].as_ref()), sha3_256(c[0].as_ref())))
}

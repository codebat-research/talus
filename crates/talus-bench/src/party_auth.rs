//! Identity provisioning for the distributed reference harness: a TEST-ONLY public
//! harness mode and a private-seed mode with a pinned registry.
//!
//! The distributed binaries authenticate a signer's claimed `party_id` with a per-party
//! Ed25519 identity key (`talus_mpc::blame`). A real deployment provisions each party's
//! identity SEED independently and out-of-band (the party alone holds its seed; only the
//! public keys are shared), exactly as it provisions the mTLS certificates. This harness
//! derives the seeds deterministically from the `party_id` so the reference coordinator and
//! signers agree on identities without a provisioning ceremony.
//!
//! Security note (honest, matches the TEST-ONLY certs): because this derivation rule is
//! public, it is NOT the production trust model — anyone can derive any party's key. Its
//! only purpose is to run the reference end-to-end. The *mechanism* (a signer cannot pass
//! the check for an id whose key it does not hold) is what the library tests in
//! `blame::tests` prove under private keys; a deployment supplies private per-party seeds.

use talus_core::sharing::PartyId;
use talus_mpc::blame::{IdentityKeypair, IdentityRegistry};

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};

/// Deterministic TEST-ONLY identity seed for `party_id`.
fn harness_seed(party_id: PartyId) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"TALUS-harness-identity\x00");
    h.update(&party_id.to_le_bytes());
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// The identity keypair a signer process uses for `party_id` (TEST-ONLY derivation).
pub fn harness_identity(party_id: PartyId) -> IdentityKeypair {
    IdentityKeypair::from_seed(party_id, &harness_seed(party_id))
}

/// The registry the coordinator uses: the public identity key of every party id it may talk
/// to (`1..=num_parties`). Verifying a claimed id against this registry pins the wire
/// `party_id` to an authenticated key.
pub fn harness_registry(num_parties: usize) -> IdentityRegistry {
    let mut reg = IdentityRegistry::new();
    for pid in 1..=(num_parties as PartyId) {
        reg.register(&harness_identity(pid).public_key());
    }
    reg
}

/// A registry over an explicit set of party ids (e.g. a signing quorum). A signer uses this
/// to verify the OTHER quorum members' signed Round-1 echoes without needing `num_parties`.
pub fn harness_registry_for(ids: &[PartyId]) -> IdentityRegistry {
    let mut reg = IdentityRegistry::new();
    for &pid in ids {
        reg.register(&harness_identity(pid).public_key());
    }
    reg
}

// ── PRIVATE identity inputs (the operator-provisioned realisation of the stated
// per-party authenticated `party_id`). The harness functions above remain the TEST-ONLY
// mode, selected only by an explicit `--test-identities` flag.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{anyhow, bail, ensure, Context, Result};
use talus_mpc::blame::IdentityPublicKey;
use zeroize::Zeroizing;

/// Own PRIVATE identity from a seed file (32 raw bytes, or 64 hex characters with optional
/// surrounding whitespace). The file contents and the decoded seed are held in zeroizing
/// buffers; neither is ever logged, printed or exported.
pub fn load_identity_seed(path: &Path, my_id: PartyId) -> Result<IdentityKeypair> {
    let raw = Zeroizing::new(
        std::fs::read(path)
            .with_context(|| format!("read identity seed file {}", path.display()))?,
    );
    let mut seed = Zeroizing::new([0u8; 32]);
    if raw.len() == 32 {
        seed.copy_from_slice(&raw);
    } else {
        let start = raw
            .iter()
            .position(|b| !b.is_ascii_whitespace())
            .unwrap_or(raw.len());
        let end = raw
            .iter()
            .rposition(|b| !b.is_ascii_whitespace())
            .map_or(start, |e| e + 1);
        let body = &raw[start..end];
        if body.len() != 64 {
            bail!(
                "identity seed file {}: expected 32 raw bytes or 64 hex characters",
                path.display()
            );
        }
        hex::decode_to_slice(body, &mut seed[..])
            .map_err(|_| anyhow!("identity seed file {}: not valid hex", path.display()))?;
    }
    Ok(IdentityKeypair::from_seed(my_id, &seed))
}

#[derive(serde::Deserialize)]
struct RegistryFile {
    identity: Vec<RegistryEntry>,
}

#[derive(serde::Deserialize)]
struct RegistryEntry {
    id: u32,
    ed25519: String,
}

/// The authenticated PUBLIC identity registry (`[[identity]] id = .., ed25519 = "<hex>"`).
pub struct LoadedRegistry {
    keys: BTreeMap<PartyId, [u8; 32]>,
}

impl LoadedRegistry {
    /// Load a registry whose SHA3-256 must equal `pinned` (from the authenticated
    /// provisioning channel, never from the file itself) BEFORE parsing. Rejects id 0,
    /// duplicate ids, duplicate keys and malformed keys.
    pub fn load(path: &Path, pinned: &[u8; 32]) -> Result<Self> {
        let bytes =
            std::fs::read(path).with_context(|| format!("read registry {}", path.display()))?;
        ensure!(
            &crate::tls::sha3_256(&bytes) == pinned,
            "registry {} does not match the pinned SHA3-256 digest",
            path.display()
        );
        let text = std::str::from_utf8(&bytes).context("registry is not UTF-8")?;
        let file: RegistryFile = toml::from_str(text).context("parse registry TOML")?;
        let mut keys = BTreeMap::new();
        let mut seen_keys = std::collections::HashSet::new();
        for e in file.identity {
            ensure!(e.id != 0, "registry: party id 0 is not allowed");
            let k = crate::tls::parse_hex32(&e.ed25519)
                .with_context(|| format!("registry: key of party {}", e.id))?;
            ensure!(
                seen_keys.insert(k),
                "registry: duplicate identity key (party {})",
                e.id
            );
            ensure!(
                keys.insert(e.id, k).is_none(),
                "registry: duplicate party id {}",
                e.id
            );
        }
        ensure!(!keys.is_empty(), "registry is empty");
        Ok(Self { keys })
    }

    /// The registered public key of `id`, if any.
    pub fn public_of(&self, id: PartyId) -> Option<&[u8; 32]> {
        self.keys.get(&id)
    }

    /// The registry restricted to `ids`; an error if any of them is missing.
    pub fn registry_for(&self, ids: &[PartyId]) -> Result<IdentityRegistry> {
        let mut reg = IdentityRegistry::new();
        for &id in ids {
            let public = *self
                .keys
                .get(&id)
                .ok_or_else(|| anyhow!("registry lacks party {id}"))?;
            reg.register(&IdentityPublicKey {
                party_id: id,
                public,
            });
        }
        Ok(reg)
    }
}

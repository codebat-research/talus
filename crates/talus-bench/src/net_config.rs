//! Unified deployment configuration for the networked TALUS reference — the ONE
//! file a deployment fills in, instead of per-binary CLI flags + hardcoded
//! addresses. Loaded as TOML, validated, and turned into the mesh's peer-address
//! map and liveness bound. The same file is deployed to every node; each node's
//! own `id` is the single per-node value (config `id`, or a `--id` override).
//!
//! ```toml
//! id = 1                   # this node's party id (top-level; or pass --id per node)
//!
//! [committee]
//! parties   = 5            # n = |C|
//! threshold = 3            # T   (needs parties >= 2*threshold - 1)
//! level     = "ML-DSA-44"  # ML-DSA-44 | ML-DSA-65 | ML-DSA-87
//! signing_set = [1, 2, 3]  # optional: ascending ids, exactly `threshold` of them; the first
//!                          # is the coordinator (`networked_party`; default the T smallest ids)
//!
//! # every party's REACHABLE host:port (not localhost-only), one entry each:
//! [[peers]]
//! id = 1
//! addr = "192.0.2.1:7001"
//! [[peers]]
//! id = 2
//! addr = "192.0.2.2:7001"
//! # ... id = 3..5 ...
//!
//! [tls]
//! certs_dir = "/etc/talus/certs"   # externally-provisioned mesh PKI
//!
//! [liveness]
//! round_timeout_secs = 30          # optional; unset = unbounded
//! ```

use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{anyhow, bail, Context, Result};
use serde::Deserialize;
use talus_core::sharing::PartyId;

/// The whole deployment configuration (one TOML file).
#[derive(Debug, Deserialize)]
pub struct DeploymentConfig {
    pub committee: Committee,
    /// This node's party id (`1..=parties`). Optional here so one shared file can
    /// be deployed everywhere with the id supplied per node (`--id`).
    pub id: Option<u32>,
    /// Every committee member's reachable address (one `[[peers]]` entry each).
    pub peers: Vec<Peer>,
    pub tls: TlsConfig,
    #[serde(default)]
    pub liveness: Liveness,
}

/// One committee member's address (`[[peers]]` entry: `id` + `addr`).
#[derive(Debug, Deserialize)]
pub struct Peer {
    pub id: u32,
    pub addr: String,
    /// (BOUND mode) hex SHA3-256 of this party's serverAuth / clientAuth TLS leaf DER
    /// (the same value when one dual-EKU leaf serves both roles). All peers or none.
    #[serde(default)]
    pub server_cert_sha3: Option<String>,
    #[serde(default)]
    pub client_cert_sha3: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct Committee {
    /// `n = |C|`.
    pub parties: usize,
    /// Reconstruction threshold `T`.
    pub threshold: usize,
    #[serde(default = "default_level")]
    pub level: String,
    /// The signing set `S` of `networked_party`: ascending ids of committee members, at least
    /// `threshold` of them; the first is the coordinator. Optional; absent means the binary's
    /// default (the `T` smallest ids).
    #[serde(default)]
    pub signing_set: Option<Vec<u32>>,
}

fn default_level() -> String {
    "ML-DSA-44".to_string()
}

#[derive(Debug, Deserialize)]
pub struct TlsConfig {
    /// Directory of the externally-provisioned mesh PKI (PEM files named by
    /// [`crate::tls`]'s `*_FILE` constants).
    pub certs_dir: PathBuf,
}

#[derive(Debug, Default, Deserialize)]
pub struct Liveness {
    /// Per-round wait bound in seconds; unset = unbounded (see
    /// [`crate::net_mesh::Party::set_round_timeout`]).
    pub round_timeout_secs: Option<u64>,
}

impl DeploymentConfig {
    /// Load + validate a config from a TOML file.
    pub fn load(path: &Path) -> Result<Self> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("read config {}", path.display()))?;
        Self::from_toml(&text)
    }

    /// Parse + validate from a TOML string (the file-less path, used by tests).
    pub fn from_toml(text: &str) -> Result<Self> {
        let cfg: DeploymentConfig = toml::from_str(text).context("parse TOML config")?;
        cfg.validate()?;
        Ok(cfg)
    }

    /// Reject an internally-inconsistent config up front (honest-majority bound,
    /// full peer coverage, parseable addresses, in-range ids, known level).
    pub fn validate(&self) -> Result<()> {
        let (n, t) = (self.committee.parties, self.committee.threshold);
        if t < 1 || t > n {
            bail!("threshold {t} must be in 1..=parties ({n})");
        }
        if n < 2 * t - 1 {
            bail!("honest majority needs parties >= 2*threshold - 1 (got n={n}, T={t})");
        }
        let mut seen = std::collections::BTreeSet::new();
        for p in &self.peers {
            if p.id < 1 || p.id as usize > n {
                bail!("peers has an out-of-range party id {} (parties={n})", p.id);
            }
            if !seen.insert(p.id) {
                bail!("duplicate peer id {}", p.id);
            }
            p.addr.parse::<SocketAddr>().with_context(|| {
                format!(
                    "peer {} address '{}' is not a valid host:port",
                    p.id, p.addr
                )
            })?;
        }
        for k in 1..=n as u32 {
            if !seen.contains(&k) {
                bail!("peers is missing an address for party {k}");
            }
        }
        if let Some(id) = self.id {
            if id < 1 || id as usize > n {
                bail!("id {id} out of range 1..={n}");
            }
        }
        if let Some(set) = &self.committee.signing_set {
            let ascending = set.windows(2).all(|w| w[0] < w[1]);
            let members = set.iter().all(|&i| i >= 1 && i as usize <= n);
            if !ascending || !members || set.len() != t {
                bail!("signing_set {set:?} must be ascending ids in 1..={n}, exactly threshold = {t} of them");
            }
        }
        if !matches!(
            self.committee.level.as_str(),
            "ML-DSA-44" | "ML-DSA-65" | "ML-DSA-87"
        ) {
            bail!(
                "unknown level '{}' (want ML-DSA-44|65|87)",
                self.committee.level
            );
        }
        // the certificate binding is all-or-nothing and injective.
        let full = self
            .peers
            .iter()
            .filter(|p| p.server_cert_sha3.is_some() && p.client_cert_sha3.is_some())
            .count();
        let any = self
            .peers
            .iter()
            .filter(|p| p.server_cert_sha3.is_some() || p.client_cert_sha3.is_some())
            .count();
        if any != 0 && full != self.peers.len() {
            bail!("mixed mesh binding: either every peer has server_cert_sha3 and client_cert_sha3, or none");
        }
        if any != 0 {
            self.cert_binding()?;
        }
        Ok(())
    }

    /// true iff the config carries the certificate-to-party binding (BOUND mode).
    pub fn is_bound(&self) -> bool {
        self.peers
            .iter()
            .any(|p| p.server_cert_sha3.is_some() || p.client_cert_sha3.is_some())
    }

    /// the validated binding (`None` in TEST mode).
    pub fn cert_binding(&self) -> Result<Option<crate::net_mesh::PeerCertBinding>> {
        if !self.is_bound() {
            return Ok(None);
        }
        let mut s = BTreeMap::new();
        let mut c = BTreeMap::new();
        for p in &self.peers {
            let sf = p
                .server_cert_sha3
                .as_deref()
                .ok_or_else(|| anyhow!("peer {} lacks server_cert_sha3", p.id))?;
            let cf = p
                .client_cert_sha3
                .as_deref()
                .ok_or_else(|| anyhow!("peer {} lacks client_cert_sha3", p.id))?;
            s.insert(
                p.id,
                crate::tls::parse_hex32(sf)
                    .with_context(|| format!("peer {} server_cert_sha3", p.id))?,
            );
            c.insert(
                p.id,
                crate::tls::parse_hex32(cf)
                    .with_context(|| format!("peer {} client_cert_sha3", p.id))?,
            );
        }
        Ok(Some(crate::net_mesh::PeerCertBinding::new(
            s,
            c,
            self.parties(),
        )?))
    }

    /// load a config whose SHA3-256 must equal `pinned` (from the authenticated
    /// provisioning channel, never from the file itself) BEFORE it is parsed.
    pub fn load_pinned(path: &Path, pinned: Option<&[u8; 32]>) -> Result<Self> {
        let bytes =
            std::fs::read(path).with_context(|| format!("read config {}", path.display()))?;
        if let Some(p) = pinned {
            if &crate::tls::sha3_256(&bytes) != p {
                bail!(
                    "config {} does not match the pinned SHA3-256 digest",
                    path.display()
                );
            }
        }
        let text = String::from_utf8(bytes).context("config is not UTF-8")?;
        Self::from_toml(&text)
    }

    /// This node's id: the `--id` override if given, else the config's `id`.
    pub fn resolved_id(&self, cli_override: Option<u32>) -> Result<PartyId> {
        let id = cli_override
            .or(self.id)
            .ok_or_else(|| anyhow!("party id not set (config `id` or --id)"))?;
        // a CLI override is range-checked too (before any address lookup or listen).
        if id < 1 || id as usize > self.parties() {
            bail!("party id {id} out of range 1..={}", self.parties());
        }
        Ok(id)
    }

    /// The mesh peer-address map for [`crate::net_mesh::Party::establish`].
    pub fn peer_addrs(&self) -> Result<BTreeMap<PartyId, SocketAddr>> {
        let mut m = BTreeMap::new();
        for p in &self.peers {
            m.insert(
                p.id,
                p.addr
                    .parse()
                    .with_context(|| format!("peer {} address", p.id))?,
            );
        }
        Ok(m)
    }

    /// The liveness bound, if configured.
    pub fn round_timeout(&self) -> Option<Duration> {
        self.liveness.round_timeout_secs.map(Duration::from_secs)
    }

    pub fn parties(&self) -> usize {
        self.committee.parties
    }
    pub fn threshold(&self) -> usize {
        self.committee.threshold
    }
    /// The configured signing set, if any (validated by [`Self::validate`]).
    pub fn signing_set(&self) -> Option<&[u32]> {
        self.committee.signing_set.as_deref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = r#"
        id = 2
        [committee]
        parties = 5
        threshold = 3
        level = "ML-DSA-44"
        [[peers]]
        id = 1
        addr = "127.0.0.1:7001"
        [[peers]]
        id = 2
        addr = "127.0.0.1:7002"
        [[peers]]
        id = 3
        addr = "127.0.0.1:7003"
        [[peers]]
        id = 4
        addr = "127.0.0.1:7004"
        [[peers]]
        id = 5
        addr = "127.0.0.1:7005"
        [tls]
        certs_dir = "/etc/talus/certs"
        [liveness]
        round_timeout_secs = 30
    "#;

    #[test]
    fn good_config_loads_and_resolves() {
        let c = DeploymentConfig::from_toml(GOOD).expect("parse");
        assert_eq!(c.parties(), 5);
        assert_eq!(c.threshold(), 3);
        assert_eq!(c.resolved_id(None).unwrap(), 2); // from config
        assert_eq!(c.resolved_id(Some(4)).unwrap(), 4); // CLI override wins
        assert_eq!(c.peer_addrs().unwrap().len(), 5);
        assert_eq!(c.round_timeout(), Some(Duration::from_secs(30)));
    }

    #[test]
    fn the_signing_set_is_optional_and_checked() {
        assert_eq!(
            DeploymentConfig::from_toml(GOOD)
                .expect("parse")
                .signing_set(),
            None
        );
        let with_set = GOOD.replace("threshold = 3", "threshold = 3\nsigning_set = [2, 3, 5]");
        let c = DeploymentConfig::from_toml(&with_set).expect("parse");
        assert_eq!(c.signing_set(), Some(&[2, 3, 5][..]));
        for bad in [
            "[1, 2]",
            "[3, 2, 1]",
            "[1, 2, 6]",
            "[0, 1, 2]",
            "[1, 1, 2]",
            "[1, 2, 3, 4]",
        ] {
            let text = GOOD.replace(
                "threshold = 3",
                &format!("threshold = 3\nsigning_set = {bad}"),
            );
            assert!(
                DeploymentConfig::from_toml(&text).is_err(),
                "signing_set {bad} must be rejected"
            );
        }
    }

    #[test]
    fn rejects_dishonest_majority() {
        let bad = GOOD.replace("parties = 5", "parties = 4"); // 4 < 2*3-1
        assert!(
            DeploymentConfig::from_toml(&bad).is_err(),
            "n<2T-1 must be rejected"
        );
    }

    #[test]
    fn shipped_example_config_is_valid() {
        // The example a deployment copies from must always parse + validate.
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/talus.example.toml");
        let cfg = DeploymentConfig::load(std::path::Path::new(path))
            .expect("talus.example.toml must load + validate");
        assert_eq!(cfg.parties(), 5);
        assert_eq!(cfg.peer_addrs().unwrap().len(), 5);
    }

    #[test]
    fn rejects_missing_peer_and_bad_address() {
        // parties=6 but only 5 peer entries → party 6 uncovered.
        let missing = GOOD.replace("parties = 5", "parties = 6");
        assert!(
            DeploymentConfig::from_toml(&missing).is_err(),
            "uncovered peer must be rejected"
        );
        let bad_addr = GOOD.replace("127.0.0.1:7003", "not-an-address");
        assert!(
            DeploymentConfig::from_toml(&bad_addr).is_err(),
            "bad address must be rejected"
        );
    }
}

//! Networked VSS + `F_Open` over the [`crate::net_mesh`] mesh. "VSS" here means plain
//! Shamir dealing with no dealer commitment; consistency is only checked at checked openings.
//!
//! The single-process reference deals and opens Shamir sharings in one function
//! call ([`talus_mpc::share_coeffs`] / [`talus_mpc::open_coeffs_checked`]). The
//! distributed reference does the same *math* but moves the share exchange onto
//! the network: [`all_deal`] has every committee party act as a dealer of its own
//! secret (TALUS's DKG is dealer-free — each party contributes), sending each peer
//! its share; [`open`] has every party broadcast the share it holds and locally
//! run the honest-majority checked reconstruction (abort on an off-polynomial share). Each is ONE mesh
//! round.
//!
//! The proven degree-`(T-1)` Shamir math is REUSED verbatim from `talus_mpc`
//! (`share_coeffs` / `open_coeffs_checked`); this module only distributes the
//! message-passing, so the reconstructed secret and the abort decision (with its
//! diagnostic party id) are exactly the single-process ones — now over real mTLS.
//!
//! `PartyShare`'s coefficient rows are `[u32; N]` (N = 256), which is past serde's
//! built-in array cap, so shares cross the wire as `WireShare` (`Vec<Vec<u32>>`)
//! and convert back on receipt.

use std::collections::BTreeMap;

use anyhow::{anyhow, ensure, Context, Result};
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};

use talus_core::{params::N, sharing::PartyId};
use talus_mpc::{open_coeffs_checked, share_coeffs, PartyShare};

use crate::net_mesh::Party;

/// Wire form of a [`PartyShare`]: the fixed-size `[u32; N]` rows become `Vec<u32>`
/// so serde can carry them (its derived array impls stop at length 32).
#[derive(Debug, Clone, Serialize, Deserialize)]
struct WireShare {
    party_id: PartyId,
    polys: Vec<Vec<u32>>,
}

impl WireShare {
    fn from_share(s: &PartyShare) -> Self {
        WireShare {
            party_id: s.party_id,
            polys: s.polys.iter().map(|row| row.to_vec()).collect(),
        }
    }

    fn into_share(self) -> Result<PartyShare> {
        let mut polys = Vec::with_capacity(self.polys.len());
        for row in self.polys {
            let arr: [u32; N] = row
                .try_into()
                .map_err(|v: Vec<u32>| anyhow!("share row has {} coeffs, expected {N}", v.len()))?;
            polys.push(arr);
        }
        Ok(PartyShare {
            party_id: self.party_id,
            polys,
        })
    }
}

/// Networked VSS deal (one mesh round on `round`). This party acts as a dealer:
/// it degree-`(T-1)` shares its own `my_secret` over the `n`-party committee and
/// sends every peer that peer's share. Concurrently it receives, from every OTHER
/// dealer, the share IT holds of that dealer's secret. Returns a map
/// `dealer_id -> this party's PartyShare of that dealer's secret` (every returned
/// share's `party_id` is this party's id — its evaluation point).
///
/// `my_secret` is the coefficient-vector secret (one `[u32; N]` row per shared
/// polynomial); `threshold` and `n` are the Shamir parameters (`n` = committee
/// size = `party.peers().len() + 1`).
pub async fn all_deal(
    party: &Party,
    round: u64,
    my_secret: &[[u32; N]],
    threshold: usize,
    n: usize,
    rng: ChaCha20Rng,
) -> Result<BTreeMap<PartyId, PartyShare>> {
    let me = party.my_id();
    // Local dealing: `dealt[k-1]` is the share for party `k` (party_id = k).
    let dealt =
        share_coeffs(my_secret, threshold, n, rng).map_err(|e| anyhow!("share_coeffs: {e:?}"))?;

    // Send each peer its share of MY secret; keep my own.
    for &j in party.peers() {
        let share = &dealt[(j - 1) as usize];
        party
            .send_to(round, j, &WireShare::from_share(share))
            .await?;
    }

    // Receive, from each other dealer, the share I hold of THEIR secret.
    let inbound: std::collections::HashMap<PartyId, WireShare> = party
        .recv_from_all(round)
        .await
        .context("recv VSS shares")?;

    let mut held: BTreeMap<PartyId, PartyShare> = BTreeMap::new();
    held.insert(me, dealt[(me - 1) as usize].clone());
    for (dealer, wire) in inbound {
        held.insert(dealer, wire.into_share().context("decode inbound share")?);
    }
    Ok(held)
}

/// Networked `F_Open` (one mesh round on `round`): every committee party
/// broadcasts the share it holds of the target secret, and each locally
/// reconstructs by a degree-`(T-1)` honest-majority checked opening
/// ([`open_coeffs_checked`]). Returns the reconstructed coefficient vector, or an
/// `InconsistentShares` error (abort) if a broadcast share is off the polynomial. Its party
/// id is a local diagnostic, not an attribution: it names the corrupt share only while
/// corrupt shares stay within `n >= T + 2t`, and the mesh has no broadcast consistency, so
/// different parties may see different shares.
pub async fn open(
    party: &Party,
    round: u64,
    my_share: &PartyShare,
    threshold: usize,
) -> Result<Vec<[u32; N]>> {
    // Input contract: own id = own authenticated id; every configured peer present;
    // each share's id := its TLS-authenticated sender id (a differing declared id is rejected).
    ensure!(
        my_share.party_id == party.my_id(),
        "F_Open: own share id != own authenticated id"
    );
    party
        .broadcast(round, &WireShare::from_share(my_share))
        .await?;
    let inbound: std::collections::HashMap<PartyId, WireShare> = party
        .recv_from_all(round)
        .await
        .context("recv open shares")?;
    ensure!(
        inbound.len() == party.peers().len(),
        "F_Open: missing peer share"
    );

    let mut all: Vec<PartyShare> = Vec::with_capacity(inbound.len() + 1);
    all.push(my_share.clone());
    for (pid, wire) in inbound {
        let mut sh = wire.into_share().context("decode open share")?;
        ensure!(
            sh.party_id == pid,
            "F_Open: declared share id != authenticated sender"
        );
        sh.party_id = pid;
        all.push(sh);
    }
    open_coeffs_checked(&all, threshold).map_err(|e| anyhow!("F_Open: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use talus_core::error::TalusError;

    /// Party `i`'s secret: two polynomials of the constant coefficient `i`.
    fn secret_of(id: PartyId) -> Vec<[u32; N]> {
        vec![[id; N], [id.wrapping_mul(1000) % 8_380_417; N]]
    }

    /// Every dealer's secret is dealt over the mesh and then `F_Open`ed back to
    /// exactly that secret — the core VSS round-trip, over real mTLS.
    #[tokio::test]
    async fn networked_vss_reconstructs_every_dealers_secret() {
        let (n, t) = (5usize, 3usize);
        let certs = std::env::temp_dir().join(format!("talus_vss_ok_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            tasks.push(tokio::spawn(async move {
                let rng = ChaCha20Rng::seed_from_u64(1000 + p.my_id() as u64);
                let held = all_deal(&p, 0, &secret_of(p.my_id()), t, n, rng)
                    .await
                    .expect("deal");
                // Open every dealer's secret (one round each, all parties in lockstep).
                let mut recon = BTreeMap::new();
                for d in 1..=n as u32 {
                    let s = open(&p, 100 + d as u64, &held[&d], t).await.expect("open");
                    recon.insert(d, s);
                }
                recon
            }));
        }

        for task in tasks {
            let recon = task.await.expect("join");
            for d in 1..=n as u32 {
                assert_eq!(
                    recon[&d],
                    secret_of(d),
                    "dealer {d}'s secret must reconstruct exactly"
                );
            }
        }
        let _ = std::fs::remove_dir_all(&certs);
    }

    /// A party that broadcasts a CORRUPTED share of a dealer's secret is detected
    /// by the networked `F_Open` — every party's reconstruction returns an
    /// `InconsistentShares` error rather than a silently-wrong secret (n=5,T=3 is within the unique-
    /// decoding bound for one corruption).
    #[tokio::test]
    async fn networked_vss_open_detects_a_corrupt_broadcast() {
        let (n, t) = (5usize, 3usize);
        let cheater: PartyId = 2;
        let certs = std::env::temp_dir().join(format!("talus_vss_blame_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            tasks.push(tokio::spawn(async move {
                let rng = ChaCha20Rng::seed_from_u64(2000 + p.my_id() as u64);
                let mut held = all_deal(&p, 0, &secret_of(p.my_id()), t, n, rng)
                    .await
                    .expect("deal");
                // The cheater corrupts the share it holds of dealer 1 before opening.
                if p.my_id() == cheater {
                    held.get_mut(&1).unwrap().polys[0][0] ^= 1;
                }
                open(&p, 1, &held[&1], t).await
            }));
        }

        for task in tasks {
            match task.await.expect("join") {
                Err(_) => {} // detected — F_Open refused to return a wrong secret.
                Ok(_) => panic!("a corrupt broadcast share was NOT detected"),
            }
        }
        let _ = std::fs::remove_dir_all(&certs);
    }

    /// The diagnostic id is the one the single-process reconstruction reports: with one
    /// corrupt share at n=5, T=3 it is the corrupt party's id (checked directly on the
    /// reconstruction, no network needed). This is a diagnostic, not identifiable abort.
    #[test]
    fn blame_names_the_corrupt_party() {
        let rng = ChaCha20Rng::seed_from_u64(7);
        let mut shares = share_coeffs(&secret_of(9), 3, 5, rng).expect("deal");
        shares[1].polys[0][0] ^= 1; // corrupt party 2 (index 1)
        match open_coeffs_checked(&shares, 3) {
            Err(TalusError::InconsistentShares(p)) => assert_eq!(p, 2, "must report party 2"),
            other => panic!("expected InconsistentShares(2), got {other:?}"),
        }
    }
}

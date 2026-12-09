//! Networked nonce-DKG over the [`crate::net_mesh`] mesh (the
//! first preprocessing step).
//!
//! Every committee party `h` draws its OWN contribution `ŷ_h` (uniform on the
//! restricted box `[-bound+1, bound]`, `bound = γ1/|C|`) and VSS-deals it
//! degree-`(T-1)` to the signing quorum `S`: it sends each quorum member `i` the
//! share `g_h(i)`. Each quorum member SUMS the shares it receives from every
//! committee member → its pooled-nonce share `yhat_i`; no party learns another's
//! `ŷ_h`, and the aggregate `y = Σ_h ŷ_h` is never held by anyone — it only
//! exists as the degree-`(T-1)` sharing `{yhat_i}` over `S`. One mesh round.
//!
//! This is the linear (VSS-only, no multiplication) phase, so it is exact and
//! needs no Beaver triples: the pool reconstructs (Lagrange at 0 over `S`) to
//! exactly `Σ_h ŷ_h`, verified over a real TLS mesh below.
//!
//! The per-dealer box sampling mirrors `talus_mpc::nonce_gen::nonce_dkg` (the
//! normative single-process source); it is re-expressed here for one dealer
//! rather than refactored out of `talus_mpc`, deliberately, so the KAT-pinned
//! single-process nonce RNG stream is left untouched.

use std::collections::HashMap;

use anyhow::{anyhow, Context, Result};
use rand::Rng;
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::sharing::PartyId;

use crate::net_mesh::Party;

/// This party's output of the networked nonce-DKG.
pub struct NetNonceOutput<P: MlDsaLevel> {
    /// This party's own contribution `ŷ_h` (its private local value).
    pub contribution: P::S1Vec,
    /// This party's pooled-nonce share `yhat_i = Σ_h g_h(i)` — `Some` iff this
    /// party is in the quorum `S`, else `None` (non-quorum members only deal).
    pub pooled_share: Option<P::S1Vec>,
}

/// Wire form of an `S1Vec` (its `[u32; N]` poly rows exceed serde's array cap).
#[derive(Debug, Clone, Serialize, Deserialize)]
struct WireVec {
    polys: Vec<Vec<u32>>,
}

impl WireVec {
    fn from_s1<P: MlDsaLevel>(v: &P::S1Vec) -> Self {
        WireVec {
            polys: (0..P::L).map(|l| v.poly(l).coeffs.to_vec()).collect(),
        }
    }
    fn into_s1<P: MlDsaLevel>(self) -> Result<P::S1Vec> {
        if self.polys.len() != P::L {
            return Err(anyhow!(
                "share has {} polys, expected {}",
                self.polys.len(),
                P::L
            ));
        }
        let mut v = P::s1_zero();
        for (l, row) in self.polys.into_iter().enumerate() {
            let arr: [u32; N] = row
                .try_into()
                .map_err(|r: Vec<u32>| anyhow!("poly row has {} coeffs, expected {N}", r.len()))?;
            v.poly_mut(l).coeffs = arr;
        }
        Ok(v)
    }
}

/// Coefficient-wise `a + b (mod q)` for an `S1Vec`.
pub fn add_s1<P: MlDsaLevel>(a: &P::S1Vec, b: &P::S1Vec) -> P::S1Vec {
    let mut out = P::s1_zero();
    for l in 0..P::L {
        for c in 0..N {
            let s = a.poly(l).coeffs[c] as u64 + b.poly(l).coeffs[c] as u64;
            out.poly_mut(l).coeffs[c] = (s % Q as u64) as u32;
        }
    }
    out
}

/// One dealer's local step: draw `ŷ_h` on the restricted box and compute its
/// degree-`(T-1)` share `g_h(i)` for every quorum member `i`. Mirrors
/// `nonce_gen::nonce_dkg`'s inner loop for a single dealer.
fn deal_own_contribution<P: MlDsaLevel>(
    quorum: &[PartyId],
    threshold: usize,
    committee_size: usize,
    rng: &mut ChaCha20Rng,
) -> (P::S1Vec, HashMap<PartyId, P::S1Vec>) {
    let bound = P::GAMMA1 / committee_size as u32;
    let span = 2 * bound;
    let mut contribution = P::s1_zero();
    let mut shares: HashMap<PartyId, P::S1Vec> =
        quorum.iter().map(|&i| (i, P::s1_zero())).collect();

    for l in 0..P::L {
        for c in 0..N {
            // ŷ_h coefficient, uniform on [-bound+1, bound], centered mod q.
            let r = rng.gen_range(0..span) as i64;
            let centered = r - (bound as i64 - 1);
            let free = ((centered % Q as i64 + Q as i64) % Q as i64) as u32;
            contribution.poly_mut(l).coeffs[c] = free;

            // degree-(T-1) sharing polynomial with free term `free`.
            let mut poly = vec![free];
            for _ in 1..threshold {
                poly.push(rng.gen_range(0..Q));
            }
            // Evaluate g_h at every quorum point i.
            for &i in quorum {
                let mut val = 0u64;
                let mut ip = 1u64;
                for &a in &poly {
                    val = (val + a as u64 * ip) % Q as u64;
                    ip = (ip * i as u64) % Q as u64;
                }
                shares.get_mut(&i).unwrap().poly_mut(l).coeffs[c] = val as u32;
            }
        }
    }
    (contribution, shares)
}

/// Networked nonce-DKG (one mesh round on `round`). Deals this party's own `ŷ_h`
/// to the quorum and, if this party is in the quorum, sums the shares it receives
/// from every committee member into its pooled share `yhat_i`.
pub async fn nonce_dkg<P: MlDsaLevel>(
    party: &Party,
    round: u64,
    quorum: &[PartyId],
    threshold: usize,
    committee_size: usize,
    rng: &mut ChaCha20Rng,
) -> Result<NetNonceOutput<P>> {
    let me = party.my_id();
    let (contribution, mut shares) =
        deal_own_contribution::<P>(quorum, threshold, committee_size, rng);

    // Send each quorum member (other than me) its share of my contribution.
    for &i in quorum {
        if i == me {
            continue;
        }
        let sh = shares.get(&i).expect("share for quorum member");
        party.send_to(round, i, &WireVec::from_s1::<P>(sh)).await?;
    }

    // A quorum member sums the shares from every OTHER committee member with the
    // share it dealt to itself → yhat_i. A non-quorum member only dealt.
    let pooled_share = if quorum.contains(&me) {
        let peers = party.peers().to_vec();
        let inbound: HashMap<PartyId, WireVec> = party
            .recv_round(round, &peers)
            .await
            .context("recv nonce shares")?;
        let mut acc = shares.remove(&me).unwrap_or_else(P::s1_zero);
        for (_, wire) in inbound {
            acc = add_s1::<P>(&acc, &wire.into_s1::<P>()?);
        }
        Some(acc)
    } else {
        None
    };

    Ok(NetNonceOutput {
        contribution,
        pooled_share,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use talus_core::level::MlDsa44;
    use talus_mpc::nonce_gen::{reconstruct_nonce, PooledNonce};

    /// Over a real TLS mesh the pooled nonce (reconstructed from the quorum's
    /// summed shares) equals `Σ_h ŷ_h` — the linear VSS identity of the DKG,
    /// end-to-end and distributed.
    #[tokio::test]
    async fn networked_nonce_dkg_reconstructs_sum_of_contributions() {
        type P = MlDsa44;
        let (n, t) = (5usize, 3usize);
        let quorum = vec![1u32, 2, 3];
        let certs = std::env::temp_dir().join(format!("talus_nonce_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let quorum = quorum.clone();
            tasks.push(tokio::spawn(async move {
                let mut rng = ChaCha20Rng::seed_from_u64(3000 + p.my_id() as u64);
                let out = nonce_dkg::<P>(&p, 0, &quorum, t, n, &mut rng)
                    .await
                    .expect("nonce dkg");
                // Return the Party too, so no connection tears down mid-protocol.
                (p, out)
            }));
        }
        let mut results = Vec::new();
        for task in tasks {
            results.push(task.await.expect("join"));
        }

        // Σ_h ŷ_h across every committee member's contribution.
        let mut sum = P::s1_zero();
        for (_, out) in &results {
            sum = add_s1::<P>(&sum, &out.contribution);
        }

        // Reconstruct the pooled nonce from the quorum's summed shares.
        let mut shares = HashMap::new();
        for (p, out) in &results {
            if let Some(ps) = &out.pooled_share {
                shares.insert(p.my_id(), ps.clone());
            }
        }
        assert_eq!(
            shares.len(),
            t,
            "every quorum member must hold a pooled share"
        );
        let pooled = PooledNonce::<P> {
            quorum: quorum.clone(),
            shares,
            contributions: vec![],
            contrib_shares: vec![],
        };
        let y = reconstruct_nonce::<P>(&pooled);

        for l in 0..P::L {
            for c in 0..N {
                assert_eq!(
                    y.poly(l).coeffs[c],
                    sum.poly(l).coeffs[c],
                    "pooled nonce != Σ contributions at ({l},{c})",
                );
            }
        }
        let _ = std::fs::remove_dir_all(&certs);
    }
}

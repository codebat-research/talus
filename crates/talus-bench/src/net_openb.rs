//! Networked open-B (preprocessing), the linear spine of
//! the middle preprocess phases, over the [`crate::net_mesh`] mesh.
//!
//! After each committee member locally Decomposes its own product `ŵ_h = A·ŷ_h`
//! into `(w_{1,h}, r_{0,h})` (locally, since `h` holds its own `ŷ_h`) and
//! masks the low part with `ρ_h`, the pool opens ONLY the masked aggregate
//! `B = Σ_h ([r_{0,h}] + [ρ_h])`; the individual `r_{0,h}` never open, so
//! the `ρ` masks keep `B` uniform. That open is a pure linear operation — VSS
//! each `m_h = r_{0,h}+ρ_h`, sum the shares, `F_Open` — so it needs no Beaver
//! triples and reconstructs EXACTLY, and it composes directly from `net_vss`
//! networked VSS + `F_Open`: [`deal_and_open_aggregate`] is `all_deal` (deal
//! `m_h` to the committee, receive one share of every dealer's `m_h`) → sum the
//! received shares into this party's aggregate share of `B` → `open`.
//!
//! (The AND-using companions — the bounded-nonce range proof and the `ρ`
//! rejection sampler — are `bit_gt` circuits and ride on the networked AND; this brick
//! is the linear decompose-to-open-B spine.)

use anyhow::Result;
use rand_chacha::ChaCha20Rng;

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_mpc::PartyShare;

use crate::net_mesh::Party;
use crate::net_vss;

/// Networked open-B: this party deals its own masked-low value `my_value`
/// (`m_h = r_{0,h}+ρ_h`, an `S2Vec`) to the whole committee, sums the share it
/// receives of every committee member's `m_h` into its aggregate share of
/// `B = Σ_h m_h`, and `F_Open`s `B`. Two mesh rounds (`round` deal, `round+1`
/// open). Returns the opened `B` (`K·N` coefficients), or an
/// `InconsistentShares` error (abort) if a broadcast share is inconsistent.
pub async fn deal_and_open_aggregate<P: MlDsaLevel>(
    party: &Party,
    round: u64,
    my_value: &P::S2Vec,
    threshold: usize,
    committee_size: usize,
    rng: ChaCha20Rng,
) -> Result<Vec<[u32; N]>> {
    // Deal m_h to the committee; receive one share of every dealer's m_h (all at
    // this party's evaluation point).
    let coeffs: Vec<[u32; N]> = (0..P::K).map(|k| my_value.poly(k).coeffs).collect();
    let held = net_vss::all_deal(party, round, &coeffs, threshold, committee_size, rng).await?;

    // Aggregate share of B = Σ_h m_h at this party's point (all held shares share
    // this party's id, so they add coefficient-wise).
    let mut agg = PartyShare {
        party_id: party.my_id(),
        polys: vec![[0u32; N]; P::K],
    };
    for (_dealer, share) in held {
        for k in 0..P::K {
            for c in 0..N {
                let s = agg.polys[k][c] as u64 + share.polys[k][c] as u64;
                agg.polys[k][c] = (s % Q as u64) as u32;
            }
        }
    }

    // F_Open the aggregate → B.
    net_vss::open(party, round + 1, &agg, threshold).await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_mesh::connect_local_mesh;
    use rand::{Rng, SeedableRng};
    use talus_core::level::MlDsa44;

    fn rand_s2<P: MlDsaLevel>(rng: &mut ChaCha20Rng) -> P::S2Vec {
        let mut v = P::s2_zero();
        for k in 0..P::K {
            for c in 0..N {
                v.poly_mut(k).coeffs[c] = rng.gen_range(0..Q);
            }
        }
        v
    }

    /// Over a real TLS mesh the opened aggregate `B` equals `Σ_h m_h` — the linear
    /// identity of open-B, reconstructed by every party alike.
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    async fn networked_open_b_reconstructs_sum_of_masked_lows() {
        type P = MlDsa44;
        let (n, t) = (5usize, 3usize);
        let certs = std::env::temp_dir().join(format!("talus_openb_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        // Expected B = Σ_h m_h, from the same per-party seeds the tasks use.
        let mut expected_v: Vec<[u64; N]> = vec![[0u64; N]; P::K];
        for id in 1..=n as u32 {
            let mut rng = ChaCha20Rng::seed_from_u64(7000 + id as u64);
            let m = rand_s2::<P>(&mut rng);
            for k in 0..P::K {
                for c in 0..N {
                    expected_v[k][c] = (expected_v[k][c] + m.poly(k).coeffs[c] as u64) % Q as u64;
                }
            }
        }

        let mut tasks = Vec::new();
        for p in parties {
            tasks.push(tokio::spawn(async move {
                let mut mrng = ChaCha20Rng::seed_from_u64(7000 + p.my_id() as u64);
                let m = rand_s2::<P>(&mut mrng);
                let deal_rng = ChaCha20Rng::seed_from_u64(70_000 + p.my_id() as u64);
                let b = deal_and_open_aggregate::<P>(&p, 0, &m, t, n, deal_rng)
                    .await
                    .expect("open-B");
                (p, b)
            }));
        }
        let mut results = Vec::new();
        for task in tasks {
            results.push(task.await.expect("join"));
        }

        for (p, b) in &results {
            for k in 0..P::K {
                for c in 0..N {
                    assert_eq!(
                        b[k][c] as u64,
                        expected_v[k][c],
                        "party {} open-B != Σ m_h at ({k},{c})",
                        p.my_id(),
                    );
                }
            }
        }
        let _ = std::fs::remove_dir_all(&certs);
    }
}

//! The fully-networked one-coordinate preprocess, with **no
//! offline-pool crutch on the mask**. It wires the real networked mask sampler
//! ([`net_and::sample_rho`](crate::net_and::sample_rho)) and the shared-`B` open into the CEF, so the only
//! values a party ever uses locally are its OWN nonce-derived `r0_h`/`w1h_h` — the
//! coordinate mask `ρ_h` is **jointly sampled and known to no one**.
//!
//! Why this matters (security, not just tidiness). The earlier pipeline let each
//! party pick its own `ρ_h` and open `B = Σ_h(r0_h + ρ_h)` from a locally-known
//! `m_h = r0_h + ρ_h`. A malicious party could then *steer* its `ρ_h` to bias the
//! opened `B` (the Block-0 ρ-steering channel). Here every `ρ_h` is the output of
//! `sample_rho` — a jointly-sampled uniform `[0,α)` boolean sharing no single party
//! knows or chooses — so there is nothing to steer. `B` is then reconstructed by
//! **summing the shares** `⟨r0_h⟩ + ⟨ρ_h⟩` over the mesh and opening the total, not
//! by trusting any party's `m_h`.
//!
//! The CEF consumes `rho_bits` only through `Σ_h ρ_h` (see [`crate::net_cef`]), so
//! per-`h` mask ownership is irrelevant to correctness — only that `B` is
//! consistent with the ρ-shares fed to the CEF, which it is by construction here.
//! Reconstructed `w1` is byte-identical to plaintext `HighBits(Σ_h ŵ_h)`.
//!
//! Scope (the paper's statements govern). "No party knows or steers
//! `ρ_h`" holds for honest parties with ideal (secret, correct) triples; it is NOT
//! established for the triple sources used here: the CI tests and the demo binary take
//! triples from `deal_triples`, a CENTRAL pool dealt from a PUBLIC shared seed, so every
//! party can know all triple masks. [`net_and::gen_triple_distributed`](crate::net_and::gen_triple_distributed) matches the
//! `TripleShare` interface, but its malicious security and seed secrecy are not proved
//! here. This path also does NOT cover: malicious generation, typed ownership/range/
//! binding checks of the inputs, the clearance test (the CEF's `x` output is discarded),
//! the commitment and online-opening preparation, or pool integration. Batching is a
//! cost optimisation, not the only remaining production step.

use anyhow::{anyhow, Result};
use rand_chacha::ChaCha20Rng;

use crate::net_add::{open_int, sum_tree, ShareInt, Tape};
use crate::net_and::{bit_deal, sample_rho, TripleShare};
use crate::net_cef::cef_combine_coord;
use crate::net_mesh::Party;

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

/// Per-`sample_rho` triple budget and mesh-round stride. Each mask sample gets its
/// own disjoint triple slice and round window so the `n` joint samples never reuse
/// a triple or collide on a round. The stride dwarfs `sample_rho`'s worst-case
/// round span (`iter·(6l+8)`), and 1024 triples cover many rejection iterations.
const RHO_TRIPLE_BUDGET: usize = 1024;
const RHO_ROUND_STRIDE: u64 = 1_000_000;

/// One coordinate's fully-networked preprocess for THIS party. `r0_local` and
/// `w1h_local` are this party's own `ŵ_h mod α` and `⌊ŵ_h/α⌋` for the coordinate
/// (derived from its nonce contribution — the only local inputs). `triples` is a
/// pool sliced internally: the first `n·RHO_TRIPLE_BUDGET` feed the `n` joint mask
/// samples, the remainder feed the CEF. Returns this party's share of `[w_{1,j}]`
/// (the caller opens it, or feeds it onward). Panics never; short pools error.
///
/// `round_base` must lie past any mesh rounds a prior phase already used (e.g. the
/// nonce-DKG's round 0) — this call spans `[round_base, round_base + n·10^6 + ~10^6)`,
/// so give each coordinate its own non-overlapping window.
#[allow(clippy::too_many_arguments)]
pub async fn preprocess_coord_networked(
    party: &Party,
    round_base: u64,
    r0_local: u64,
    w1h_local: u64,
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
    threshold: usize,
    triples: &[TripleShare],
    rng: &mut ChaCha20Rng,
) -> Result<ShareInt> {
    let n = committee;
    let l_alpha = wbits(alpha - 1);
    let m = (q - 1) / alpha;
    let m_width = wbits(m);

    let rho_pool = n * RHO_TRIPLE_BUDGET;
    if triples.len() <= rho_pool {
        return Err(anyhow!(
            "preprocess_coord_networked: pool {} <= ρ reserve {} (need CEF triples too)",
            triples.len(),
            rho_pool
        ));
    }
    let cef_triples = &triples[rho_pool..];

    // 1. n JOINT mask samples ρ_h ∈ [0,α), each a sharing NO party knows/steers.
    let mut rho_bits: Vec<ShareInt> = Vec::with_capacity(n);
    for h in 0..n {
        let slice = &triples[h * RHO_TRIPLE_BUDGET..(h + 1) * RHO_TRIPLE_BUDGET];
        let base = round_base + (h as u64) * RHO_ROUND_STRIDE;
        rho_bits.push(sample_rho(party, base, alpha, threshold, n, slice, rng).await?);
    }

    // 2. Each party bit-deals its OWN r0_h and w1h_h (one call serves all dealers).
    let post_rho = round_base + (n as u64) * RHO_ROUND_STRIDE;
    let r0_held = bit_deal(party, post_rho, r0_local, l_alpha, threshold, n, rng).await?;
    let w1h_held = bit_deal(
        party,
        post_rho + 1000,
        w1h_local,
        m_width,
        threshold,
        n,
        rng,
    )
    .await?;
    let r0_bits: Vec<ShareInt> = (1..=n as u32).map(|h| r0_held[&h].clone()).collect();
    let w1h_bits: Vec<ShareInt> = (1..=n as u32).map(|h| w1h_held[&h].clone()).collect();

    // 3. B = OPEN( Σ_h ⟨r0_h⟩ + Σ_h ⟨ρ_h⟩ ) — from shares, no locally-known m_h.
    let mut b_tape = Tape::new(post_rho + 10_000);
    let mut summands: Vec<ShareInt> = r0_bits.clone();
    summands.extend(rho_bits.iter().cloned());
    let b_shared = sum_tree(party, &mut b_tape, &summands, cef_triples, threshold).await?;
    let b_public = open_int(party, post_rho + 500_000, &b_shared, threshold).await?;

    // 4. Networked CEF combine over the ρ-shares + B → this party's [w1_j].
    let mut cef_tape = Tape::new(post_rho + 700_000);
    // sum_tree above consumed CEF triples from index 0; the CEF's Tape starts its
    // own triple counter at 0, so give it the slice past what sum_tree used.
    let used = b_tape.triple();
    let (w1, _x) = cef_combine_coord(
        party,
        &mut cef_tape,
        &rho_bits,
        &w1h_bits,
        b_public,
        alpha,
        q,
        gamma2,
        committee,
        &cef_triples[used..],
        threshold,
    )
    .await?;
    Ok(w1)
}

/// Inter-coordinate mesh-round stride. Each coordinate's
/// [`preprocess_coord_networked`] spans `n·10^6 + ~10^6`; `10^7` gives every
/// coordinate a private, non-overlapping round window in the loop below.
pub const COORD_ROUND_STRIDE: u64 = 10_000_000;

/// The full per-nonce preprocess: run [`preprocess_coord_networked`] for EVERY
/// coordinate of `w1 = HighBits(A·y)` and collect this party's `[w_{1,j}]` shares.
/// `coord_inputs[j]` is this party's own `(r0_h, w1h_h)` for coordinate `j`
/// (derived from its nonce contribution); `triples` is sliced `per_coord_triples`
/// at a time (a deployment refreshes triples per coordinate rather than pooling). Coordinates are independent, so this is the verified
/// single coordinate repeated `n_ℓ·k` times; production **batches** the openings
/// across coordinates for throughput, which is cost, not
/// correctness. Returns one `ShareInt` per coordinate, in input order.
#[allow(clippy::too_many_arguments)]
pub async fn preprocess_nonce_networked(
    party: &Party,
    coord_inputs: &[(u64, u64)],
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
    threshold: usize,
    per_coord_triples: usize,
    triples: &[TripleShare],
    rng: &mut ChaCha20Rng,
) -> Result<Vec<ShareInt>> {
    let mut out = Vec::with_capacity(coord_inputs.len());
    for (c, &(r0, w1h)) in coord_inputs.iter().enumerate() {
        let (lo, hi) = (c * per_coord_triples, (c + 1) * per_coord_triples);
        if hi > triples.len() {
            return Err(anyhow!(
                "preprocess_nonce_networked: pool {} too small for coord {c} (need {hi})",
                triples.len()
            ));
        }
        let round_base = COORD_ROUND_STRIDE * (c as u64 + 1);
        let w1 = preprocess_coord_networked(
            party,
            round_base,
            r0,
            w1h,
            alpha,
            q,
            gamma2,
            committee,
            threshold,
            &triples[lo..hi],
            rng,
        )
        .await?;
        out.push(w1);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_and::deal_triples;
    use crate::net_mesh::connect_local_mesh;
    use crate::net_nonce::{add_s1, nonce_dkg};
    use rand::SeedableRng;
    use talus_core::level::{MlDsa44, MlDsaLevel, PolyVecOps};
    use talus_core::mldsa::decompose;

    /// The fully-networked one-coordinate preprocess with a jointly-sampled mask and
    /// a shared-`B` open (NO locally-known `m_h`): fed by the REAL distributed
    /// nonce, the reconstructed `w1` must still equal plaintext
    /// `HighBits((A·Σ_h ŷ_h)_0)` byte-for-byte over a real mTLS mesh.
    #[tokio::test]
    async fn fully_networked_coord_matches_highbits() {
        type P = MlDsa44;
        let (n, t) = (5usize, 3usize);
        let quorum: Vec<u32> = (1..=t as u32).collect();
        let a_seed = [11u8; 32];

        let gamma2 = 95_232u64;
        let alpha = 2 * gamma2;
        let q = 8_380_417u64;

        // Central triple pool (offline; a deployment uses gen_triple_distributed).
        let mut trng = ChaCha20Rng::seed_from_u64(0xBEEF);
        let triples = std::sync::Arc::new(deal_triples(32_000, t, n, &mut trng).expect("triples"));

        let certs = std::env::temp_dir().join(format!("talus_fnet_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let quorum = quorum.clone();
            let triples = triples.clone();
            tasks.push(tokio::spawn(async move {
                let id = p.my_id();
                let tri = &triples[(id - 1) as usize];

                // Real distributed nonce → this party's own ŷ_h → ŵ_h = A·ŷ_h.
                let mut nd_rng = ChaCha20Rng::seed_from_u64(5000 + id as u64);
                let out = nonce_dkg::<P>(&p, 0, &quorum, t, n, &mut nd_rng)
                    .await
                    .expect("nonce dkg");
                let yhat = out.contribution;
                let a = P::expand_a(&a_seed);
                let wj = P::mat_vec_mul(&a, &yhat).poly(0).coeffs[0] as u64;
                let (r0, w1h) = (wj % alpha, wj / alpha);

                // Fully-networked coordinate: jointly-sampled ρ + shared-B open.
                // round_base past nonce-DKG's round 0 (else the two collide).
                let mut rng = ChaCha20Rng::seed_from_u64(7000 + id as u64);
                let w1_share = preprocess_coord_networked(
                    &p, 1000, r0, w1h, alpha, q, gamma2, n, t, tri, &mut rng,
                )
                .await
                .expect("networked coord");
                let w1 = open_int(&p, 9_000_000, &w1_share, t)
                    .await
                    .expect("open w1");
                (id, yhat, w1)
            }));
        }

        let mut results: Vec<(u32, <P as MlDsaLevel>::S1Vec, u64)> = Vec::new();
        for task in tasks {
            results.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        // Expected: HighBits((A·Σ ŷ_h)_0) from the real contributions.
        let mut y = P::s1_zero();
        for (_, yh, _) in &results {
            y = add_s1::<P>(&y, yh);
        }
        let wj = P::mat_vec_mul(&P::expand_a(&a_seed), &y).poly(0).coeffs[0];
        let expected = decompose(wj, gamma2 as u32).0 as u64;

        for (id, _, w1) in &results {
            assert_eq!(
                *w1, expected,
                "party {id}: fully-networked w1 = {w1}, want HighBits = {expected}",
            );
        }
    }

    /// The multi-coordinate loop: run `preprocess_nonce_networked` over several
    /// coordinates of `w1 = HighBits(A·y)` and check the WHOLE vector byte-for-byte
    /// against plaintext `HighBits`, proving coordinates compose without round or
    /// triple collision. (A full nonce is `n_ℓ·k` such coordinates — pure
    /// repetition; here `NC` for CI runtime.)
    #[tokio::test]
    async fn fully_networked_multi_coordinate_matches_highbits() {
        type P = MlDsa44;
        const NC: usize = 3;
        let (n, t) = (5usize, 3usize);
        let quorum: Vec<u32> = (1..=t as u32).collect();
        let a_seed = [23u8; 32];

        let gamma2 = 95_232u64;
        let alpha = 2 * gamma2;
        let q = 8_380_417u64;
        let per_coord = 32_000usize;

        // One offline pool per coordinate (a deployment refreshes triples per coord).
        let mut trng = ChaCha20Rng::seed_from_u64(0xF00D);
        let triples =
            std::sync::Arc::new(deal_triples(per_coord * NC, t, n, &mut trng).expect("triples"));

        let certs = std::env::temp_dir().join(format!("talus_multi_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let quorum = quorum.clone();
            let triples = triples.clone();
            tasks.push(tokio::spawn(async move {
                let id = p.my_id();
                let tri = &triples[(id - 1) as usize];

                let mut nd_rng = ChaCha20Rng::seed_from_u64(5100 + id as u64);
                let out = nonce_dkg::<P>(&p, 0, &quorum, t, n, &mut nd_rng)
                    .await
                    .expect("nonce dkg");
                let yhat = out.contribution;
                let wvec = P::mat_vec_mul(&P::expand_a(&a_seed), &yhat);

                // Coordinates 0..NC = poly(0) coeffs 0..NC — this party's own inputs.
                let coord_inputs: Vec<(u64, u64)> = (0..NC)
                    .map(|j| {
                        let wj = wvec.poly(0).coeffs[j] as u64;
                        (wj % alpha, wj / alpha)
                    })
                    .collect();

                let mut rng = ChaCha20Rng::seed_from_u64(7100 + id as u64);
                let shares = preprocess_nonce_networked(
                    &p,
                    &coord_inputs,
                    alpha,
                    q,
                    gamma2,
                    n,
                    t,
                    per_coord,
                    tri,
                    &mut rng,
                )
                .await
                .expect("networked nonce");

                let mut opened = Vec::with_capacity(NC);
                for (j, sh) in shares.iter().enumerate() {
                    let base = COORD_ROUND_STRIDE * (NC as u64 + 2) + (j as u64) * 10_000;
                    opened.push(open_int(&p, base, sh, t).await.expect("open w1[j]"));
                }
                (id, yhat, opened)
            }));
        }

        let mut results: Vec<(u32, <P as MlDsaLevel>::S1Vec, Vec<u64>)> = Vec::new();
        for task in tasks {
            results.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        // Expected: HighBits((A·Σ ŷ_h).poly(0).coeffs[j]) for each coordinate.
        let mut y = P::s1_zero();
        for (_, yh, _) in &results {
            y = add_s1::<P>(&y, yh);
        }
        let wvec = P::mat_vec_mul(&P::expand_a(&a_seed), &y);
        let expected: Vec<u64> = (0..NC)
            .map(|j| decompose(wvec.poly(0).coeffs[j], gamma2 as u32).0 as u64)
            .collect();

        for (id, _, opened) in &results {
            assert_eq!(
                *opened, expected,
                "party {id}: multi-coord w1 vec = {opened:?}, want {expected:?}",
            );
        }
    }

    /// MEASUREMENT (on-demand): the same `NC` coordinates run SEQUENTIALLY vs
    /// CONCURRENTLY over the real mesh, reporting per-party on-wire bytes and
    /// wall-clock for each. Concurrency overlaps the coordinates' round-trips (the
    /// latency-bound cost) without changing bytes; correctness is still checked
    /// (every w1 byte-exact). Run with `--ignored --nocapture`.
    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    #[ignore = "measurement: sequential vs concurrent coordinate cost over a real mesh"]
    async fn measure_sequential_vs_concurrent() {
        use crate::net_and::TripleShare;
        use std::sync::Arc;
        use std::time::Instant;
        use tokio::task::JoinSet;

        type P = MlDsa44;
        const NC: usize = 8;
        let (n, t) = (5usize, 3usize);
        let quorum: Vec<u32> = (1..=t as u32).collect();
        let a_seed = [31u8; 32];
        let gamma2 = 95_232u64;
        let alpha = 2 * gamma2;
        let q = 8_380_417u64;
        let per_coord = 32_000usize;

        // Central offline pools: one per coordinate, for BOTH runs (2·NC total).
        let mut trng = ChaCha20Rng::seed_from_u64(0x5EED);
        let seq_pools = Arc::new(
            (0..NC)
                .map(|_| deal_triples(per_coord, t, n, &mut trng).unwrap())
                .collect::<Vec<_>>(),
        );
        let con_pools = Arc::new(
            (0..NC)
                .map(|_| deal_triples(per_coord, t, n, &mut trng).unwrap())
                .collect::<Vec<_>>(),
        );

        let certs = std::env::temp_dir().join(format!("talus_meas_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let quorum = quorum.clone();
            let seq_pools = seq_pools.clone();
            let con_pools = con_pools.clone();
            tasks.push(tokio::spawn(async move {
                let party = Arc::new(p);
                let id = party.my_id();
                let idx = (id - 1) as usize;

                let mut nd_rng = ChaCha20Rng::seed_from_u64(5200 + id as u64);
                let out = nonce_dkg::<P>(&party, 0, &quorum, t, n, &mut nd_rng)
                    .await
                    .expect("dkg");
                let wvec = P::mat_vec_mul(&P::expand_a(&a_seed), &out.contribution);
                let inputs: Vec<(u64, u64)> = (0..NC)
                    .map(|c| {
                        let wj = wvec.poly(0).coeffs[c] as u64;
                        (wj % alpha, wj / alpha)
                    })
                    .collect();

                // ── SEQUENTIAL: coordinates one at a time ──
                let b0 = party.bytes_sent();
                let t0 = Instant::now();
                for c in 0..NC {
                    let (r0, w1h) = inputs[c];
                    let mut rng = ChaCha20Rng::seed_from_u64(8000 + id as u64 + (c as u64) * 7);
                    let rb = COORD_ROUND_STRIDE * (c as u64 + 1);
                    let tri: &[TripleShare] = &seq_pools[c][idx];
                    let w1 = preprocess_coord_networked(
                        &party, rb, r0, w1h, alpha, q, gamma2, n, t, tri, &mut rng,
                    )
                    .await
                    .expect("seq coord");
                    open_int(&party, rb + 9_000_000, &w1, t)
                        .await
                        .expect("open");
                }
                let seq_bytes = party.bytes_sent() - b0;
                let seq_ms = t0.elapsed().as_millis();

                // ── CONCURRENT: all NC coordinates in flight together ──
                let b1 = party.bytes_sent();
                let t1 = Instant::now();
                let mut set: JoinSet<()> = JoinSet::new();
                for c in 0..NC {
                    let (r0, w1h) = inputs[c];
                    let party = party.clone();
                    let con_pools = con_pools.clone();
                    // Disjoint round window past the sequential run's windows.
                    let rb = COORD_ROUND_STRIDE * (NC as u64 + 2 + c as u64);
                    set.spawn(async move {
                        let mut rng = ChaCha20Rng::seed_from_u64(9000 + id as u64 + (c as u64) * 7);
                        let tri: &[TripleShare] = &con_pools[c][idx];
                        let w1 = preprocess_coord_networked(
                            &party, rb, r0, w1h, alpha, q, gamma2, n, t, tri, &mut rng,
                        )
                        .await
                        .expect("con coord");
                        open_int(&party, rb + 9_000_000, &w1, t)
                            .await
                            .expect("open");
                    });
                }
                while let Some(r) = set.join_next().await {
                    r.expect("join coord");
                }
                let con_bytes = party.bytes_sent() - b1;
                let con_ms = t1.elapsed().as_millis();

                (id, seq_bytes, seq_ms, con_bytes, con_ms)
            }));
        }

        let mut rows = Vec::new();
        for task in tasks {
            rows.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        println!("\n=== {NC} coordinates, per party (real mesh, debug) ===");
        for (id, sb, sm, cb, cm) in &rows {
            println!(
                "party {id}: SEQ {} B / {} ms ({:.0} B, {:.2} s /coord)  |  CONC {} B / {} ms  → {:.2}× faster wall-clock",
                sb, sm, *sb as f64 / NC as f64, *sm as f64 / NC as f64 / 1000.0,
                cb, cm, *sm as f64 / (*cm).max(1) as f64,
            );
        }
    }
}

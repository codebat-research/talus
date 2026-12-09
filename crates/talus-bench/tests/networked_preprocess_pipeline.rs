//! Phase-A → Phase-B wiring: the networked preprocess for ONE
//! coordinate driven end-to-end by the REAL distributed nonce, over a real mTLS
//! mesh. Unlike `net_cef`'s unit test (which feeds the CEF deterministically
//! pre-shared demo inputs), here the CEF inputs are DERIVED from the actual
//! networked nonce-DKG output:
//!
//!   1. networked nonce-DKG → each party's own contribution `ŷ_h`;
//!   2. each party LOCALLY computes `ŵ_h = A·ŷ_h`, and for the coordinate its
//!      `⌊ŵ_{h,j}/α⌋`, `ŵ_{h,j} mod α`, and a local mask `ρ_h` (local);
//!   3. each party bit-VSSes its own `ρ_h` and `⌊ŵ_h/α⌋` to the committee
//!      (`net_and::bit_deal` — the Phase-A→B bridge);
//!   4. `B_j = Σ_h(ŵ_{h,j} mod α + ρ_h)` is opened (`net_openb`);
//!   5. the networked CEF (`net_cef`) combines the shares → `[w_{1,j}]`.
//!
//! The reconstructed `w1` must equal plaintext `HighBits((A·Σ_h ŷ_h)_j)` — i.e.
//! the CEF, fed by the real distributed nonce, reproduces the byte-exact reference.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_bench::net_add::{open_int, Tape};
use talus_bench::net_and::{bit_deal, deal_triples};
use talus_bench::net_cef::cef_combine_coord;
use talus_bench::net_mesh::connect_local_mesh;
use talus_bench::net_nonce::{add_s1, nonce_dkg};
use talus_bench::net_openb::deal_and_open_aggregate;
use talus_core::level::{MlDsa44, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::decompose;
use talus_mpc::boolean::BitShare;

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

#[tokio::test]
async fn networked_preprocess_pipeline_one_coordinate() {
    type P = MlDsa44;
    let (n, t) = (5usize, 3usize);
    let quorum: Vec<u32> = (1..=t as u32).collect();
    let a_seed = [7u8; 32]; // public matrix A = ExpandA(a_seed)

    let gamma2 = 95_232u64;
    let alpha = 2 * gamma2;
    let q = 8_380_417u64;
    let l_alpha = wbits(alpha - 1);
    let m = (q - 1) / alpha;
    let m_width = wbits(m);

    // Central CEF triple pool (offline; each party keeps its own slice).
    let mut trng = ChaCha20Rng::seed_from_u64(0xC0DE);
    let triples = std::sync::Arc::new(deal_triples(20_000, t, n, &mut trng).expect("triples"));

    let certs = std::env::temp_dir().join(format!("talus_pipe_{}", std::process::id()));
    let parties = connect_local_mesh(n, &certs).await.expect("mesh");

    let mut tasks = Vec::new();
    for p in parties {
        let quorum = quorum.clone();
        let triples = triples.clone();
        tasks.push(tokio::spawn(async move {
            let id = p.my_id();
            let tri = &triples[(id - 1) as usize];

            // 1. networked nonce-DKG → this party's own ŷ_h.
            let mut nd_rng = ChaCha20Rng::seed_from_u64(4000 + id as u64);
            let out = nonce_dkg::<P>(&p, 0, &quorum, t, n, &mut nd_rng)
                .await
                .expect("nonce dkg");
            let yhat = out.contribution;

            // 2. LOCAL: ŵ_h = A·ŷ_h; coordinate (0,0); split + own mask.
            let a = P::expand_a(&a_seed);
            let what = P::mat_vec_mul(&a, &yhat);
            let wj = what.poly(0).coeffs[0] as u64;
            let w1h = wj / alpha;
            let r0mod = wj % alpha;
            let rho = (id as u64).wrapping_mul(2_654_435_761) % alpha; // local mask in [0,α)
            let m_h = r0mod + rho;

            // 3. bit-VSS ρ_h and ⌊ŵ_h/α⌋ to the committee (Phase-A→B bridge).
            let mut b_rng = ChaCha20Rng::seed_from_u64(6000 + id as u64);
            let rho_held = bit_deal(&p, 1, rho, l_alpha, t, n, &mut b_rng)
                .await
                .expect("bit_deal rho");
            let w1h_held = bit_deal(&p, 2, w1h, m_width, t, n, &mut b_rng)
                .await
                .expect("bit_deal w1h");

            // 4. open B = Σ_h m_h  (scalar carried in S2Vec coeff [0][0]).
            let mut mvec = P::s2_zero();
            mvec.poly_mut(0).coeffs[0] = m_h as u32;
            let o_rng = ChaCha20Rng::seed_from_u64(8000 + id as u64);
            let b_vec = deal_and_open_aggregate::<P>(&p, 10, &mvec, t, n, o_rng)
                .await
                .expect("open B");
            let b_public = b_vec[0][0] as u64;

            // 5. networked CEF combine over the committee's shares.
            let rho_bits: Vec<Vec<BitShare>> =
                (1..=n as u32).map(|h| rho_held[&h].clone()).collect();
            let w1h_bits: Vec<Vec<BitShare>> =
                (1..=n as u32).map(|h| w1h_held[&h].clone()).collect();
            let mut tape = Tape::new(100_000);
            let (w1, _x) = cef_combine_coord(
                &p, &mut tape, &rho_bits, &w1h_bits, b_public, alpha, q, gamma2, n, tri, t,
            )
            .await
            .expect("cef combine");
            let w1_val = open_int(&p, 900_000, &w1, t).await.expect("open w1");

            (id, yhat, w1_val)
        }));
    }

    let mut results: Vec<(u32, <P as MlDsaLevel>::S1Vec, u64)> = Vec::new();
    for task in tasks {
        results.push(task.await.expect("join"));
    }
    let _ = std::fs::remove_dir_all(&certs);

    // Expected: HighBits((A·y)_0), y = Σ_h ŷ_h from the real contributions.
    let mut y = P::s1_zero();
    for (_, yh, _) in &results {
        y = add_s1::<P>(&y, yh);
    }
    let a = P::expand_a(&a_seed);
    let wj = P::mat_vec_mul(&a, &y).poly(0).coeffs[0];
    let expected = decompose(wj, gamma2 as u32).0 as u64;

    for (id, _, w1_val) in &results {
        assert_eq!(
            *w1_val, expected,
            "party {id}: networked CEF (fed by the real nonce) w1 = {w1_val}, want HighBits = {expected}",
        );
    }
}

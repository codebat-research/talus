//! TALUS-MPC benchmark — all 3 ML-DSA levels
//!
//! Run with: cargo bench -p talus-bench --bench mpc_bench

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use std::collections::HashMap;
use talus_core::{
    level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel},
    mldsa::sample_challenge_poly,
    sharing::PartyId,
    types::compute_challenge_hash,
};
use talus_mpc::{
    keygen::dealer_free_keygen,
    preprocess::batch_preprocess_mpc,
    sign::{compute_partial_response_mpc, mpc_online_sign},
};

macro_rules! bench_mpc_level {
    ($level:ty, $name_pre:literal, $name_sign:literal) => {
        paste::paste! {
            fn [<bench_mpc_preprocess_ $name_pre>](c: &mut Criterion) {
                let thresholds = [2, 3, 5, 10, 20];
                let mut group = c.benchmark_group(concat!("mpc_preprocess_", $name_pre));

                for &t in &thresholds {
                    let mut rng = ChaCha20Rng::seed_from_u64(42);
                    let (coord, _) = dealer_free_keygen::<$level>(t, t, &mut rng);
                    let signing_set: Vec<PartyId> = (1..=(t as u32)).collect();

                    group.bench_with_input(BenchmarkId::new("T", t), &t, |b, _| {
                        b.iter(|| {
                            let mut rng2 = ChaCha20Rng::seed_from_u64(rand::random());
                            batch_preprocess_mpc::<$level>(&coord, &signing_set, 1, &mut rng2)
                        });
                    });
                }
                group.finish();
            }

            fn [<bench_mpc_online_sign_ $name_sign>](c: &mut Criterion) {
                let thresholds = [2, 3, 5, 10, 20];
                let mut group = c.benchmark_group(concat!("mpc_online_sign_", $name_sign));

                for &t in &thresholds {
                    let mut rng = ChaCha20Rng::seed_from_u64(42);
                    let (coord, signers) = dealer_free_keygen::<$level>(t, t, &mut rng);
                    let signing_set: Vec<PartyId> = (1..=(t as u32)).collect();
                    let nonces = batch_preprocess_mpc::<$level>(&coord, &signing_set, 500, &mut rng);
                    assert!(!nonces.is_empty());

                    let message = b"mpc benchmark";

                    group.bench_with_input(BenchmarkId::new("T", t), &t, |b, _| {
                        let nonce = nonces.first().expect("valid nonce");

                        b.iter(|| {
                            let c_tilde = compute_challenge_hash::<$level>(&nonce.w1, message, &coord.pk);
                            let c_poly = sample_challenge_poly(c_tilde.as_ref(), <$level>::TAU);
                            let mut z_shares: HashMap<PartyId, _> = HashMap::new();
                            for &pid in &signing_set {
                                let signer = signers.iter().find(|s| s.party_id == pid).unwrap();
                                let y_i = nonce.y_shares.get(&pid).unwrap();
                                z_shares.insert(pid, compute_partial_response_mpc::<$level>(signer, y_i, &c_poly));
                            }
                            mpc_online_sign::<$level>(nonce, message, &z_shares, &coord)
                        });
                    });
                }
                group.finish();
            }
        }
    };
}

bench_mpc_level!(MlDsa44, "44", "44");
bench_mpc_level!(MlDsa65, "65", "65");
bench_mpc_level!(MlDsa87, "87", "87");

criterion_group!(
    benches,
    bench_mpc_preprocess_44, bench_mpc_online_sign_44,
    bench_mpc_preprocess_65, bench_mpc_online_sign_65,
    bench_mpc_preprocess_87, bench_mpc_online_sign_87
);
criterion_main!(benches);

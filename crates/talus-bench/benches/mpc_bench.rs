//! TALUS-MPC benchmark — all 3 ML-DSA levels
//!
//! Run with: cargo bench -p talus-bench --bench mpc_bench
//!
//! Every group uses a dealer-free key for a committee of `n = 2T-1` parties and the
//! signing quorum `{1..T}`. The benchmark ids are `T/<T>`; filter one cell, e.g.
//! `cargo bench -p talus-bench --bench mpc_bench -- mpc_online_sign_65/T/3`.
//! Set-up (key generation and, for the online group, one preprocessed entry) runs only
//! for the selected cells.
//!
//! * `mpc_preprocess_<level>`: wall time to obtain ONE preprocessed entry in the
//!   single-process reference, retrying raw attempts until one passes the clearance
//!   check (rejected attempts are decided by a plaintext shortcut of the simulation and
//!   cost almost nothing here). Seconds per iteration.
//! * `mpc_online_sign_<level>`: the in-process online part (challenge, partial
//!   responses, aggregation, final checks) for one fixed preprocessed entry.
//!
//! These are wall times of a simulation in one process, not networked latencies.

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
    keygen::{dealer_free_keygen, MpcCoordinatorState},
    preprocess::{preprocess_one, MpcPreprocessedNonce},
    sign::{compute_partial_response_mpc, mpc_online_sign},
};

/// Raw preprocessing attempts until one passes (about one in three does).
fn one_entry<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    signing_set: &[PartyId],
    rng: &mut ChaCha20Rng,
) -> MpcPreprocessedNonce<P> {
    for _ in 0..256 {
        if let Some(nonce) = preprocess_one::<P>(coord, signing_set, rng) {
            return nonce;
        }
    }
    panic!("no preprocessed entry after 256 raw attempts");
}

macro_rules! bench_mpc_level {
    ($level:ty, $name_pre:literal, $name_sign:literal) => {
        paste::paste! {
            fn [<bench_mpc_preprocess_ $name_pre>](c: &mut Criterion) {
                let thresholds = [2, 3, 5, 10, 20];
                let mut group = c.benchmark_group(concat!("mpc_preprocess_", $name_pre));
                group.sample_size(10);
                group.sampling_mode(criterion::SamplingMode::Flat);

                for &t in &thresholds {
                    // Criterion calls the closure once per warm-up round and per sample, and
                    // only for selected cells: set up lazily, once.
                    let mut setup = None;
                    group.bench_with_input(BenchmarkId::new("T", t), &t, |b, _| {
                        let (coord, signing_set) = setup.get_or_insert_with(|| {
                            let mut rng = ChaCha20Rng::seed_from_u64(42);
                            let (coord, _) = dealer_free_keygen::<$level>(t, 2 * t - 1, &mut rng);
                            let signing_set: Vec<PartyId> = (1..=(t as u32)).collect();
                            (coord, signing_set)
                        });
                        b.iter(|| {
                            let mut rng2 = ChaCha20Rng::seed_from_u64(rand::random());
                            one_entry::<$level>(coord, signing_set, &mut rng2)
                        });
                    });
                }
                group.finish();
            }

            fn [<bench_mpc_online_sign_ $name_sign>](c: &mut Criterion) {
                let thresholds = [2, 3, 5, 10, 20];
                let mut group = c.benchmark_group(concat!("mpc_online_sign_", $name_sign));

                for &t in &thresholds {
                    let mut setup = None;
                    group.bench_with_input(BenchmarkId::new("T", t), &t, |b, _| {
                        let (coord, signers, signing_set, nonce) = setup.get_or_insert_with(|| {
                            let mut rng = ChaCha20Rng::seed_from_u64(42);
                            let (coord, signers) =
                                dealer_free_keygen::<$level>(t, 2 * t - 1, &mut rng);
                            let signing_set: Vec<PartyId> = (1..=(t as u32)).collect();
                            let nonce = one_entry::<$level>(&coord, &signing_set, &mut rng);
                            (coord, signers, signing_set, nonce)
                        });
                        let message = b"mpc benchmark";

                        b.iter(|| {
                            let c_tilde = compute_challenge_hash::<$level>(&nonce.w1, message, &coord.pk);
                            let c_poly = sample_challenge_poly(c_tilde.as_ref(), <$level>::TAU);
                            let mut z_shares: HashMap<PartyId, _> = HashMap::new();
                            for &pid in signing_set.iter() {
                                let signer = signers.iter().find(|s| s.party_id == pid).unwrap();
                                let y_i = nonce.y_shares.get(&pid).unwrap();
                                z_shares.insert(pid, compute_partial_response_mpc::<$level>(signer, y_i, &c_poly));
                            }
                            mpc_online_sign::<$level>(nonce, message, &z_shares, coord)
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

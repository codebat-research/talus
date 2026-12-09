//! TALUS benchmark on the library's protocol path, ML-DSA-65 by default.
//!
//! Run with: `cargo bench -p talus-bench --bench mpc_bench`. The parameter set is the environment
//! variable `TALUS_BENCH_LEVEL` (44, 65 or 87; default 65): Criterion owns the command line, so the
//! level cannot be a `--level` argument there. The cells of level `L` are
//! `protocol_attempt_<L>/T/<T>`; the library refuses ML-DSA-44 and ML-DSA-87 today (no validated
//! committee), so those levels end the benchmark before any work.
//!
//! **What.** `protocol_attempt_65/T/<T>`: the wall time of one signing attempt of a committee of
//! `n = 2T - 1` members in one process (`talus_mpc::local::attempt`): every member on its own
//! thread runs the preprocessing (bank, nonce and range check, masks, masked opening,
//! decomposition, clearance, bridge) and, if the clearance bit is 1, the entry and the two online
//! rounds. Each iteration is a fresh attempt (a new attempt number), so about one in three also
//! runs the online rounds. Seconds per iteration.
//!
//! **Which committees.** The thresholds are those the library admits at ML-DSA-65
//! (`talus_mpc::protocol::committee::VALIDATED_SHAPES`: `T` = 2, 3, 5, 10); each is checked up
//! front with `talus_mpc::local::check`, and a refused one fails the benchmark before any work.
//! Filter one cell with, for example, `cargo bench -p talus-bench --bench mpc_bench --
//! protocol_attempt_65/T/3`. Set-up (key generation) runs only for the selected cells.
//!
//! These are wall times of one process running every member on this machine's cores, not
//! networked latencies. `T = 10` takes about 30 s per attempt and about 2.4 GB of memory.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
use talus_mpc::local::{self, Committee, Key, Request};
use talus_mpc::preprocessing::Randomness;
use talus_mpc::protocol::online::AggregateOutcome;

/// The thresholds of the benchmark: every `T` the library admits at ML-DSA-65.
const THRESHOLDS: [usize; 4] = [2, 3, 5, 10];
/// The fewest samples Criterion accepts; one attempt at `T = 10` takes about 30 s.
const SAMPLES: usize = 10;
/// The message every attempt signs.
const MESSAGE: &[u8] = b"mpc benchmark";

/// The committee of threshold `t`, `n = 2T - 1`, at the parameter set `L`; panics (ending the
/// benchmark before any work) if the library refuses it.
fn committee<L: MlDsaLevel>(t: usize) -> Committee {
    let committee = Committee {
        parties: 2 * t - 1,
        threshold: t,
    };
    if let Err(e) = local::check::<L>(committee) {
        panic!("mpc_bench: T = {t} is refused: {e}");
    }
    committee
}

/// The environment variable that selects the parameter set (44, 65 or 87; default 65).
const LEVEL_VARIABLE: &str = "TALUS_BENCH_LEVEL";

/// The cells of the parameter set of [`LEVEL_VARIABLE`]; panics on another value.
fn bench_protocol_attempt_at_level(c: &mut Criterion) {
    let level = std::env::var(LEVEL_VARIABLE).unwrap_or_else(|_| String::from("65"));
    match level.as_str() {
        "44" => bench_protocol_attempt::<MlDsa44>(c, "protocol_attempt_44"),
        "65" => bench_protocol_attempt::<MlDsa65>(c, "protocol_attempt_65"),
        "87" => bench_protocol_attempt::<MlDsa87>(c, "protocol_attempt_87"),
        other => panic!("mpc_bench: {LEVEL_VARIABLE}={other}: 44, 65 or 87"),
    }
}

/// The cells `group/T/<T>` of the parameter set `L`, one per threshold of [`THRESHOLDS`].
fn bench_protocol_attempt<L>(c: &mut Criterion, group: &str)
where
    L: MlDsaLevel + Send + Sync,
    Key<L>: Sync,
    AggregateOutcome<L>: Send,
{
    let committees: Vec<Committee> = THRESHOLDS.iter().map(|&t| committee::<L>(t)).collect();
    let mut group = c.benchmark_group(group);
    group.sample_size(SAMPLES);
    group.sampling_mode(criterion::SamplingMode::Flat);
    for committee in committees {
        // Criterion calls the closure once per warm-up round and per sample, and only for
        // selected cells: generate the key lazily, once.
        let mut key: Option<Key<L>> = None;
        let mut next_attempt = 0u64;
        group.bench_with_input(
            BenchmarkId::new("T", committee.threshold),
            &committee,
            |b, &committee| {
                let key = key.get_or_insert_with(|| {
                    local::keygen::<L>(committee, Randomness::Os).expect("keygen")
                });
                let request = Request {
                    message: MESSAGE,
                    randomness: Randomness::Os,
                    entry: 0,
                    signing_set: None,
                    max_attempts: 1,
                };
                b.iter(|| {
                    let number = next_attempt;
                    next_attempt += 1;
                    local::attempt(key, &request, number).expect("attempt")
                });
            },
        );
    }
    group.finish();
}

criterion_group!(benches, bench_protocol_attempt_at_level);
criterion_main!(benches);

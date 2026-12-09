# TALUS: Threshold ML-DSA via Boundary Clearance

[![CI](https://github.com/codebat-research/talus/actions/workflows/ci.yml/badge.svg)](https://github.com/codebat-research/talus/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Release](https://img.shields.io/github/v/release/codebat-research/talus)](https://github.com/codebat-research/talus/releases)

Rust research prototype of TALUS, a threshold signing protocol for
[ML-DSA (FIPS 204)](https://csrc.nist.gov/pubs/fips/204/final), the NIST post-quantum signature
standard.

- Paper: Leo Kao and Raymond Chang, [arXiv:2603.22109](https://arxiv.org/abs/2603.22109). The
  limits below follow our current security analysis, which will appear in the next arXiv
  version; where the posted version is stronger, the limits below apply.
- Website: [talus-pqc.org](https://talus-pqc.org/)
- Contact: [talus@codebat.ai](mailto:talus@codebat.ai)

> **Research prototype.** This code has not been independently audited and is not for
> production use. Do not use it to protect real keys or real data.

## Quick start

To build and run TALUS you need a recent stable Rust toolchain, which you can install with
[rustup](https://rustup.rs). The first build compiles the whole workspace and takes a few
minutes; later runs start in seconds.

```sh
cargo quickstart
```

This runs the protocol in one process: every member of a 3-of-5 committee at ML-DSA-65 runs on
its own thread, connected by an in-process network, and runs the same protocol steps
(`talus_mpc::protocol`) as a networked member, driven by `talus_mpc::attempt`. Key generation
is the dealer-free protocol computed in this one process (a test fixture that holds every
share). Each signing attempt runs every member's preprocessing (verified Beaver triples and
daBits, each member's nonce contribution with its range check, the full-field masks, the masked
opening, the exact FIPS 204 decomposition on shares and the clearance bit) and, if the
clearance bit is 1, the entry and the two online rounds; the signature is verified with the
crate's FIPS 204 verifier.

Options go straight after the alias, which already ends in `--`: `cargo quickstart --t T` for
a T-of-(2T-1) committee with T in 2, 3, 5, 10 (other committees are refused with exit status
2), `--seed U64` for a reproducible test run, `--iter K` to sign K times. Without the alias:
`cargo run --release -p talus-mpc --example quickstart -- --t T`.

This version supports ML-DSA-65 only; ML-DSA-44 and ML-DSA-87 are not supported (the quick
start's `--level 44` and `--level 87` are refused with exit status 2 before any work). Only the
3-of-5 committee matches the configuration measured in the paper; the other committees are
validated by the derivation of their parameters plus functional tests.

Output of `cargo quickstart --seed 1` on an AMD Ryzen 7 7800X3D (Windows 11, Rust 1.98.1),
measured while other programs kept the machine at about 70 % CPU:

```text
TALUS quick start (one process, one thread per member, in-process network)
  committee  : 3-of-5, ML-DSA-65
  randomness : TEST seed 1 (reproducible; every share follows from it)
[keygen]     0.47 s (public key 1952 bytes)
[attempt 0]  5.41 s : clearance bit 0, discarded; at most 48951772 B sent by one member
[attempt 1]  5.54 s : clearance bit 0, discarded; at most 48951772 B sent by one member
[attempt 2]  5.35 s : signed; at most 48991285 B sent by one member
[signature]  3309 bytes, FIPS 204 verify: true
             a tampered message is rejected
             total wall time: 16.78 s
```

Times are wall times of one process running every member on this machine's cores, not
networked latency. Every attempt costs the full preprocessing, whether it signs or not; about
one attempt in three passes the clearance bit. The byte counts are message payloads between
members, without the framing of the networked harness. The networked harness is described
[below](#running-the-end-to-end-harness).

The workspace defines short aliases in `.cargo/config.toml`: `cargo quickstart` (the command
above; options go straight after it), `cargo test-fast` and `cargo e2e` (see below).

## What TALUS is

Threshold signatures let several parties sign together, so that no single machine holds the
whole key. Splitting ML-DSA is hard, because a signer retries several times per signature, and
the check behind each retry depends on the secret key.

TALUS moves that key-dependent check offline, before the message arrives. A preprocessing
committee of `2T-1` members prepares candidate nonces in advance and keeps only those that pass
a boundary-clearance test (BCC). Signing then takes **two online rounds** between a quorum of
`T` members, and the output is an ordinary ML-DSA signature that **verifies under an
unmodified FIPS 204 verifier**. This version of the code supports ML-DSA-65 only; ML-DSA-44
and ML-DSA-87 are not supported.

Signing can still fail online: the usual ML-DSA norm and hint checks run after Round 2 and can
reject an attempt. A rejected attempt uses up its preprocessed entry, and signing retries with a
fresh one.

## Limits

These limits apply to this code and to the current analysis.

- **Assumptions.** Security relies on Module-LWE and SelfTargetMSIS, plus an additional
  assumption about the leakage of the secret `s2`.
- **Per-key signature cap.** The analysis covers a bounded number of signatures per key. Keys
  must be rotated before the cap is reached; the code enforces a cap in its nonce ledger.
- **Valid, not identically distributed.** Signatures verify under unmodified FIPS 204
  verifiers, but they are not distributed exactly as the output of a single FIPS 204 signer.
- **Honest majority.** The preprocessing committee needs an honest majority.
- **Heavy preprocessing.** The offline phase is expensive in computation and traffic, and the
  committee must be available to create each preprocessed entry.
- **Abort without identification.** A misbehaving party can make a run abort, and the protocol
  does not identify who caused it. The `blame` module in `talus-mpc` is engineering code
  outside the paper's claims.
- **What the code runs.** `talus-mpc` runs each member's protocol steps over a transport: in
  one process, one thread per member (the quick start), or in separate processes on an mTLS
  mesh (the networked harness). Every signing attempt runs the checks against misbehaving
  members that the code has: Beaver triples and daBits generated by the members with their
  checks, each member's nonce range check, checked openings, the masked opening and the exact
  decomposition on shares, the commitment echo and the one-use ledger (durable in the
  harness, in memory in the quick start). Key generation is not distributed: one process
  computes every party's share, and its multiplications are not checked. Some gates are only
  semi-honest (next item), and no proof covers the checks as implemented.
- **Not maliciously secure as implemented.** Several MPC gates are only semi-honest secure, and
  the code does not deliver full malicious security or identifiable abort. The implemented
  checks detect: an opening share off the sharing polynomial (checked openings abort), a nonce
  coefficient outside its range, errors in the generated triples and daBits, an equivocated or
  altered `w1` row reveal (these three in the harness and in the quick start), coordinator
  equivocation on the echoed values, nonce reuse (ledger), and any bad partial response, which
  makes the mandatory final verification fail. None of these identifies the party at fault.

## Test-only parts

In the networked harness the network traffic and each party's computation are real: every
party is a separate process on an mTLS mesh. However, the harness signs with a **fixed test
key**: `dealer_free_keygen` run with a fixed public seed in every process. Anyone can derive
that secret key from this source, so every signature the harness produces is under a publicly
derivable key. Every process computes all five key shares itself; the harness does not run key
generation between the parties, and it therefore does not demonstrate key-share isolation.
That is acceptable for a benchmark and for nothing else.

The quick start runs all members in one process, one thread each, and holds every key share
there. Every attempt runs the full preprocessing, and Round 1 runs the same checks as in the
networked harness.

In the harness, Beaver triples and daBits are generated by the five parties over the mesh
before each attempt, not by a dealer. Triples come from double sharings with a public-coin
product check. daBits come from three supplier parties, with audit, bucket and aggregate
checks, and are combined by XOR. This generator is not part of the paper's analysis, and its
privacy and malicious security are not tested. The non-default test variants
(`--mask-mode five`, `--ncheck masked` or `dp`) still use a party-1 daBit dealer and seeded
triple pools; `--profile os-model` refuses them, and a default build of `networked_party` (below)
does not contain them. Production distributed key generation, a
corrupt coalition, and deployment-grade setup, storage and networking are not covered either.

The demo binaries can derive party identity keys from public data (`--test-identities`), and
`gen_certs` / `gen_bound_fixture_v441` create a throw-away TLS PKI. None of these is a
deployment trust model.

## Repository layout

| Crate | Contents |
|---|---|
| `talus-core` | Ring arithmetic, ML-DSA building blocks, the BCC predicate, a plaintext CEF reference used by tests, Shamir sharing |
| `talus-mpc` | The MPC protocol: the protocol steps (`protocol`, one party per call over a `Transport`), the driver of a signing attempt (`attempt`), one member's preprocessing (`preprocessing`), a whole committee in one process (`local`), dealer-free key generation (single process), nonce ledgers. The former single-process path is `legacy_cef`, built only with the feature `legacy-cef` |
| `talus-bench` | Networked mTLS mesh, networked MPC gadgets, the end-to-end harness, and a coordinator/signer demo |

`acvp-vectors/` holds ML-DSA test vectors from the NIST ACVP-Server (JSON, public domain), used
by `crates/talus-core/tests/acvp.rs` to check the single-signer building blocks byte for byte.
See [acvp-vectors/README.md](acvp-vectors/README.md) for the source and the counts. The test
fails if the vectors are missing. The vectors ship with the repository, so anyone can run this
check offline with `cargo test --release -p talus-core --test acvp`; it is also part of
`cargo test-fast`.

The vectors cover the primitives through the internal interface (`verify_internal`,
`verify_with_mu`, key and signature decoding). The empty-context wrapper `verify` that the
demos and the harness call is not covered by them. All tests in this repository verify with
this crate's own verifier.

## Build and test

Requires a recent stable Rust toolchain (tested with rustc 1.98.1). The minimum supported Rust
version is 1.88 (`rust-version` in `Cargo.toml`).

```sh
cargo build --release
cargo test --workspace --release
```

There are two test tiers:

| Tier | Command | Scope | Time here (3 cores) |
|---|---|---|---|
| Fast | `cargo test-fast` (= `cargo test --release -p talus-core -p talus-mpc`) | 306 tests: ML-DSA building blocks, ACVP vectors, MPC protocol, signing in one process | about 70 s after the build |
| Full | `cargo test --workspace --release` | 439 tests: adds the `talus-bench` networked tests (localhost mTLS mesh) | about 13 min including the build (one build job) |

The tests of the coordinator/signer demo need the feature `legacy-cef` (see below).

Formatting is checked with `scripts/fmt.sh --check` (rustfmt on every file except the frozen paper
binaries, which must stay byte-identical; do not run `cargo fmt` on the whole workspace). CI also
fails on a clippy warning outside the frozen binaries and runs `cargo deny` and `cargo audit`.

Notes:

- Run the tests in **release mode**. Several `talus-bench` integration tests start a localhost
  mTLS mesh and spawn the demo binaries; in debug builds they are very slow.
- The networked tests need only localhost TCP, not internet access.
- Tests marked `#[ignore]` (exhaustive checks, tail probes, cost measurements) take minutes to
  hours. Run them with `cargo test --workspace --release -- --ignored`.

## Running the end-to-end harness

The harness lives in two binaries in `crates/talus-bench/src/bin/`:

- `e2e_v651_tags`: the networked ML-DSA-65 harness (|C| = 5, T = 3, signing quorum {1, 2, 3}).
- `e2e_v651_latency`: the same harness plus Round-1 timers and a `LATENCY-R1` output line.

The version-like file names and output labels (`V535 PARTY`, `V536-EXPORT`) are kept for
compatibility with existing result-parsing scripts.

Each party is a separate process. The script `scripts/e2e_localhost.sh` (POSIX shell; on Windows
use Git Bash) does a complete localhost run: it builds the binaries, creates a throw-away
fixture in a temporary directory, starts the five parties, and repeats with `--attempt 1, 2, ...`
until party 1 reports a verified signature (at most `MAX_ATTEMPTS`, default 10). It prints each
party's outcome and party 1's `prep_ms` / `prep_bytes`, and exits nonzero on failure.

```sh
scripts/e2e_localhost.sh
```

PowerShell and cmd do not run `.sh` files themselves; typing the path there returns at once
without running anything. On Windows, start the script from a Git Bash window, or pass it to Git
Bash explicitly from PowerShell:

```powershell
& "C:\Program Files\Git\bin\bash.exe" scripts/e2e_localhost.sh
```

`cargo e2e <switches>` runs one party (`e2e_v651_tags`) with the switches given.

What the script does, by hand:

```sh
cargo build --release

# Throw-away test PKI and certificate-bound committee config on ports from 47000.
# The directory "fixture" must not exist yet.
target/release/gen_bound_fixture_v441 fixture 47000 5

# Every party must sign the same message, with the same --seed and --attempt.
printf 'hello TALUS' > msg.txt
PIN=$(cat fixture/pin65.txt)

for i in 1 2 3 4 5; do
  target/release/e2e_v651_tags --profile os-model \
      --config fixture/talus65.toml --config-sha3 "$PIN" \
      --id $i --certs-dir fixture/p$i \
      --k 1536 --kn 1280 --ncheck nq --qmask --gate field --mask-mode dabit2 --bit-check agg \
      --msg-file msg.txt --ledger-dir ledger/p$i \
      --seed 1 --attempt 0 > party$i.log 2>&1 &
done
wait
grep -h 'PARTY' party*.log
```

`gen_bound_fixture_v441` writes `fixture/p<i>/` (per-party PEM files), `fixture/talus65.toml`
and its SHA3-256 pin `fixture/pin65.txt` (the frozen generator also writes an ML-DSA-44
fixture, which this version does not sign with). The switches above run
the full ML-DSA-65 size (1536 coordinates, 1280 nonce coefficients). `--profile os-model` uses
OS randomness for all private streams and requires `--ncheck nq --qmask`;
`--profile test-deterministic` is for tests only.

Each party prints a `V535 PARTY ...` result line. Most attempts end offline with
`ATTEMPT-REJECT` (the clearance bit was 0, about two attempts in three); if that happens, run
the loop again with `--attempt 1`, `--attempt 2`, and so on. In a signed attempt, party 1
(which aggregates) reports `SIGNED fips_verify=true`, parties 2 and 3 report `ROUND2-SENT`,
parties 4 and 5 report `not-in-S`, and a repeated request is refused (`REFUSED-REPLAY`).
`party1.log` then also holds a `V536-EXPORT` line with the public key, signature and message in
FIPS 204 encoding, for checking with an independent verifier.

Run `--help` for the remaining switches; most of them inject faults for negative tests.

The scripts that drove the paper's measurement batches (orchestration, analysis and the
independent verifier) are not in this repository.

### The networked binary on the library

`networked_party` (in `crates/talus-bench/src/bin/`) runs the same pipeline as `e2e_v651_tags`,
one process per party, but every protocol step is the library's (`talus_mpc::protocol`, driven by
`talus_mpc::attempt` and `talus_mpc::preprocessing`). It takes the same switches and prints the
same result lines. At 3-of-5 under the test profile its transcript and signature are byte for
byte those of the frozen harness (the harness golden test). The committee size and threshold come
from the configuration file (`[committee] parties`, `threshold`), the signing set from
`--signing-set` (default: the `T` smallest ids). It accepts ML-DSA-65 with a T-of-(2T-1)
committee for T in 2, 3, 5, 10, and refuses any other committee or level before it connects.

A default build (`cargo build --release -p talus-bench --bin networked_party`) runs only
`--profile os-model` on the measured configuration. The deterministic test profile, the test
variants and the test fixtures exist only in a build with the test-only feature
`test-deterministic`, which the features `fault-injection` and `raw-transcript` and
`--all-features` also turn on; such a binary is for tests only.

One signed attempt per committee, all parties as separate processes on one machine over
localhost (an AMD Ryzen 7 7800X3D, Windows 11), `--profile os-model`:

| Committee | Wall time of the signed attempt | Memory of all parties |
|---|---|---|
| 2-of-3 | 4.5 s | 140 MB |
| 5-of-9 | 13.1 s | 494 MB |
| 10-of-19 | 76.7 s | 2.5 GB |

These are single functional runs, not benchmarks; each exported signature verifies with the
crate's FIPS 204 verifier and fails on a changed message. Only the 3-of-5 committee matches the
configuration measured in the paper.

### Coordinator/signer demo

`setup`, `distributed_setup`, `distributed_coordinator` and `distributed_signer` are an older
demo of the library's former single-process path over mTLS (a coordinator and signers as
separate processes). It is built only with the feature `legacy-cef`
(`cargo build --release -p talus-bench --features legacy-cef`), as are its integration tests.
`setup` runs key generation and preprocessing for all parties in one process and writes each
party's state to disk, so the demo starts from a trusted setup. `distributed_setup` takes its
Beaver triples from a pool dealt with a public seed. They are not the end-to-end harness above.

## Benchmarks

The paper's measurements come from the networked harness above plus orchestration scripts that
are not in this repository. The commands below measure this repository's code on your machine;
their numbers are wall times of the reference implementation, not the paper's figures.

**Single process, one command.** The quick start takes the threshold and an iteration count and
prints the wall time and the bytes of every attempt:

```sh
cargo quickstart --t 3 --iter 10
```

All members run in one process, so these are costs of one machine running every member, not
networked latencies. One run per committee (`--seed 1`) on
an AMD Ryzen 7 7800X3D (Windows 11, Rust 1.98.1), measured while other programs kept the
machine at about 70 % CPU (expect lower times on an idle machine):

| Committee | Wall time per attempt | Payload bytes sent by one member per attempt | Expected total (3.2 attempts) | Attempts in this run |
|---|---|---|---|---|
| 2-of-3 | 3.8 s | 26.3 MB | 12 s | 1 (4.0 s) |
| 3-of-5 | 5.4 s | 49.0 MB | 17 s | 3 (16.8 s) |
| 5-of-9 | 11.2 s | 100.9 MB | 36 s | 10 (113.3 s) |
| 10-of-19 | 46.1 s | 284.2 MB | 148 s | 3 (148.8 s) |

10-of-19 needs about 2.5 GB of memory in one process. The seed decides how many attempts a run
takes (10 at 5-of-9 with this seed is an unlucky draw), so compare the expected totals.
The public key is 1952 B and the signature 3309 B (ML-DSA-65). An attempt that the clearance bit
rejects costs as much as one that signs; the expected number of attempts per signature is about
3.2 (see `scripts/bcc_rate.py`).

**Criterion.** `crates/talus-bench/benches/mpc_bench.rs` benchmarks one signing attempt (every
member's preprocessing and, when the clearance bit is 1, the online rounds) at ML-DSA-65 for
T = 2, 3, 5, 10 with a committee of n = 2T-1. Select one cell with a filter, since every
iteration takes seconds:

```sh
cargo bench -p talus-bench --bench mpc_bench -- protocol_attempt_65/T/3
```

Criterion's mean for one attempt here, under the same load: 3.6 s at T = 2, 5.3 s at T = 3,
11.2 s at T = 5 and 46 s at T = 10 (the T = 10 cell runs for about 9 minutes).

**Networked.** `scripts/e2e_localhost.sh` prints party 1's `prep_ms` and `prep_bytes` fields
for one localhost run of the five-party ML-DSA-65 harness. The full result lines, including
`gen_ms` / `gen_bytes` for the multi-party generation of triples and daBits, are in the party
logs.

Measured on localhost, one machine (an AMD Ryzen 7 7800X3D, Windows 11, other programs at about
8 % CPU), ML-DSA-65, means ± sd over the runs shown: `networked_party` from a default build,
`--profile os-model` with the switches of `scripts/e2e_localhost.sh`, one process per member
(pinned to 12 of the 16 logical CPUs), a fresh test PKI and one attempt per run:

| Committee | Preprocessing per run | Bytes sent by one member | Online round 1 | Online round 2 | Runs / signed |
|---|---|---|---|---|---|
| 2-of-3 | 2.20 ± 0.04 s | 26.3 MB | 7.6 ± 0.7 ms | 0.8 ± 0.5 ms | 12 / 7 |
| 3-of-5 | 2.94 ± 0.04 s | 49.0 MB | 12.4 ± 1.4 ms | 0.8 ± 0.5 ms | 20 / 8 |
| 5-of-9 | 5.44 ± 0.07 s | 101.0 MB | 22.3 ± 4.1 ms | 2.3 ± 1.3 ms | 14 / 3 |
| 10-of-19 | 23.5 ± 3.2 s | 284.4 MB | 58.1 ± 4.0 ms | 4.6 ± 2.8 ms | 12 / 8 |

Preprocessing is party 1's `gen_ms + prep_ms` (generation of triples and daBits, then the
attempt's offline step); bytes are `gen_bytes + prep_bytes`, the largest over the members; the
online rounds are party 1's `round1_ms` and `round2_ms` on the signed runs (round 1 includes the
fsync of the one-use ledger entry). At 10-of-19, 19 processes share 12 CPUs: the slowest
member's preprocessing is 30.6 ± 0.4 s, and all members together peak at about 2.6 GB of memory.
Control: the frozen harness `e2e_v651_tags` at 3-of-5, run alternately with `networked_party`
in the same session, gave 3.49 ± 0.05 s, 49.0 MB, 12.6 ± 1.2 ms and 1.15 ± 0.35 ms (20 runs,
10 signed). Localhost has no network delay.

**Clearance pass rate.** `python scripts/bcc_rate.py` prints the BCC pass rate per level in the
uniform-w model (closed form `(1 - 2*beta/alpha)^(k*256)`: 0.4321, 0.3166 and 0.3912 for
ML-DSA-44, -65 and -87, plus the exact value under FIPS 204 `Decompose`). With
`--mc TRIALS --seed S` it adds a Monte Carlo check and exits nonzero if they disagree. These
are model rates, not measured protocol acceptance rates. The Rust counterpart is the test
`cargo test --release -p talus-core test_bcc_rate_statistical`.

## Security

See [SECURITY.md](SECURITY.md) for how to report a problem.

## Acknowledgements

We thank Guilhem Niot and Sunghyeon Jo for their analyses of earlier versions. Niot's note
([ePrint 2026/1386](https://eprint.iacr.org/2026/1386)) analysed arXiv v1-v2: its two
key-recovery attacks exploit Feldman commitments, which v4 removed, and the leakage on `s2` it
identifies is bounded by the assumption and the per-key signature cap listed under
[Limits](#limits). Jo reported a cross-group nonce-reuse attack on v4, which v5 closed by binding
each preprocessed entry to one signing group. The project history is on
[talus-pqc.org](https://talus-pqc.org/#updates).

## Citation

```bibtex
@misc{kao2026talus,
  author        = {Leo Kao and Raymond Chang},
  title         = {{TALUS}: Threshold {ML-DSA} via Boundary Clearance},
  year          = {2026},
  eprint        = {2603.22109},
  archivePrefix = {arXiv},
  url           = {https://arxiv.org/abs/2603.22109}
}
```

## License

Copyright 2026 Codebat Technologies Inc. Licensed under the Apache License, Version 2.0; see
[LICENSE](LICENSE).

Developed at [Codebat Technologies](https://codebat.ai). Project site:
[talus-pqc.org](https://talus-pqc.org).

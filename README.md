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
cargo run --release --example quickstart
```

This runs everything in one process with simulated parties (no network, no fixture): the
dealer-free key-generation protocol for a 3-of-5 committee at ML-DSA-65 (this process computes
every party's part), preprocessing attempts until one passes the clearance check, the two
online rounds for a fixed message, and verification with the crate's FIPS 204 verifier.
Round 1 checks the commitment to the `w1` that preprocessing stored, and all echo digests are
computed in this process, so here that check cannot fail. Other settings:
`-- --t 2 --n 3 --level 44` (levels 44, 65, 87; `n >= 2t-1`). Output of one run (3 cores;
set `RAYON_NUM_THREADS` to limit cores):

```text
TALUS quick start (one process, simulated parties, no network)
  parameters : ML-DSA-65, threshold T = 3, committee n = 5
  rng        : ChaCha20 seeded from OS entropy
  message    : "hello TALUS"
[keygen]     dealer-free DKG done; public key 1952 bytes (0.4 s)
             signing quorum S = [1, 2, 3]
[preprocess] attempt 1: failed clearance, discarded (0.0 s)
[preprocess] attempt 2: failed clearance, discarded (0.0 s)
[preprocess] attempt 3: failed clearance, discarded (0.0 s)
[preprocess] attempt 4: passed clearance (12.3 s)
[online]     round 1 done: w1 opened and checked, echo digests agree
[online]     round 2 done: 3 partial responses aggregated (0.0 s)
             preprocessing wall time for this entry: 12.3 s
[result]     signature 3309 bytes (FIPS 204 encoding)
             verify: accepted
             tampered message: rejected
             preprocessing attempts: 4 raw, 0 online rejection(s)
             total wall time: 12.7 s
```

Times are wall time of this single-process simulation, not networked latency. To save time,
the simulation decides each candidate in plaintext first and runs the simulated multi-party
preprocessing only for the one that passes, so failed attempts look instant. In a real
deployment every candidate goes through the full offline computation. The networked harness
is described [below](#running-the-end-to-end-harness).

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
unmodified FIPS 204 verifier**. ML-DSA-44, -65 and -87 are supported.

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
- **What the code runs.** `talus-core` and `talus-mpc` simulate all parties in one process.
  Several steps there are semi-honest or shortcut: Beaver triples are dealt in-process,
  multiplications in daBit and key generation are not checked, `w1` is reconstructed in the
  clear and re-shared, and failing candidates are rejected by a plaintext pre-check. Checks
  against misbehaving parties run between separate processes only in the networked harness
  (nonce range check, checked openings, verified triples and daBits, commitment echo, durable
  ledger), and no proof covers them.
- **Not maliciously secure as implemented.** Several MPC gates are only semi-honest secure, and
  the code does not deliver full malicious security or identifiable abort. The implemented
  checks detect: an opening share off the sharing polynomial (checked openings abort), a nonce
  coefficient outside its range (harness), errors in the generated triples and daBits
  (harness), an equivocated or altered `w1` row reveal (harness), coordinator equivocation on
  the echoed values, nonce reuse (ledger), and any bad partial response, which makes the
  mandatory final verification fail. None of these identifies the party at fault.

## Test-only parts

In the networked harness the network traffic and each party's computation are real: every
party is a separate process on an mTLS mesh. However, the harness signs with a **fixed test
key**: `dealer_free_keygen` run with a fixed public seed in every process. Anyone can derive
that secret key from this source, so every signature the harness produces is under a publicly
derivable key. Every process computes all five key shares itself; the harness does not run key
generation between the parties, and it therefore does not demonstrate key-share isolation.
That is acceptable for a benchmark and for nothing else.

The library and the quick start compute all parties in one process. The quick start decides
failing candidates in plaintext, and its Round-1 consistency check cannot fail there.

In the harness, Beaver triples and daBits are generated by the five parties over the mesh
before each attempt, not by a dealer. Triples come from double sharings with a public-coin
product check. daBits come from three supplier parties, with audit, bucket and aggregate
checks, and are combined by XOR. This generator is not part of the paper's analysis, and its
privacy and malicious security are not tested. The non-default test variants
(`--mask-mode five`, `--ncheck masked` or `dp`) still use a party-1 daBit dealer and seeded
triple pools; `--profile os-model` refuses them. Production distributed key generation, a
corrupt coalition, and deployment-grade setup, storage and networking are not covered either.

The demo binaries can derive party identity keys from public data (`--test-identities`), and
`gen_certs` / `gen_bound_fixture_v441` create a throw-away TLS PKI. None of these is a
deployment trust model.

## Repository layout

| Crate | Contents |
|---|---|
| `talus-core` | Ring arithmetic, ML-DSA building blocks, the BCC predicate, a plaintext CEF reference used by tests, Shamir sharing |
| `talus-mpc` | The MPC protocol as a single-process reference (all parties simulated in one process): dealer-free key generation, preprocessing, conversion and clearance on shares, two-round signing, nonce ledger |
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

Requires a recent stable Rust toolchain (tested with rustc 1.98.1).

```sh
cargo build --release
cargo test --workspace --release
```

There are two test tiers:

| Tier | Command | Scope | Time here (3 cores) |
|---|---|---|---|
| Fast | `cargo test-fast` (= `cargo test --release -p talus-core -p talus-mpc`) | 205 tests: ML-DSA building blocks, ACVP vectors, MPC protocol | about 40 s after the build |
| Full | `cargo test --workspace --release` | adds the `talus-bench` networked tests (localhost mTLS mesh, demo binaries) | about 9 min including the build |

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
and its SHA3-256 pin `fixture/pin65.txt` (and the same for ML-DSA-44). The switches above run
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

### Coordinator/signer demo

`setup`, `distributed_setup`, `distributed_coordinator` and `distributed_signer` are an older
demo of the library API over mTLS (a coordinator and signers as separate processes). `setup`
runs key generation and preprocessing for all parties in one process and writes each party's
state to disk, so the demo starts from a trusted setup. `distributed_setup` takes its Beaver
triples from a pool dealt with a public seed. They are
exercised by the `talus-bench` integration tests. They are not the end-to-end harness above.

## Benchmarks

The paper's measurements come from the networked harness above plus orchestration scripts that
are not in this repository. The commands below measure this repository's code on your machine;
their numbers are wall times of the reference implementation, not the paper's figures.

**Single process, one command.** The quick start example takes the committee shape, the level
and an iteration count, and prints mean wall times over the signatures:

```sh
cargo quickstart --t 3 --n 5 --level 65 --iter 10
```

It reports raw preprocessing attempts per signature, preprocessing time per signature, the
passing attempt alone, and the in-process online rounds. All parties run in one process, so
these are simulation costs, not networked latencies (see the note under Quick start about
rejected attempts).

Results of `cargo quickstart --t 3 --n 5 --level L --iter 5` on an AMD Ryzen 7 7800X3D,
Windows 11, Rust 1.98.1, with three worker threads (`RAYON_NUM_THREADS=3`):

| Level | Public key | Signature | One preprocessing run | Runs per signature (mean of 5) | Online rounds 1-2 (in process) |
|---|---|---|---|---|---|
| ML-DSA-44 | 1312 B | 2420 B | 6.8 s | 3.0 | 0.3 ms |
| ML-DSA-65 | 1952 B | 3309 B | 9.9 s | 3.2 | 0.5 ms |
| ML-DSA-87 | 2592 B | 4627 B | 13.5 s | 2.4 | 0.7 ms |

Online signing is always two rounds. The online column excludes the network; a deployment adds
two network round trips. In this simulation a failing preprocessing run is decided directly and
costs almost nothing, so only the passing run is timed; in a deployment every run costs the full
time shown. The expected number of runs per signature is about 2.3, 3.2 and 2.6 for the three
levels (see `scripts/bcc_rate.py`).

**Criterion.** `crates/talus-bench/benches/mpc_bench.rs` benchmarks the same two steps for
T = 2, 3, 5, 10, 20 with a committee of n = 2T-1 at each level. Select one cell with a filter,
since every preprocessing iteration takes seconds (the second command below ran for about
2.5 minutes here on 3 cores):

```sh
cargo bench -p talus-bench --bench mpc_bench -- mpc_online_sign_65/T/3
cargo bench -p talus-bench --bench mpc_bench -- mpc_preprocess_65/T/3
```

**Networked.** `scripts/e2e_localhost.sh` prints party 1's `prep_ms` and `prep_bytes` fields
for one localhost run of the five-party ML-DSA-65 harness. The full result lines, including
`gen_ms` / `gen_bytes` for the multi-party generation of triples and daBits, are in the party
logs.

**Clearance pass rate.** `python scripts/bcc_rate.py` prints the BCC pass rate per level in the
uniform-w model (closed form `(1 - 2*beta/alpha)^(k*256)`: 0.4321, 0.3166 and 0.3912 for
ML-DSA-44, -65 and -87, plus the exact value under FIPS 204 `Decompose`). With
`--mc TRIALS --seed S` it adds a Monte Carlo check and exits nonzero if they disagree. These
are model rates, not measured protocol acceptance rates. The Rust counterpart is the test
`cargo test --release -p talus-core test_bcc_rate_statistical`.

## Security

See [SECURITY.md](SECURITY.md) for how to report a problem.

## Acknowledgements

We thank Guilhem Niot and Sunghyeon Jo for their analyses of earlier versions. Niot's
key-recovery attacks ([ePrint 2026/1386](https://eprint.iacr.org/2026/1386)) target the first
design; from arXiv v4 on, key generation and nonce handling no longer publish the invertible
values those attacks use, and the remaining leakage is covered by the assumption and the per-key
signature cap listed under [Limits](#limits). Jo reported a cross-group nonce-reuse attack on v4,
closed in v5 by binding each preprocessed entry to one signing group. The project history is on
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

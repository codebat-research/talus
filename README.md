# TALUS: Threshold ML-DSA via Boundary Clearance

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

```sh
cargo run --release --example quickstart
```

This runs everything in one process with simulated parties (no network, no fixture):
dealer-free key generation for a 3-of-5 committee at ML-DSA-65, preprocessing attempts until
one passes the clearance check, the two online rounds for a fixed message, and verification
with the crate's FIPS 204 verifier. Other settings: `-- --t 2 --n 3 --level 44` (levels 44, 65,
87; `n >= 2t-1`). Output of one run (3 cores; set `RAYON_NUM_THREADS` to limit cores):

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

Times are wall time of this single-process simulation, not networked latency. Failed attempts
look instant because the simulation rejects them with a plaintext shortcut; in a deployment
each attempt costs the full offline MPC. The networked harness is described
[below](#running-the-end-to-end-harness).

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

## Test-only parts

The end-to-end harness signs with a **fixed test key**: `dealer_free_keygen` run with a fixed
public seed in every process. Anyone can derive that secret key from this source, so every
signature the harness produces is under a publicly derivable key. That is acceptable for a
benchmark and for nothing else.

In the harness, daBits and Beaver triples come from a labelled **test source** (party 1 deals
the daBits). The privacy and malicious security of that correlated-randomness generation are
not tested. Production distributed key generation, a corrupt coalition, and deployment-grade
setup, storage and networking are not covered either.

The demo binaries can derive party identity keys from public data (`--test-identities`), and
`gen_certs` / `gen_bound_fixture_v441` create a throw-away TLS PKI. None of these is a
deployment trust model.

## Repository layout

| Crate | Contents |
|---|---|
| `talus-core` | Ring arithmetic, ML-DSA building blocks, BCC, CEF (carry elimination), Shamir sharing, nonce DKG |
| `talus-mpc` | The MPC protocol: dealer-free key generation, preprocessing, conversion and clearance on shares, two-round signing, nonce ledger |
| `talus-bench` | Networked mTLS mesh, networked MPC gadgets, the end-to-end harness, and a coordinator/signer demo |

`acvp-vectors/` holds ML-DSA test vectors from the NIST ACVP-Server (JSON, public domain), used
by `crates/talus-core/tests/acvp.rs` to check the single-signer building blocks byte for byte.
See [acvp-vectors/README.md](acvp-vectors/README.md) for the source and the counts. The test
fails if the vectors are missing.

## Build and test

Requires a recent stable Rust toolchain (tested with rustc 1.98.1).

```sh
cargo build --release
cargo test --workspace --release
```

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

Each party is a separate process. A localhost run with five parties (POSIX shell; on Windows
use Git Bash):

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
demo of the library API over mTLS (a coordinator and signers as separate processes). They are
exercised by the `talus-bench` integration tests. They are not the end-to-end harness above.

## Security

See [SECURITY.md](SECURITY.md) for how to report a problem.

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

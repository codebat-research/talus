# Changelog

## [Unreleased]

The protocol measured in the paper now runs in the library, not only in the frozen harness.

- `talus-mpc`: every step of a signing attempt (verified Beaver triples and daBits, each
  member's nonce contribution with its range check, full-field masks, the masked opening, the
  exact FIPS 204 decomposition on shares, the clearance bit, the entry and the two online rounds)
  runs one party per call over a `Transport`, driven by `talus_mpc::attempt`. `talus_mpc::local`
  runs a whole committee in one process, one thread per member.
- Supported: ML-DSA-65 with `(n, T)` = (3, 2), (5, 3), (9, 5) and (19, 10). Other committees
  are refused up front. **ML-DSA-44 and ML-DSA-87 are no longer supported** in this version and
  are refused up front. Only (5, 3) matches the paper's measured configuration.
- Quick start (`cargo quickstart`): every attempt runs the full protocol; options `--t`,
  `--seed`, `--iter` (and `--n`, which must be `2T - 1`). A refused committee or level exits
  with status 2.
- `talus-bench`: new binary `networked_party`, one member per process over the mTLS mesh, on
  the library's steps; at 3-of-5 its transcript and signature match the frozen harness byte for
  byte. A default build runs only `--profile os-model`; the test profile and test variants need
  the test-only feature `test-deterministic`. `mpc_bench` now benchmarks one signing attempt
  (`protocol_attempt_65/T/<T>`).
- Faster preprocessing: the daBit check now evaluates its aggregate with precomputed tables
  instead of one full field multiplication per bit, which removes about a second and a half
  per preprocessing run at (5, 3). Transcripts, signatures and outputs are unchanged.
- The former single-process path (`talus_mpc::legacy_cef`) and the coordinator/signer demo are
  built only with the feature `legacy-cef`.
- Minimum supported Rust version 1.88 (`rust-version`). CI now fails on formatting
  (`scripts/fmt.sh`) and on clippy warnings outside the frozen binaries, and runs `cargo deny`,
  `cargo audit`, the goldens and the negative-test matrix.

## [0.1.0] - 2026-12-06

First public release of the research prototype that accompanies arXiv:2603.22109.

- `talus-core`: ring arithmetic, ML-DSA building blocks (checked against NIST ACVP vectors),
  the BCC predicate, a plaintext CEF reference used by tests, Shamir sharing.
- `talus-mpc`: two-online-round threshold ML-DSA with a `2T-1` preprocessing committee and a
  `T`-member quorum (single-process reference).
- `talus-bench`: mTLS mesh, networked MPC gadgets, the end-to-end harness used for the paper's
  measurements (`e2e_v651_tags`, `e2e_v651_latency`), and a coordinator/signer demo.

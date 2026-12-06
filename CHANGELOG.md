# Changelog

## [0.1.0] - 2026-12-06

First public release of the research prototype that accompanies arXiv:2603.22109.

- `talus-core`: ring arithmetic, ML-DSA building blocks (checked against NIST ACVP vectors),
  the BCC predicate, a plaintext CEF reference used by tests, Shamir sharing.
- `talus-mpc`: two-online-round threshold ML-DSA with a `2T-1` preprocessing committee and a
  `T`-member quorum (single-process reference).
- `talus-bench`: mTLS mesh, networked MPC gadgets, the end-to-end harness used for the paper's
  measurements (`e2e_v651_tags`, `e2e_v651_latency`), and a coordinator/signer demo.

# Contributing to TALUS

TALUS is a research prototype. Issues and pull requests are welcome; please report suspected
vulnerabilities privately as described in [SECURITY.md](SECURITY.md), not in a public issue.

## Getting started

```bash
git clone https://github.com/codebat-research/talus.git
cd talus
cargo quickstart                     # one-process demo (see README, Quick start)
cargo test-fast                      # talus-core + talus-mpc
cargo test --workspace --release     # full suite, including networked tests
```

## Minimum supported Rust version

The minimum supported Rust version (MSRV) is **1.88** (`rust-version` in `Cargo.toml`; the code
uses `<[T]>::as_chunks`, stable since 1.88). CI builds and tests the workspace with 1.88 (job
`msrv`) and with the latest stable release.

## Before submitting a pull request

```bash
scripts/fmt.sh --check                          # formatting (not `cargo fmt`, see below)
cargo clippy --workspace --release --all-targets
cargo test --workspace --release
cargo test --workspace --release -- --ignored   # exhaustive tests (slow)
```

CI also runs `cargo deny check bans licenses sources` (configuration in `deny.toml`) and
`cargo audit`.

If your change touches the protocol, also run these, one at a time:

```bash
cargo test --release -p talus-bench --test frozen_files    # the frozen paper binaries are unchanged
scripts/check_golden.sh --all                               # harness and library goldens
cargo test --release -p talus-bench --test harness_negative -- --ignored --nocapture --test-threads 1
```

A golden file is re-recorded (`scripts/check_golden.sh --record`) only for an intended change,
in its own commit, with the diff reviewed line by line.

## Code standards

These apply to every change. The layout and the map from protocol steps to files are in
[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

1. **Every public item answers three questions in its doc comment.** What it does. How to use
   it: inputs, outputs, and when it fails. How it works: the main idea, with a pointer to the
   paper section where it helps. History ("was X, now Y", version tags) belongs in git, not in
   comments.
2. **One module, one job, named after that job**, e.g. `decompose.rs`, `clearance.rs`,
   `online/round1.rs`. No version numbers in new file, module or function names.
3. **The layout follows the protocol.** Each protocol step has a module of the same name. Keep
   the table of protocol steps, files and main functions in `docs/ARCHITECTURE.md` current when
   you add, move or rename a step.
4. **Short functions, shallow nesting.** A function longer than one screen (about 50-80 lines)
   is split. Nesting goes at most three levels deep.
5. **Spell it out rather than be clever.** One step per line, and name the intermediate
   results. If performance really needs dense code, a comment next to it says why.
6. **No magic numbers.** Every constant is named, and its source is given: the FIPS 204
   parameter, a derivation in the security analysis, or a measured tuning value.
7. **Tests stay out of protocol code.** Fault injection happens only through the
   `FaultInjector` interface (`talus_mpc::testing`). Protocol functions contain no
   `if cheat == ...` branches.

### Layer boundaries

- `talus-core`: ML-DSA primitives, parameter sets, field and ring arithmetic, Shamir sharing.
  It depends on nothing else in the workspace. No MPC, no I/O.
- `talus-mpc::protocol`: the protocol steps (bank generation, nonce, masks, masked opening,
  exact decomposition, clearance, bridge, entry, online rounds, aggregation). It talks to other
  parties only through `Transport` and changes behaviour for tests only through
  `FaultInjector`.
- `Transport` implementations are the only code that opens sockets or reads certificates.
- `talus-mpc::testing`: the `FaultInjector` trait and `NoFaults`, compiled only with the
  `fault-injection` feature (and in the crate's unit tests). Injectors that change behaviour
  live in tests and in test binaries. Never enable the feature for a production binary.
- `talus-bench`: thin binaries and benchmarks. **No protocol logic in binaries**: they parse
  arguments, load configuration, call `talus-mpc`, and print results.
- **No hard-coded `(n, T)`.** Committee size, threshold, signing set and the choice of daBit
  suppliers come from configuration or are derived by rule, never from constants such as
  `NP = 5` or a fixed `[1, 2, 3]`. Reject unsupported values up front with a clear error.

### Frozen files

These reproduce the paper's measurements and must stay byte-identical below their headers.
Never edit them; put new code next to them.

- `crates/talus-bench/src/bin/e2e_v651_tags.rs`
- `crates/talus-bench/src/bin/e2e_v651_latency.rs`
- `crates/talus-bench/src/bin/gen_bound_fixture_v441.rs`
- `crates/talus-bench/src/bin/v584/consts.rs` (included by the two harness binaries)

Their SHA-256 values are in `tests/frozen_hashes.txt`, checked by
`cargo test --release -p talus-bench --test frozen_files`.

### Commits

- One step per commit. Do not combine a restructure and a behaviour change in one commit.

## Code style

- Code is formatted with `rustfmt` (max_width = 100) through `scripts/fmt.sh`, which skips the
  frozen paper binaries (`tests/frozen_hashes.txt`) and the verbatim frozen copies in
  `crates/talus-bench/tests/frozen_*/`; these must stay byte-identical, so do not run
  `cargo fmt` on the whole workspace.
- Clippy reports no warning outside the frozen binaries; CI fails on a new one. Where a lint does
  not fit (for example an index that names a coordinate of several arrays), allow it at the
  function with a one-line reason.
- `talus-core` and `talus-mpc` forbid `unsafe` code (`#![forbid(unsafe_code)]`). The end-to-end
  harness binaries in `talus-bench` use a small amount of `unsafe` (carry-less multiply
  intrinsics, process statistics via Win32 on Windows); do not add more without a reason.
- Prefer returning `Result` from public APIs.
- Secret key types must implement `Zeroize + Drop`.
- Use constant-time operations for security-sensitive comparisons.

## Testing

- Unit tests live in each module's `#[cfg(test)]` block.
- Exhaustive boundary tests are marked `#[ignore]` (not run in CI).
- ACVP test vectors are checked in `crates/talus-core/tests/acvp.rs`.

## License

By contributing, you agree that your contributions will be licensed under Apache-2.0.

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

## Before submitting a pull request

```bash
cargo clippy --workspace --release
cargo test --workspace --release
cargo test --workspace --release -- --ignored   # exhaustive tests (slow)
```

## Code style

- New code should follow `rustfmt` defaults (max_width = 100); most existing files are not yet
  formatted, so do not reformat unrelated code.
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

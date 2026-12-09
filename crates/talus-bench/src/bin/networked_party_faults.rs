//! `networked_party` with the test fault switches that act through the library's
//! `FaultInjector` (`talus_mpc::testing`).
//!
//! **What.** The same pipeline, arguments and output lines as `networked_party`; in addition it
//! accepts the switches that install a fault injector in a library step (`--chunk-cheat`,
//! `--agg-fault`, `--conversion-fault`). `networked_party` refuses them in every build.
//!
//! **How to use.** Build with `cargo build --release --features fault-injection --bin
//! networked_party_faults`; Cargo skips this binary without the feature (`required-features`
//! in `Cargo.toml`). The negative matrix runs it for `TALUS_PARTY_BINARY=networked_party` when
//! the tests are built with the feature. Never deploy it.
//!
//! **How it works.** It compiles `networked_party.rs` as a module and calls its `main`; that
//! file accepts the switches only when it is compiled into this binary (`CARGO_BIN_NAME`) with
//! the feature.

#[path = "networked_party.rs"]
mod party;

fn main() -> anyhow::Result<()> {
    party::main()
}

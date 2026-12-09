//! Generate the TEST-ONLY PKI (CA + coordinator + signer certificates) used by
//! the distributed reference's mutual-TLS channels.
//!
//! TEST-ONLY: the certificates emitted here are for running and smoke-testing
//! the reference on localhost. A real deployment supplies its own certificates
//! and keys (see `talus_bench::tls`).

use std::path::PathBuf;

use anyhow::Result;
use clap::Parser;

use talus_bench::tls;

#[derive(Parser, Debug)]
#[command(
    name = "gen_certs",
    about = "Generate a TEST-ONLY mTLS PKI for the TALUS distributed reference"
)]
struct Cli {
    /// Output directory for the PEM files (created if it does not exist).
    #[arg(long, default_value = "certs")]
    out: PathBuf,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    tls::generate_test_pki(&cli.out)?;
    println!(
        "Wrote TEST-ONLY PKI to {} (CA + signer + coordinator).",
        cli.out.display()
    );
    println!(
        "These certificates are for the reference harness only; do NOT use them in production."
    );
    Ok(())
}

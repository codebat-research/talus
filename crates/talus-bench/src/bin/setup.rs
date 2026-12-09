//! TALUS distributed experiment setup tool.
//!
//! Usage: setup --threshold 3 --parties 5 --output ./state/ [--level 65]

use anyhow::{Context, Result};
use clap::Parser;
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use std::fs;
use std::path::{Path, PathBuf};

use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
use talus_mpc::{keygen::dealer_free_keygen, legacy_cef::preprocess::batch_preprocess_mpc};

#[derive(Parser, Debug)]
#[command(name = "setup", about = "Generate TALUS keys and preprocessing state")]
struct Cli {
    #[arg(short = 't', long, default_value_t = 3)]
    threshold: usize,

    #[arg(short = 'n', long, default_value_t = 5)]
    parties: usize,

    #[arg(short = 'o', long, default_value = "./state")]
    output: PathBuf,

    #[arg(short = 's', long, default_value_t = 42)]
    seed: u64,

    #[arg(long, default_value_t = 20)]
    batch: usize,

    /// ML-DSA security level: 44, 65, or 87
    #[arg(short = 'l', long, default_value_t = 65)]
    level: u32,
}

fn write_file(path: &Path, data: &[u8]) -> Result<()> {
    fs::write(path, data).with_context(|| format!("Failed to write {}", path.display()))
}

fn run_setup<P: MlDsaLevel>(cli: &Cli) -> Result<()> {
    fs::create_dir_all(&cli.output)
        .with_context(|| format!("Failed to create output dir: {}", cli.output.display()))?;

    println!(
        "Generating T={}, N={} keys (seed={}, level={}) ...",
        cli.threshold, cli.parties, cli.seed, cli.level
    );

    // Reject a committee the library CEF path cannot preprocess for, before generating keys.
    talus_mpc::legacy_cef::check_library_params::<P>(cli.threshold, cli.parties)
        .map_err(anyhow::Error::new)?;

    let mut rng = ChaCha20Rng::seed_from_u64(cli.seed);
    let (coordinator, signers) = dealer_free_keygen::<P>(cli.threshold, cli.parties, &mut rng);

    let coord_path = cli.output.join("coordinator.bin");
    let coord_bytes =
        bincode::serialize(&coordinator).context("Failed to serialize coordinator")?;
    write_file(&coord_path, &coord_bytes)?;
    println!("  Saved coordinator state -> {}", coord_path.display());

    for signer in &signers {
        let signer_path = cli.output.join(format!("signer_{}.bin", signer.party_id));
        let signer_bytes = bincode::serialize(signer).context("Failed to serialize signer")?;
        write_file(&signer_path, &signer_bytes)?;
        println!(
            "  Saved signer {} state -> {}",
            signer.party_id,
            signer_path.display()
        );
    }

    let signing_set: Vec<u32> = (1..=(cli.threshold as u32)).collect();
    println!(
        "\nRunning preprocessing for signing set {:?} (batch={}) ...",
        signing_set, cli.batch
    );

    let nonces = batch_preprocess_mpc::<P>(&coordinator, &signing_set, cli.batch, &mut rng);

    if nonces.is_empty() {
        anyhow::bail!(
            "No BCC-passing nonces produced from batch of {}.",
            cli.batch
        );
    }

    println!(
        "  BCC pass rate: {}/{} ({:.1}%)",
        nonces.len(),
        cli.batch,
        100.0 * nonces.len() as f64 / cli.batch as f64
    );

    // storage export: each consumer gets its own projection in its own directory
    // (coordinator: no nonce share; signer <pid>: only its own share). The replicated
    // all-shares entry is no longer written: it let any signer recover the key.
    let coord_dir = cli.output.join("coordinator_nonces");
    fs::create_dir_all(&coord_dir)
        .with_context(|| format!("Failed to create {}", coord_dir.display()))?;
    for &pid in &signing_set {
        let d = cli.output.join(format!("signer_{pid}_nonces"));
        fs::create_dir_all(&d).with_context(|| format!("Failed to create {}", d.display()))?;
    }
    for (i, nonce) in nonces.iter().enumerate() {
        let name = format!("nonce_{}.bin", i);
        let coord_bytes = bincode::serialize(&nonce.export_for_coordinator())
            .context("Failed to serialize coordinator nonce export")?;
        write_file(&coord_dir.join(&name), &coord_bytes)?;
        for &pid in &signing_set {
            let export = nonce
                .export_for_signer(pid)
                .with_context(|| format!("nonce {i}: no share for signer {pid}"))?;
            let bytes =
                bincode::serialize(&export).context("Failed to serialize signer nonce export")?;
            write_file(
                &cli.output.join(format!("signer_{pid}_nonces")).join(&name),
                &bytes,
            )?;
        }
    }
    println!(
        "  Saved {} nonces per consumer (coordinator_nonces/, signer_<id>_nonces/ for {:?})",
        nonces.len(),
        signing_set
    );

    println!(
        "\nDone. Generated T={}, N={}, saved {} nonces to {}",
        cli.threshold,
        cli.parties,
        nonces.len(),
        cli.output.display()
    );
    Ok(())
}

fn main() -> Result<()> {
    // Explicit large stack: see `talus_bench::big_stack`.
    talus_bench::big_stack::run(real_main)
}

fn real_main() -> Result<()> {
    let cli = Cli::parse();

    if cli.threshold < 1 || cli.threshold > cli.parties {
        anyhow::bail!(
            "Threshold {} must be in [1, {}]",
            cli.threshold,
            cli.parties
        );
    }

    match cli.level {
        44 => run_setup::<MlDsa44>(&cli),
        65 => run_setup::<MlDsa65>(&cli),
        87 => run_setup::<MlDsa87>(&cli),
        _ => anyhow::bail!("Unsupported ML-DSA level {}. Use 44, 65, or 87.", cli.level),
    }
}

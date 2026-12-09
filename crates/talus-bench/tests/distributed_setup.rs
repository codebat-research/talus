//! Integration test for the `distributed_setup` binary:
//! spawn `n` committee parties as SEPARATE OS processes and check they jointly run
//! the networked preprocess (nonce-DKG + a CEF coordinate) over real mutual-TLS to
//! success. This is the cross-process counterpart of the in-process unit
//! tests: it exercises the whole mesh + CEF stack across process boundaries.
//!
//! Every party is driven by the SAME unified deployment config (`talus.toml`,
//! [`talus_bench::net_config`]); the only per-node argument is `--id`.

mod common;

use std::process::{Command, Stdio};

/// Five parties (n=5, T=3 — the honest-majority minimum) each run the
/// `distributed_setup` binary as their own process; every one must establish the
/// mesh, run the networked nonce-DKG + one byte-exact CEF coordinate, and exit 0.
#[test]
fn distributed_setup_five_processes_over_tls() {
    let (n, t) = (5u32, 3u32);
    let workdir = std::env::temp_dir().join(format!("talus_dsetup_it_{}", std::process::id()));
    let certs = workdir.join("certs");
    std::fs::create_dir_all(&workdir).expect("workdir");
    talus_bench::tls::generate_test_pki(&certs).expect("test PKI");

    // A per-run port base (derived from the pid) to avoid collisions across
    // concurrent test binaries; party k listens on 127.0.0.1:port_base + k.
    let port_base: u16 = common::free_port_base(40_000, 60_000, 6);

    // ── the ONE unified config, shared by every node (id supplied per-node) ──
    let mut toml = String::new();
    toml.push_str("[committee]\n");
    toml.push_str(&format!(
        "parties = {n}\nthreshold = {t}\nlevel = \"ML-DSA-44\"\n"
    ));
    for k in 1..=n {
        toml.push_str(&format!(
            "[[peers]]\nid = {k}\naddr = \"127.0.0.1:{}\"\n",
            port_base + k as u16
        ));
    }
    toml.push_str("[tls]\n");
    // TOML literal (single-quoted) string: takes the path verbatim, so Windows
    // backslashes are not misread as escapes (`\U...` etc.).
    toml.push_str(&format!("certs_dir = '{}'\n", certs.to_str().unwrap()));
    toml.push_str("[liveness]\nround_timeout_secs = 60\n");
    let config = workdir.join("talus.toml");
    std::fs::write(&config, &toml).expect("write config");

    let bin = env!("CARGO_BIN_EXE_distributed_setup");
    let mut children = Vec::new();
    for id in 1..=n {
        let child = Command::new(bin)
            .args([
                "--config",
                config.to_str().unwrap(),
                "--id",
                &id.to_string(),
                "--coords",
                "1",
                "--seed",
                "777",
                "--test-identities",
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn distributed_setup");
        children.push(child);
    }

    let mut ok = 0u32;
    for child in children {
        let out = child.wait_with_output().expect("wait party");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "a party exited non-zero.\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(stdout.contains(" OK "), "party output missing OK: {stdout}");
        ok += 1;
    }
    assert_eq!(ok, n, "every party must complete");

    let _ = std::fs::remove_dir_all(&workdir);
}

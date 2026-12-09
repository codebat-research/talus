//! Freeze check: the paper's measured binaries must not change.
//!
//! `tests/frozen_hashes.txt` (at the workspace root) lists, per frozen file, the SHA-256 of
//! the whole file and the SHA-256 of the code below the frozen-file header. Hashes are taken
//! over the file with CRLF normalised to LF, so the result does not depend on git's
//! `core.autocrlf`. A mismatch means a frozen file was edited: revert the edit, and put new
//! code next to the frozen file instead (CONTRIBUTING.md, "Frozen files").

use std::path::{Path, PathBuf};

const HEADER_END: &[u8] = b"// ---- end of frozen-file header ----\n";

/// The paper's measured binaries, in `crates/talus-bench/src/bin`.
const FROZEN_BINARIES: [&str; 3] = [
    "e2e_v651_tags.rs",
    "e2e_v651_latency.rs",
    "gen_bound_fixture_v441.rs",
];
/// Files the frozen binaries `include!` (`v584/consts.rs`), frozen with them.
const FROZEN_INCLUDES: usize = 1;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

fn sha256_hex(data: &[u8]) -> String {
    ring::digest::digest(&ring::digest::SHA256, data)
        .as_ref()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn lf_normalised(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        out.push(raw[i]);
        i += 1;
    }
    out
}

/// The code below the frozen-file header (the whole file if there is no header).
fn body(lf: &[u8]) -> &[u8] {
    match lf.windows(HEADER_END.len()).position(|w| w == HEADER_END) {
        Some(i) => &lf[i + HEADER_END.len()..],
        None => lf,
    }
}

#[test]
fn frozen_files_match_recorded_sha256() {
    let root = workspace_root();
    let list = std::fs::read(root.join("tests").join("frozen_hashes.txt"))
        .expect("read tests/frozen_hashes.txt");
    let list = String::from_utf8(lf_normalised(&list)).expect("frozen_hashes.txt is UTF-8");
    let mut checked = 0usize;
    let mut failures = Vec::new();
    for line in list.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(cols.len(), 3, "malformed line in frozen_hashes.txt: {line}");
        let (want_full, want_body, rel) = (cols[0], cols[1], cols[2]);
        let raw = std::fs::read(root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let lf = lf_normalised(&raw);
        let (got_full, got_body) = (sha256_hex(&lf), sha256_hex(body(&lf)));
        if got_full != want_full {
            failures.push(format!(
                "{rel}: whole-file SHA-256 {got_full}, recorded {want_full}"
            ));
        }
        if got_body != want_body {
            failures.push(format!(
                "{rel}: below-header SHA-256 {got_body}, recorded {want_body}"
            ));
        }
        checked += 1;
    }
    assert!(
        failures.is_empty(),
        "frozen files changed:\n{}",
        failures.join("\n")
    );
    let expected = FROZEN_BINARIES.len() + FROZEN_INCLUDES;
    assert_eq!(
        checked, expected,
        "expected {expected} frozen files in tests/frozen_hashes.txt"
    );
}

#[test]
fn frozen_paper_binaries_carry_the_header() {
    let root = workspace_root();
    for name in FROZEN_BINARIES {
        let p = root.join("crates/talus-bench/src/bin").join(name);
        let lf = lf_normalised(&std::fs::read(&p).expect("read frozen file"));
        assert!(
            lf.starts_with(b"// FROZEN FILE: do not modify."),
            "{name}: header missing"
        );
        assert!(
            lf.windows(HEADER_END.len()).any(|w| w == HEADER_END),
            "{name}: header end missing"
        );
    }
}

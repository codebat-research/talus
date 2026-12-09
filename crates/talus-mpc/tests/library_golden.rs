//! Library goldens: the library's protocol path (`talus_mpc::local`) at ML-DSA-65 with
//! `(n, T)` = (3, 2), (5, 3) and (9, 5), with a fixed TEST seed.
//!
//! Each case runs the quick start's flow through the library API: `local::keygen`, then
//! `local::sign`, whose attempts run every member's preprocessing, clearance gate, entry and two
//! online rounds over an in-process network until one attempt signs. It records the key, the
//! outcome of every attempt with the payload bytes each member sent, and the signature, and
//! compares byte-exactly with `tests/golden/library/`. The fourth validated committee, (19, 10),
//! is not a golden case (about 2 min and 2.4 GB per run); the quick start covers it in CI.
//!
//! Slow (the (9, 5) case takes a minute or two in release), so the tests are ignored by
//! default. Run them with `scripts/check_golden.sh --library`, or
//!
//! ```text
//! cargo test --release -p talus-mpc --test library_golden -- --ignored --test-threads 1
//! ```
//!
//! `TALUS_GOLDEN_RECORD=1` rewrites the golden files instead of comparing. The output does not
//! depend on the number of threads or cores: every member's randomness is derived from the seed,
//! the member and the attempt (`preprocessing::Randomness::Seeded`), and the in-process network
//! delivers each round's messages by sender.

use std::path::{Path, PathBuf};

use sha3::{Digest, Sha3_256};

use talus_core::level::MlDsa65;
use talus_mpc::local::{self, AttemptOutcome, Committee, Request};
use talus_mpc::preprocessing::Randomness;

const SEED: u64 = 20261207;
const MESSAGE: &[u8] = b"hello TALUS";
const MAX_ATTEMPTS: u64 = 64;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn sha3_hex(b: &[u8]) -> String {
    hex(&Sha3_256::digest(b))
}

/// One letter per attempt: R clearance rejected, z response rejected, S signed.
fn letter(outcome: &AttemptOutcome) -> char {
    match outcome {
        AttemptOutcome::ClearanceRejected => 'R',
        AttemptOutcome::ResponseRejected(_) => 'z',
        AttemptOutcome::Signed => 'S',
    }
}

/// Run one case and return the golden text.
fn run_case(t: usize, n: usize) -> String {
    let committee = Committee {
        parties: n,
        threshold: t,
    };
    let randomness = Randomness::Seeded(SEED);
    let key = local::keygen::<MlDsa65>(committee, randomness).expect("keygen");
    let request = Request {
        message: MESSAGE,
        randomness,
        entry: 0,
        signing_set: None,
        max_attempts: MAX_ATTEMPTS,
    };
    let signed = local::sign(&key, &request).expect("a signature");
    let signature = &signed.signature;
    assert!(
        signature.verify(&key.public_key, MESSAGE),
        "signature does not verify"
    );
    assert!(
        !signature.verify(&key.public_key, b"hello TALUS!"),
        "signature verifies a different message"
    );
    let pk_bytes = key.public_key.to_bytes();
    let sig_bytes = signature.to_bytes();

    let mut s = String::new();
    s.push_str(
        "# Library golden (talus-mpc protocol path, talus_mpc::local). Generated and checked by\n",
    );
    s.push_str("# crates/talus-mpc/tests/library_golden.rs. Sequence: one letter per attempt, R clearance\n");
    s.push_str(
        "# rejected, z response rejected, S signed; bytes = payload bytes each member sent.\n",
    );
    s.push_str(&format!(
        "config level=ML-DSA-65 t={t} n={n} signing_set=1..={t} seed={SEED} msg={:?}\n",
        String::from_utf8_lossy(MESSAGE)
    ));
    s.push_str(&format!(
        "pk_bytes={} pk_sha3={}\n",
        pk_bytes.len(),
        sha3_hex(&pk_bytes)
    ));
    let sequence: String = signed.attempts.iter().map(|a| letter(&a.outcome)).collect();
    s.push_str(&format!(
        "attempts={} sequence={sequence}\n",
        signed.attempts.len()
    ));
    for report in &signed.attempts {
        s.push_str(&format!(
            "attempt[{}] {} bytes={:?}\n",
            report.attempt,
            letter(&report.outcome),
            report.bytes_sent
        ));
    }
    s.push_str(&format!(
        "sig_bytes={} sig_sha3={}\n",
        sig_bytes.len(),
        sha3_hex(&sig_bytes)
    ));
    s.push_str(&format!("sig={}\n", hex(&sig_bytes)));
    s
}

fn golden_path(t: usize, n: usize) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("golden")
        .join("library")
        .join(format!("mldsa65_{t}of{n}.txt"))
}

fn check(t: usize, n: usize, got: String) {
    let path = golden_path(t, n);
    if std::env::var("TALUS_GOLDEN_RECORD").is_ok_and(|v| v == "1") {
        std::fs::create_dir_all(path.parent().expect("parent")).expect("golden dir");
        std::fs::write(&path, &got).expect("write golden");
        eprintln!("recorded {}", path.display());
        return;
    }
    let want = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
        .replace("\r\n", "\n");
    if want != got {
        let first = want
            .lines()
            .zip(got.lines())
            .enumerate()
            .find(|(_, (a, b))| a != b)
            .map(|(k, (a, b))| format!("line {}:\n  golden: {a}\n  got:    {b}", k + 1))
            .unwrap_or_else(|| "line counts differ".into());
        panic!(
            "ML-DSA-65 ({t}, {n}) differs from {}: {first}",
            path.display()
        );
    }
}

macro_rules! golden_case {
    ($name:ident, $t:expr, $n:expr) => {
        #[test]
        #[ignore = "slow: library golden; use scripts/check_golden.sh --library"]
        fn $name() {
            check($t, $n, run_case($t, $n));
        }
    };
}

golden_case!(golden_mldsa65_2of3, 2, 3);
golden_case!(golden_mldsa65_3of5, 3, 5);
golden_case!(golden_mldsa65_5of9, 5, 9);

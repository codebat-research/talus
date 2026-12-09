//! Golden transcript of the frozen networked harness (`e2e_v651_tags`), ML-DSA-65, 3-of-5.
//!
//! Opt-in and slow (five party processes, about 10 s of CPU each): run it with
//! `scripts/check_golden.sh`, or directly with
//!
//! ```text
//! cargo test --release -p talus-bench --features raw-transcript --test harness_golden -- --ignored --nocapture
//! ```
//!
//! The test runs the harness under `--profile test-deterministic --seed 2 --attempt 0` (which
//! passes clearance and signs) on localhost, with the opt-in send-transcript recorder of
//! `net_mesh` turned on (`TALUS_TRANSCRIPT_DIR`), and compares with `tests/golden/harness_65_3of5/`:
//!
//! * `summary.txt`: each party's result line with timings and the session id removed, the
//!   FIPS 204 signature, `w1` (recomputed from the signature and the public key with UseHint,
//!   one byte per coefficient), a digest of the public key, and per-party transcript digests;
//! * `transcript_p<i>.txt`: per party, one line per (round, recipient) with frame count,
//!   payload bytes and the SHA3-256 of the payloads.
//!
//! Every comparison is byte-exact. The frozen harness draws the row-commitment salt with
//! `rand::random()` regardless of the profile (e2e_v651_tags.rs, step 7: `let salt = ...
//! rand::random()`), and the salt feeds the row leaves, the commitment, the session id and the
//! Round-1 reveal. So five online rounds carry random bytes even in this profile:
//!
//! * the row leaf and the commitment echo are hashes over the salt: only their frame and byte
//!   counts are compared (`EXCLUDED_ROUNDS`);
//! * the signing request, the Round-1 reveal and the repeat request carry the session id, and
//!   the reveal also the salt, in fixed positions: the recorder also writes their raw payloads
//!   (`TALUS_TRANSCRIPT_RAW_ROUNDS`), and the test compares a digest of each payload with
//!   those fields zeroed, after checking the payload layout (`MASKED_ROUNDS`). The rest of
//!   these messages (quorum, message, `mu`, the ctx-prefixed row) is compared byte-exactly,
//!   and every party must have used the same session id.
//!
//! Any other round that changes fails the test.
//!
//! The second test, `library_path_golden_mldsa65_3of5`, runs the binary `networked_party`
//! (the same pipeline with the steps moved so far run by `talus-mpc`) with the same arguments
//! and compares it with the same golden files, byte for byte. It never records: the golden
//! files come from the frozen harness only.
//!
//! Environment: `TALUS_GOLDEN_RECORD=1` rewrites the golden files instead of comparing;
//! `TALUS_GOLDEN_PORT_BASE` (each retry adds 10; default: the first five bindable ports in the
//! harness port window, picked afresh for each try); `TALUS_GOLDEN_RETRIES` (default 3, for
//! transient mesh failures only: a timeout, or a party whose log shows a failed bind/connect
//! and no result line; any other failure is not retried); `TALUS_GOLDEN_TIMEOUT_SECS` (default
//! 900); `TALUS_GOLDEN_WORK` (work directory, default a new directory under the system temp
//! dir; kept on failure).

mod harness_support;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use harness_support::{
    env_or, fresh_work_dir, looks_like_mesh_failure, port_base, read_text, run_parties_of,
    workspace_root, PartyBinary, RunLimits, FULL_ARGS, MSG, N_PARTIES, RESULT_LINE_PREFIX,
};

use sha3::{Digest, Sha3_256};
use talus_bench::net_mesh::{TRANSCRIPT_ENV, TRANSCRIPT_RAW_ROUNDS_ENV};
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::{sample_challenge_poly, use_hint};
use talus_core::params::{N, Q};
use talus_core::types::{ThresholdPublicKey, ThresholdSignature};

const SEED: u64 = 2;
const ATTEMPT: u64 = 0;
const DEFAULT_RETRIES: u16 = 3;
const DEFAULT_TIMEOUT_SECS: u64 = 900;
/// Line the frozen harness prints with the public key, signature and message of party 1.
const EXPORT_LINE_PREFIX: &str = "V536-EXPORT";

/// Rounds whose payloads are hashes over the harness's unseeded row-commitment salt: only frame
/// and byte counts are compared.
const EXCLUDED_ROUNDS: &[(u64, &str)] = &[
    (5_000_000_000, "row leaf (commits to the salt)"),
    (5_000_000_001, "commitment echo (hash of the leaves)"),
];

/// Rounds whose payloads carry salt-derived fields at fixed positions: compared with those
/// fields zeroed.
const MASKED_ROUNDS: &[(u64, MaskedLayout, &str)] = &[
    (
        5_000_000_010,
        MaskedLayout::Request,
        "signing request (session id zeroed)",
    ),
    (
        5_000_000_011,
        MaskedLayout::RowReveal,
        "Round-1 reveal (session id and salt zeroed)",
    ),
    (
        5_000_000_030,
        MaskedLayout::Request,
        "repeat request (session id zeroed)",
    ),
];

/// Wire layout (bincode 1, default options: fixed-width little-endian integers, a `u64` length
/// before each `Vec`) of a message compared with its random fields zeroed. The structs are
/// private to the frozen harness, so the layout is spelled out here and checked per payload.
#[derive(Clone, Copy)]
enum MaskedLayout {
    /// `Req { sid: [u8; 32], quorum: Vec<u32>, msg: Vec<u8> }`: the session id is zeroed.
    Request,
    /// `TaggedRowReveal { sid: [u8; 32], mu: [[u8; 32]; 2], row: Vec<u8>, salt: [u8; 32] }`:
    /// the session id and the salt are zeroed; `mu` and the row are compared.
    RowReveal,
}

const SID_BYTES: usize = 32;
const MU_BYTES: usize = 64;
const SALT_BYTES: usize = 32;
const LEN_PREFIX_BYTES: usize = 8;
const QUORUM_ID_BYTES: usize = 4;

fn golden_dir() -> PathBuf {
    workspace_root()
        .join("tests")
        .join("golden")
        .join("harness_65_3of5")
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn sha3_hex(b: &[u8]) -> String {
    hex(&Sha3_256::digest(b))
}

/// Keys whose values are timings, CPU times or memory peaks.
fn is_timing_key(key: &str) -> bool {
    key.ends_with("_ms")
        || key.ends_with("cpu_s")
        || key.ends_with("_total_s")
        || key.ends_with("_MB")
}

/// Remove the non-deterministic parts of a result line: timings, CPU times, memory peaks and
/// the salt-dependent session id. Everything else (outcomes, counts, byte counts, digests) is
/// kept verbatim.
fn normalise_party_line(line: &str) -> String {
    let mut out = Vec::new();
    for tok in line.split(' ') {
        if tok.starts_with("sid=") {
            continue;
        }
        if let Some(eq) = tok.rfind('=') {
            if is_timing_key(&tok[..eq]) {
                continue;
            }
        }
        // stage counters of the form name=<bytes>B/<time>ms/<flights>fl
        if tok.ends_with("fl") && tok.contains("B/") {
            let parts: Vec<&str> = tok.split('/').collect();
            if parts.len() == 3 && parts[1].ends_with("ms") {
                out.push(format!("{}/{}", parts[0], parts[2]));
                continue;
            }
        }
        // bracketed lists such as agg[D=...,aggregate_ms=...,q_ok=true]
        if let (Some(lb), true) = (tok.find('['), tok.ends_with(']')) {
            let inner = &tok[lb + 1..tok.len() - 1];
            if inner.contains(',') {
                let kept: Vec<&str> = inner
                    .split(',')
                    .filter(|e| e.find('=').is_none_or(|i| !is_timing_key(&e[..i])))
                    .collect();
                out.push(format!("{}[{}]", &tok[..lb], kept.join(",")));
                continue;
            }
        }
        out.push(tok.to_string());
    }
    out.join(" ")
}

/// `w1` of a valid signature: UseHint(h, A z - c t1 2^d), as in FIPS 204 verification.
fn w1_from_signature(
    pk: &ThresholdPublicKey<MlDsa65>,
    sig: &ThresholdSignature<MlDsa65>,
) -> Vec<u8> {
    let c_poly = sample_challenge_poly(sig.c_tilde.as_ref(), MlDsa65::TAU);
    let a = MlDsa65::expand_a(&pk.rho);
    let az = MlDsa65::mat_vec_mul(&a, &sig.z);
    let mut hint = vec![false; MlDsa65::K * N];
    for &(i, j) in &sig.h {
        hint[i * N + j] = true;
    }
    let q = Q as u64;
    let mut out = Vec::with_capacity(MlDsa65::K * N);
    for i in 0..MlDsa65::K {
        let ct1 = pk.t1.poly(i).mul_ntt(&c_poly);
        for j in 0..N {
            let ct1_2d = ((ct1.coeffs[j] as u64) << MlDsa65::D) % q;
            let w = ((az.poly(i).coeffs[j] as u64 + q - ct1_2d) % q) as u32;
            out.push(use_hint(hint[i * N + j], w, MlDsa65::GAMMA2) as u8);
        }
    }
    out
}

/// The little-endian `u64` length at `at` in `bytes`.
fn read_len(bytes: &[u8], at: usize) -> usize {
    let raw: [u8; LEN_PREFIX_BYTES] = bytes
        .get(at..at + LEN_PREFIX_BYTES)
        .and_then(|s| s.try_into().ok())
        .unwrap_or_else(|| panic!("payload too short for a length at offset {at}"));
    u64::from_le_bytes(raw) as usize
}

/// Check that `payload` has `layout`, zero its random fields in place, and return the session
/// id it carried.
fn mask_random_fields(layout: MaskedLayout, payload: &mut [u8]) -> [u8; SID_BYTES] {
    let sid: [u8; SID_BYTES] = payload[..SID_BYTES].try_into().expect("session id");
    match layout {
        MaskedLayout::Request => {
            let quorum_len = read_len(payload, SID_BYTES);
            let msg_at = SID_BYTES + LEN_PREFIX_BYTES + QUORUM_ID_BYTES * quorum_len;
            let msg_len = read_len(payload, msg_at);
            assert_eq!(
                payload.len(),
                msg_at + LEN_PREFIX_BYTES + msg_len,
                "request layout"
            );
        }
        MaskedLayout::RowReveal => {
            let row_at = SID_BYTES + MU_BYTES;
            let row_len = read_len(payload, row_at);
            assert_eq!(
                payload.len(),
                row_at + LEN_PREFIX_BYTES + row_len + SALT_BYTES,
                "reveal layout"
            );
            let salt_at = payload.len() - SALT_BYTES;
            payload[salt_at..].fill(0);
        }
    }
    payload[..SID_BYTES].fill(0);
    sid
}

/// Split a raw-round file (length-prefixed payloads) into its payloads.
fn split_frames(raw: &[u8]) -> Vec<Vec<u8>> {
    let mut frames = Vec::new();
    let mut at = 0;
    while at < raw.len() {
        let len = read_len(raw, at);
        let body = raw
            .get(at + LEN_PREFIX_BYTES..at + LEN_PREFIX_BYTES + len)
            .expect("truncated raw frame");
        frames.push(body.to_vec());
        at += LEN_PREFIX_BYTES + len;
    }
    frames
}

/// The recorder's digest construction: SHA3-256 over each payload preceded by its length.
fn frames_digest(frames: &[Vec<u8>]) -> String {
    let mut h = Sha3_256::new();
    for f in frames {
        h.update((f.len() as u64).to_le_bytes());
        h.update(f);
    }
    hex(&h.finalize())
}

/// One recorded (round, recipient) slot of a party's transcript.
struct Slot<'a> {
    round: u64,
    to: &'a str,
    frames: u64,
    bytes: u64,
    sha3: &'a str,
}

fn parse_slot(line: &str) -> Slot<'_> {
    let f: BTreeMap<&str, &str> = line
        .split(' ')
        .filter_map(|kv| kv.split_once('='))
        .collect();
    Slot {
        round: f["round"].parse().expect("round"),
        to: f["to"],
        frames: f["frames"].parse().expect("frames"),
        bytes: f["payload_bytes"].parse().expect("payload_bytes"),
        sha3: f["sha3"],
    }
}

/// The digest of a masked round with its random fields zeroed. The raw file must reproduce the
/// recorded frame count, byte count and digest, so the masked digest is over what was sent.
fn masked_digest(
    slot: &Slot,
    layout: MaskedLayout,
    raw_dir: &Path,
    party: u32,
    sids: &mut Vec<[u8; SID_BYTES]>,
) -> String {
    let path = raw_dir.join(format!("raw_p{party}_r{}_to{}.bin", slot.round, slot.to));
    let raw = fs::read(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let mut frames = split_frames(&raw);
    let total: u64 = frames.iter().map(|f| f.len() as u64).sum();
    assert_eq!(
        (frames.len() as u64, total),
        (slot.frames, slot.bytes),
        "{}: counts",
        path.display()
    );
    assert_eq!(
        frames_digest(&frames),
        slot.sha3,
        "{}: raw payloads differ from the transcript",
        path.display()
    );
    for f in &mut frames {
        sids.push(mask_random_fields(layout, f));
    }
    format!("masked:{}", frames_digest(&frames))
}

/// One party's transcript file, normalised for comparison: salt-hash rounds lose their digest,
/// masked rounds get the digest with the random fields zeroed. The session ids found in the
/// masked rounds are appended to `sids`.
fn normalise_transcript(
    raw: &str,
    raw_dir: &Path,
    party: u32,
    sids: &mut Vec<[u8; SID_BYTES]>,
) -> String {
    let mut out = String::new();
    for line in raw.lines() {
        let slot = parse_slot(line);
        let masked = MASKED_ROUNDS.iter().find(|&&(r, _, _)| r == slot.round);
        let digest = if EXCLUDED_ROUNDS.iter().any(|&(r, _)| r == slot.round) {
            "EXCLUDED".to_string()
        } else if let Some(&(_, layout, _)) = masked {
            masked_digest(&slot, layout, raw_dir, party, sids)
        } else {
            slot.sha3.to_string()
        };
        out.push_str(&format!(
            "{} to={} frames={} bytes={} sha3={digest}\n",
            slot.round, slot.to, slot.frames, slot.bytes
        ));
    }
    out
}

struct RunOutput {
    party_lines: Vec<String>,
    export: String,
    transcripts: Vec<String>,
}

enum RunError {
    /// The mesh did not come up (busy or reserved port, refused connection) or the run timed
    /// out: retried on fresh ports.
    Transient(String),
    /// A party failed for another reason: not retried.
    Fatal(String),
}

fn run_harness(
    binary: PartyBinary,
    dir: &Path,
    port: u16,
    timeout: Duration,
) -> Result<RunOutput, RunError> {
    let mut args: Vec<String> = FULL_ARGS.iter().map(|s| s.to_string()).collect();
    args.extend([
        "--seed".into(),
        SEED.to_string(),
        "--attempt".into(),
        ATTEMPT.to_string(),
    ]);
    let raw_rounds: Vec<String> = MASKED_ROUNDS
        .iter()
        .map(|(r, _, _)| r.to_string())
        .collect();
    let raw_rounds = raw_rounds.join(",");
    let env = [
        (TRANSCRIPT_ENV, "transcripts"),
        (TRANSCRIPT_RAW_ROUNDS_ENV, raw_rounds.as_str()),
    ];
    let runs = run_parties_of(binary, dir, port, &args, &env, RunLimits::timeout(timeout))
        .map_err(RunError::Transient)?;

    let mut party_lines = Vec::new();
    let mut export = String::new();
    let mut problems = Vec::new();
    for (k, run) in runs.iter().enumerate() {
        let id = k + 1;
        if !run.ok {
            let tail: Vec<&str> = run.log.lines().rev().take(5).collect();
            problems.push(format!(
                "party {id} exited with an error; last lines: {tail:?}"
            ));
        }
        match run
            .log
            .lines()
            .rev()
            .find(|l| l.starts_with(RESULT_LINE_PREFIX))
        {
            Some(l) => party_lines.push(normalise_party_line(l)),
            None => problems.push(format!("party {id}: no result line")),
        }
        if id == 1 {
            export = run
                .log
                .lines()
                .find(|l| l.starts_with(EXPORT_LINE_PREFIX))
                .unwrap_or_default()
                .to_string();
        }
    }
    if !problems.is_empty() {
        let mesh = runs
            .iter()
            .any(|r| !r.ok && looks_like_mesh_failure(&r.log));
        let why = problems.join("\n");
        return Err(if mesh {
            RunError::Transient(why)
        } else {
            RunError::Fatal(why)
        });
    }
    let raw_dir = dir.join("transcripts");
    let mut sids = Vec::new();
    let transcripts = (1..=N_PARTIES)
        .map(|i| {
            let raw = read_text(&raw_dir.join(format!("transcript_p{i}.txt")));
            normalise_transcript(&raw, &raw_dir, i, &mut sids)
        })
        .collect();
    assert!(!sids.is_empty(), "no masked round was recorded");
    assert!(
        sids.iter().all(|s| *s == sids[0]),
        "parties used different session ids"
    );
    Ok(RunOutput {
        party_lines,
        export,
        transcripts,
    })
}

fn build_summary(run: &RunOutput) -> String {
    let mut s = String::new();
    s.push_str("# Golden transcript of the frozen networked harness e2e_v651_tags (ML-DSA-65, n = 5, T = 3,\n");
    s.push_str(
        "# S = {1, 2, 3}). Generated and checked by crates/talus-bench/tests/harness_golden.rs.\n",
    );
    s.push_str(
        "# Party lines: timings, CPU times, memory peaks and the salt-dependent sid are removed.\n",
    );
    s.push_str(&format!(
        "config profile=test-deterministic seed={SEED} attempt={ATTEMPT} msg=\"{MSG}\" args=\"{}\"\n",
        FULL_ARGS.join(" ")
    ));
    for (r, why) in EXCLUDED_ROUNDS {
        s.push_str(&format!("excluded_digest round={r} reason=\"{why}\"\n"));
    }
    for (r, _, what) in MASKED_ROUNDS {
        s.push_str(&format!("masked_digest round={r} reason=\"{what}\"\n"));
    }
    for (i, l) in run.party_lines.iter().enumerate() {
        s.push_str(&format!("party{} {l}\n", i + 1));
    }
    let f: BTreeMap<&str, &str> = run
        .export
        .split(' ')
        .filter_map(|kv| kv.split_once('='))
        .collect();
    let (pk_b, sig_b, msg_b) = (unhex(f["pk"]), unhex(f["sig"]), unhex(f["msg"]));
    assert_eq!(msg_b, MSG.as_bytes(), "exported message");
    let pk = ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&pk_b).expect("decode public key");
    let sig = ThresholdSignature::<MlDsa65>::from_sig_bytes(&sig_b).expect("decode signature");
    assert!(
        sig.verify(&pk, MSG.as_bytes()),
        "exported signature does not verify"
    );
    let w1 = w1_from_signature(&pk, &sig);
    s.push_str(&format!(
        "pk_bytes={} pk_sha3={}\n",
        pk_b.len(),
        sha3_hex(&pk_b)
    ));
    s.push_str(&format!(
        "sig_bytes={} sig_sha3={}\n",
        sig_b.len(),
        sha3_hex(&sig_b)
    ));
    s.push_str(&format!("sig={}\n", hex(&sig_b)));
    s.push_str(&format!("w1_sha3={}\n", sha3_hex(&w1)));
    s.push_str(&format!("w1={}\n", hex(&w1)));
    for (i, t) in run.transcripts.iter().enumerate() {
        let bytes: u64 = t
            .lines()
            .filter_map(|l| l.split(' ').find_map(|kv| kv.strip_prefix("bytes=")))
            .map(|b| b.parse::<u64>().expect("bytes"))
            .sum();
        s.push_str(&format!(
            "transcript_p{} entries={} payload_bytes_total={bytes} sha3={}\n",
            i + 1,
            t.lines().count(),
            sha3_hex(t.as_bytes())
        ));
    }
    s
}

fn first_difference(name: &str, want: &str, got: &str) -> String {
    for (k, (a, b)) in want.lines().zip(got.lines()).enumerate() {
        if a != b {
            return format!(
                "{name}: first difference at line {}:\n  golden: {a}\n  got:    {b}",
                k + 1
            );
        }
    }
    format!(
        "{name}: line counts differ (golden {}, got {})",
        want.lines().count(),
        got.lines().count()
    )
}

#[test]
#[ignore = "slow: runs the five-party networked harness; use scripts/check_golden.sh"]
fn harness_golden_mldsa65_3of5() {
    check_golden(PartyBinary::Frozen);
}

#[test]
#[ignore = "slow: runs the five-party networked binary; use scripts/check_golden.sh"]
fn library_path_golden_mldsa65_3of5() {
    check_golden(PartyBinary::Library);
}

/// Run `binary` and compare its output with the golden files (or, for the frozen harness
/// under `TALUS_GOLDEN_RECORD=1`, rewrite them).
fn check_golden(binary: PartyBinary) {
    if !cfg!(feature = "raw-transcript") {
        panic!(
            "the harness golden compares raw payloads: run it with \
             `--features raw-transcript` (scripts/check_golden.sh does)"
        );
    }
    let record = std::env::var("TALUS_GOLDEN_RECORD").is_ok_and(|v| v == "1")
        && binary == PartyBinary::Frozen;
    let retries: u16 = env_or("TALUS_GOLDEN_RETRIES", DEFAULT_RETRIES);
    let timeout = Duration::from_secs(env_or("TALUS_GOLDEN_TIMEOUT_SECS", DEFAULT_TIMEOUT_SECS));
    let work = fresh_work_dir("TALUS_GOLDEN_WORK", "talus-golden").join(binary.name());

    let mut run = None;
    for k in 0..retries.max(1) {
        let dir = work.join(format!("try{k}"));
        match run_harness(
            binary,
            &dir,
            port_base("TALUS_GOLDEN_PORT_BASE", k),
            timeout,
        ) {
            Ok(r) => {
                run = Some(r);
                break;
            }
            Err(RunError::Transient(why)) => {
                eprintln!("harness try {k} failed (transient mesh failure, retrying on new ports):\n{why}");
            }
            Err(RunError::Fatal(why)) => {
                panic!("harness run failed (logs in {}):\n{why}", dir.display())
            }
        }
    }
    let run = run.unwrap_or_else(|| {
        panic!(
            "harness did not complete in {retries} tries; logs in {}",
            work.display()
        )
    });
    assert!(
        run.party_lines[0].contains("outcome=[SIGNED fips_verify=true]"),
        "party 1 did not sign: {}",
        run.party_lines[0]
    );

    let summary = build_summary(&run);
    let gdir = golden_dir();
    let mut files: Vec<(String, String)> = vec![("summary.txt".into(), summary)];
    for (i, t) in run.transcripts.iter().enumerate() {
        files.push((format!("transcript_p{}.txt", i + 1), t.clone()));
    }
    if record {
        fs::create_dir_all(&gdir).expect("golden dir");
        for (name, body) in &files {
            fs::write(gdir.join(name), body).expect("write golden");
        }
        eprintln!("recorded golden files in {}", gdir.display());
        return;
    }
    let mut diffs = Vec::new();
    for (name, got) in &files {
        let want = read_text(&gdir.join(name));
        if &want != got {
            diffs.push(first_difference(name, &want, got));
            let _ = fs::write(work.join(format!("got_{name}")), got);
        }
    }
    assert!(
        diffs.is_empty(),
        "{} output differs from the golden files (actual output in {}):\n{}",
        binary.name(),
        work.display(),
        diffs.join("\n")
    );
    let _ = fs::remove_dir_all(&work);
}

#[test]
fn party_line_normalisation_drops_only_timings_and_sid() {
    let l = "V535 PARTY 1 outcome=[SIGNED fips_verify=true] sid=ab gen_ms=1.0 gen_bytes=5 cpu_total_s=2 \
             peak_final_MB=3 agg[D=1,aggregate_ms=2.0,q_ok=true] gen_bit_coin=512B/1.3ms/2fl \
             nq_range[products_per_word=16]_ms=4 nq_range[products_per_word=16]_bytes=7";
    assert_eq!(
        normalise_party_line(l),
        "V535 PARTY 1 outcome=[SIGNED fips_verify=true] gen_bytes=5 agg[D=1,q_ok=true] gen_bit_coin=512B/2fl \
         nq_range[products_per_word=16]_bytes=7"
    );
}

#[test]
fn masking_zeroes_exactly_the_random_fields() {
    // Req { sid, quorum: [1, 2, 3], msg: "hi" }
    let mut req = vec![0xAA; SID_BYTES];
    req.extend(3u64.to_le_bytes());
    for id in [1u32, 2, 3] {
        req.extend(id.to_le_bytes());
    }
    req.extend(2u64.to_le_bytes());
    req.extend(b"hi");
    let original = req.clone();
    assert_eq!(
        mask_random_fields(MaskedLayout::Request, &mut req),
        [0xAA; SID_BYTES]
    );
    assert!(req[..SID_BYTES].iter().all(|&b| b == 0));
    assert_eq!(req[SID_BYTES..], original[SID_BYTES..]);

    // TaggedRowReveal { sid, mu, row: [7; 5], salt }
    let mut reveal = vec![0xBB; SID_BYTES];
    reveal.extend([0xCC; MU_BYTES]);
    reveal.extend(5u64.to_le_bytes());
    reveal.extend([7u8; 5]);
    reveal.extend([0xDD; SALT_BYTES]);
    let original = reveal.clone();
    mask_random_fields(MaskedLayout::RowReveal, &mut reveal);
    let salt_at = reveal.len() - SALT_BYTES;
    assert!(reveal[..SID_BYTES].iter().all(|&b| b == 0));
    assert!(reveal[salt_at..].iter().all(|&b| b == 0));
    assert_eq!(reveal[SID_BYTES..salt_at], original[SID_BYTES..salt_at]);
}

#[test]
#[should_panic(expected = "reveal layout")]
fn masking_rejects_a_wrong_layout() {
    let mut short = vec![0u8; SID_BYTES + MU_BYTES + LEN_PREFIX_BYTES + 3];
    short[SID_BYTES + MU_BYTES] = 4; // declares a 4-byte row, carries 3 bytes and no salt
    mask_random_fields(MaskedLayout::RowReveal, &mut short);
}

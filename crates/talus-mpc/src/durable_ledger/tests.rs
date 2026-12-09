//! The frozen harness's ledger tests `g1`-`g7` (`e2e_v651_tags.rs`, `mod tests`), on the
//! library's ledger.

use super::*;

const SCHEME: Scheme = Scheme::v1(3);
const K1: [u8; 32] = [1u8; 32];
const K2: [u8; 32] = [2u8; 32];
const MU: [u8; 64] = [5u8; 64];
const MU2: [u8; 64] = [6u8; 64];
const SA: [u8; 32] = [0xaa; 32];
const SB: [u8; 32] = [0xbb; 32];
const Q: [u32; 3] = [1, 2, 3];
const CAP: usize = 16;

fn tdir(name: &str) -> PathBuf {
    let base = std::env::temp_dir().join("talus_ledger_tests");
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let d = base.join(format!("{name}-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn open(root: &Path, party: PartyId, key_ctx: &[u8; 32]) -> Result<DurableLedger, OpenReject> {
    DurableLedger::open(root, party, key_ctx, SCHEME, CAP, Box::new(SyncedWrite))
}

/// A writer whose persist fails after the tombstone was created (`--probe-fault persist-fail`).
struct FailingWrite;

impl RecordWriter for FailingWrite {
    fn persist(&mut self, _file: &mut std::fs::File, _record: &[u8]) -> Result<(), String> {
        Err("TEST injected writer failure after create".into())
    }
}

#[test]
fn g1_clean_reopen_replay() {
    let root = tdir("g1");
    {
        let mut l = open(&root, 1, &K1).unwrap();
        assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Ok(()));
    }
    let mut l = open(&root, 1, &K1).unwrap();
    assert!(l.spent.contains(&SA));
    assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Err(DurableReject::Replay));
    assert_eq!(l.try_consume(&SA, &Q, &Q, &MU2), Err(DurableReject::Replay));
    assert_eq!(l.try_consume(&SB, &Q, &Q, &MU), Ok(()));
}

#[test]
fn g2_quorum_and_namespace() {
    let root = tdir("g2");
    let mut l1 = open(&root, 1, &K1).unwrap();
    assert_eq!(
        l1.try_consume(&SA, &Q, &[1, 2, 4], &MU),
        Err(DurableReject::QuorumMismatch)
    );
    assert!(!l1.tombstone(&SA).exists());
    assert_eq!(l1.try_consume(&SA, &Q, &Q, &MU), Ok(()));
    let a_bytes = std::fs::read(l1.tombstone(&SA)).unwrap();
    let l2 = open(&root, 1, &K2).unwrap();
    let l3 = open(&root, 2, &K1).unwrap();
    assert_ne!(l1.dir, l2.dir);
    assert_ne!(l1.dir, l3.dir);
    assert!(!l2.is_spent(&SA) && !l3.is_spent(&SA));
    let d2 = l2.dir.clone();
    drop(l2);
    std::fs::write(d2.join(format!("{}.spent", hex(&SA))), &a_bytes).unwrap();
    match open(&root, 1, &K2) {
        Err(OpenReject::FailClosed(e)) => assert!(e.contains("namespace mismatch"), "{e}"),
        other => panic!("cross-namespace record accepted: {:?}", other.map(|_| ())),
    }
}

#[test]
fn g3_malformed_records_fail_closed() {
    let rec = record(1, &namespace(&SCHEME, 1, &K1), &SA, "1,2,3", &MU);
    let b = rec.as_bytes().to_vec();
    let at = |pat: &str| rec.find(pat).unwrap();
    let mut bad_chk = rec.clone().into_bytes();
    let i = at("mu=") + 5;
    bad_chk[i] = if bad_chk[i] == b'0' { b'1' } else { b'0' };
    let cases: Vec<(&str, String, Vec<u8>)> = vec![
        ("empty", format!("{}.spent", hex(&SA)), vec![]),
        (
            "torn before sid",
            format!("{}.spent", hex(&SA)),
            b[..at("sid=")].to_vec(),
        ),
        (
            "torn mid sid",
            format!("{}.spent", hex(&SA)),
            b[..at("sid=") + 20].to_vec(),
        ),
        (
            "torn mid digest",
            format!("{}.spent", hex(&SA)),
            b[..at("mu=") + 40].to_vec(),
        ),
        (
            "missing newline",
            format!("{}.spent", hex(&SA)),
            b[..b.len() - 1].to_vec(),
        ),
        ("checksum invalid", format!("{}.spent", hex(&SA)), bad_chk),
        (
            "two records",
            format!("{}.spent", hex(&SA)),
            [b.clone(), b.clone()].concat(),
        ),
        (
            "name/sid mismatch",
            format!("{}.spent", hex(&SB)),
            b.clone(),
        ),
        (
            "uppercase name",
            format!("{}.spent", hex(&SA).to_uppercase()),
            b.clone(),
        ),
        ("unexpected file", "notes.txt".to_string(), b"x".to_vec()),
    ];
    for (name, file, bytes) in cases {
        let root = tdir("g3");
        let dir = open(&root, 1, &K1).unwrap().dir.clone();
        let p = dir.join(&file);
        std::fs::write(&p, &bytes).unwrap();
        match open(&root, 1, &K1) {
            Err(OpenReject::FailClosed(_)) => {}
            other => panic!("{name}: not fail-closed: {:?}", other.map(|_| ())),
        }
        assert_eq!(
            std::fs::read(&p).unwrap(),
            bytes,
            "{name}: bytes not preserved"
        );
        assert!(
            !dir.join("LOCK").exists(),
            "{name}: refused open left a LOCK"
        );
    }
}

#[test]
fn g4_lock_contention_and_stale_lock() {
    let root = tdir("g4");
    let l = open(&root, 1, &K1).unwrap();
    let dir = l.dir.clone();
    assert!(matches!(open(&root, 1, &K1), Err(OpenReject::Busy(_))));
    drop(l);
    assert!(open(&root, 1, &K1).is_ok());
    std::fs::write(dir.join("LOCK"), b"pid=999999\n").unwrap();
    assert!(matches!(open(&root, 1, &K1), Err(OpenReject::Busy(_))));
    assert!(matches!(open(&root, 1, &K1), Err(OpenReject::Busy(_))));
    assert!(dir.join("LOCK").exists());
    std::fs::remove_file(dir.join("LOCK")).unwrap();
    assert!(open(&root, 1, &K1).is_ok());
}

#[test]
fn g5_persist_failure_blocks_the_entry() {
    let root = tdir("g5");
    {
        let mut l =
            DurableLedger::open(&root, 1, &K1, SCHEME, CAP, Box::new(FailingWrite)).unwrap();
        let r = l.try_consume(&SA, &Q, &Q, &MU);
        assert_eq!(
            r,
            Err(DurableReject::PersistFailed(
                "TEST injected writer failure after create".into()
            ))
        );
        assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Err(DurableReject::Replay));
    }
    assert!(matches!(
        open(&root, 1, &K1),
        Err(OpenReject::FailClosed(_))
    ));
}

#[test]
fn g6_record_strictness() {
    let ns = namespace(&SCHEME, 1, &K1);
    let rec = record(1, &ns, &SA, "1,2,3", &MU);
    assert_eq!(parse(&SCHEME, rec.as_bytes(), 1, &ns), Ok(SA));
    assert!(parse(&SCHEME, rec.as_bytes(), 2, &ns).is_err());
    assert!(parse(
        &SCHEME,
        rec.replace("quorum=1,2,3", "quorum=3,2,1").as_bytes(),
        1,
        &ns
    )
    .is_err());
    assert!(parse(&SCHEME, rec.replace('\n', "\r\n").as_bytes(), 1, &ns).is_err());
    assert_eq!(quorum_text(&SCHEME, &[3, 1, 2]).as_deref(), Some("1,2,3"));
    assert!(quorum_text(&SCHEME, &[1, 1, 2]).is_none() && quorum_text(&SCHEME, &[0, 1]).is_none());
    assert!(quorum_text(&SCHEME, &[1, 2, 3, 4, 5, 6]).is_none());
    assert!(
        quorum_text(&SCHEME, &[1, 2, 3, 4]).is_none(),
        "a quorum larger than T is refused"
    );
}

#[test]
fn g7_lock_token_and_dir_entry() {
    let root = tdir("g7");
    let l = open(&root, 1, &K1).unwrap();
    let lock = l.dir.join("LOCK");
    std::fs::write(&lock, b"pid=1 token=someone-else\n").unwrap();
    drop(l);
    assert!(lock.exists(), "Drop removed a LOCK it does not own");
    std::fs::remove_file(&lock).unwrap();
    let mut l = open(&root, 1, &K1).unwrap();
    assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Ok(()));
    let good = l.tombstone(&SA);
    let gbytes = std::fs::read(&good).unwrap();
    std::fs::create_dir(l.dir.join(format!("{}.spent", hex(&SB)))).unwrap();
    drop(l);
    assert!(matches!(
        open(&root, 1, &K1),
        Err(OpenReject::FailClosed(_))
    ));
    assert_eq!(std::fs::read(&good).unwrap(), gbytes);
}

#[test]
fn the_record_is_the_harness_record() {
    // the namespace and record of the frozen harness for party 1, key context K1
    let ns = namespace(&SCHEME, 1, &K1);
    let expected_ns = shake32(&[
        b"TALUS-E2-ns-v1",
        b"ML-DSA-65",
        b"C5T3",
        &1u32.to_le_bytes(),
        &K1,
    ]);
    assert_eq!(ns, expected_ns);
    let rec = record(1, &ns, &SA, "1,2,3", &MU);
    assert!(rec.starts_with(&format!(
        "TALUS-E2LEDGER v1 party=1 ns={} sid={} quorum=1,2,3 mu=",
        hex(&ns),
        hex(&SA)
    )));
}

/// The namespace of the ledger format v1 is the one of the networked harness, byte for byte, for
/// every quorum bound (the bound is not part of it).
#[test]
fn the_v1_namespace_is_frozen() {
    assert_eq!(
        (NAMESPACE_LABEL_LEVEL_V1, NAMESPACE_LABEL_SHAPE_V1),
        ("ML-DSA-65", "C5T3")
    );
    let harness = Scheme {
        level: "ML-DSA-65",
        shape: "C5T3",
        max_quorum: 5,
    };
    for bound in [2, 3, 10] {
        assert_eq!(
            namespace(&Scheme::v1(bound), 1, &K1),
            namespace(&harness, 1, &K1)
        );
    }
}

/// A ledger written under a larger threshold reopens under a smaller one with every tombstone:
/// the stored records are read with `RECORD_MAX_QUORUM`, the run's `T` bounds only new requests.
#[test]
fn a_ledger_written_under_a_larger_threshold_reopens_with_its_tombstones() {
    let root = tdir("reopen_smaller_t");
    let five: [u32; 5] = [1, 2, 3, 4, 5];
    let open_with =
        |t: usize| DurableLedger::open(&root, 1, &K1, Scheme::v1(t), CAP, Box::new(SyncedWrite));
    {
        let mut wide = open_with(5).expect("open at T = 5");
        assert_eq!(wide.try_consume(&SA, &five, &five, &MU), Ok(()));
    }
    let mut narrow = open_with(3).expect("a ledger with a quorum of 5 reopens at T = 3");
    assert_eq!(narrow.spent_count(), 1);
    assert!(narrow.is_spent(&SA));
    assert_eq!(
        narrow.try_consume(&SA, &Q, &Q, &MU),
        Err(DurableReject::Replay),
        "the entry stays consumed"
    );
    assert_eq!(
        narrow.try_consume(&SB, &five, &five, &MU),
        Err(DurableReject::QuorumMismatch),
        "a new request is bounded by T"
    );
    assert_eq!(narrow.try_consume(&SB, &Q, &Q, &MU), Ok(()));
}

/// Stored records keep the canonical-quorum rule: an unsorted, repeated or out-of-range quorum
/// is refused at any threshold.
#[test]
fn stored_quorums_must_be_canonical_at_any_threshold() {
    let ns = namespace(&SCHEME, 1, &K1);
    let wide = record(1, &ns, &SA, "1,2,3,4,5", &MU);
    assert_eq!(parse(&SCHEME, wide.as_bytes(), 1, &ns), Ok(SA));
    for quorum in ["5,4,3,2,1", "1,1,2", "0,1,2", "1,2,256"] {
        let bad = record(1, &ns, &SA, quorum, &MU);
        assert!(parse(&SCHEME, bad.as_bytes(), 1, &ns).is_err(), "{quorum}");
    }
}

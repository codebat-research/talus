//! The attempt driver between parties: the order of its steps, the clearance gate, a seal that
//! fails before anything is consumed or revealed, and the ledger key of the networked run.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use super::*;
use crate::boolean::bshare;
use crate::keygen::dealer_free_keygen;
use crate::protocol::allocator::{Allocator, Bank};
use crate::protocol::masked_opening::commitment_lanes;
use crate::protocol::nonce::CheckedNonce;
use crate::protocol::test_support::{run_committee_with_timeout, shamir};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget};
use crate::w1_row_decode::w1_value_bits;
use std::sync::Mutex;
use talus_core::level::MlDsa65;
use talus_core::params::N;

/// Round timeout of the test committees.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);
/// The committee of the tests.
const N_PARTIES: usize = 5;
const THRESHOLD: usize = 3;
const SIGNING_SET: [PartyId; 3] = [1, 2, 3];
const MESSAGE: &[u8] = b"attempt test message";
/// The entry and attempt of the tests.
const CALLER: Caller = Caller {
    entry: 2,
    attempt: 0,
};

/// The errors of the test steps (their fields are read through `Debug` in assertion messages).
#[derive(Debug)]
#[allow(dead_code)]
enum TestError {
    Protocol(ProtocolError),
    Alloc(AllocError),
    Ledger(LedgerOpenRefused),
}

impl From<ProtocolError> for TestError {
    fn from(e: ProtocolError) -> Self {
        Self::Protocol(e)
    }
}

impl From<AllocError> for TestError {
    fn from(e: AllocError) -> Self {
        Self::Alloc(e)
    }
}

impl From<LedgerOpenRefused> for TestError {
    fn from(e: LedgerOpenRefused) -> Self {
        Self::Ledger(e)
    }
}

/// One party's preprocessing as fixed values, with an allocator and a record of the step
/// boundaries the driver reported.
struct TestSteps {
    prepared: Option<Prepared>,
    allocator: Mutex<Allocator>,
    events: Vec<String>,
}

impl AttemptSteps<MlDsa65> for TestSteps {
    type Error = TestError;

    fn preprocess(&mut self) -> impl Future<Output = Result<Option<Prepared>, TestError>> {
        let prepared = self.prepared.take();
        async move { Ok(prepared) }
    }

    fn seal_allocator(&mut self, caller: Caller) -> Result<String, TestError> {
        Ok(self
            .allocator
            .lock()
            .expect("allocator lock poisoned")
            .seal(caller)?)
    }

    fn before(&mut self, step: Step) -> Result<(), TestError> {
        self.events.push(format!("before {step:?}"));
        Ok(())
    }

    fn after(&mut self, step: Step) {
        self.events.push(format!("after {step:?}"));
    }
}

/// Every party's shares of a random `w1` (per lane, its bits) and of a random nonce.
struct Shares {
    w1_bits: Vec<Vec<Vec<u8>>>,
    nonce: Vec<Vec<u32>>,
}

fn shares(lanes: &[usize]) -> Shares {
    let mut rng = ChaCha20Rng::seed_from_u64(0xa77e);
    let width = w1_value_bits::<MlDsa65>();
    let mut w1_bits: Vec<Vec<Vec<u8>>> = vec![Vec::new(); N_PARTIES];
    for _ in lanes {
        let value: u32 = rng.gen_range(0..MlDsa65::W1_MAX as u32);
        let mut lane: Vec<Vec<u8>> = vec![Vec::new(); N_PARTIES];
        for i in 0..width {
            let s =
                bshare(((value >> i) & 1) as u8, THRESHOLD, N_PARTIES, &mut rng).expect("sharing");
            for (bits, share) in lane.iter_mut().zip(&s) {
                bits.push(share.value);
            }
        }
        for (party, bits) in w1_bits.iter_mut().zip(lane) {
            party.push(bits);
        }
    }
    let mut nonce: Vec<Vec<u32>> = (0..N_PARTIES)
        .map(|_| Vec::with_capacity(MlDsa65::L * N))
        .collect();
    for _ in 0..MlDsa65::L * N {
        let shares = shamir(
            rng.gen_range(0..u64::from(talus_core::params::Q)),
            THRESHOLD,
            N_PARTIES,
            &mut rng,
        );
        for (party, share) in nonce.iter_mut().zip(&shares) {
            party.push(*share as u32);
        }
    }
    Shares { w1_bits, nonce }
}

/// A fresh directory for the durable ledgers of one test.
fn ledger_root(name: &str) -> std::path::PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let root = std::env::temp_dir()
        .join("talus_attempt_tests")
        .join(format!("{name}-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(&root).expect("ledger root");
    root
}

/// Records which parties started to send a Round-1 reveal.
#[derive(Default)]
struct RevealWatch {
    offered: Mutex<Vec<PartyId>>,
}

impl FaultInjector for RevealWatch {
    fn tamper(&self, point: FaultPoint, party: PartyId, _target: FaultTarget<'_>) {
        if point == FaultPoint::Round1Reveal {
            self.offered.lock().expect("reveal watch").push(party);
        }
    }
}

/// What a party's attempt showed: how it ended and, if it reached the online rounds, the
/// allocator's seal summary, whether its durable ledger holds the entry, the ledger's note and
/// the rows round 1 sent.
#[derive(Debug)]
enum View {
    Stopped,
    Rejected,
    Online {
        seal_summary: String,
        spent: bool,
        note: String,
        rows_sent: u64,
    },
}

fn view(end: AttemptEnd<MlDsa65>) -> View {
    match end {
        AttemptEnd::Stopped => View::Stopped,
        AttemptEnd::Rejected => View::Rejected,
        AttemptEnd::Online(online) => {
            let spent = online
                .ledgers
                .durable
                .as_ref()
                .is_some_and(|d| d.is_spent(&online.entry.sid));
            View::Online {
                seal_summary: online.seal_summary,
                spent,
                note: online.ledgers.note,
                rows_sent: online.round1.rows_sent,
            }
        }
    }
}

type PartyEnd = (Result<View, TestError>, Vec<String>);

/// Runs the driver at every party with the preprocessing `accept` and the allocators sealed to
/// `seal_to` (the attempt's own caller unless a test wants the seal to fail).
fn run_attempt(accept: bool, seal_to: Caller, root: &Path, watch: &RevealWatch) -> Vec<PartyEnd> {
    let (coordinator, key_shares) = dealer_free_keygen::<MlDsa65>(
        THRESHOLD,
        N_PARTIES,
        &mut ChaCha20Rng::seed_from_u64(0x4b45),
    );
    let public_key = coordinator.pk;
    let lanes = commitment_lanes::<MlDsa65>(MlDsa65::K * N).expect("lanes");
    let shares = shares(&lanes);
    run_committee_with_timeout(N_PARTIES, ROUND_TIMEOUT, |id, end| {
        let (public_key, key_shares, lanes, shares) = (&public_key, &key_shares, &lanes, &shares);
        async move {
            let p = (id - 1) as usize;
            let nonce = CheckedNonce::unchecked_for_tests(shares.nonce[p].clone());
            let prepared = Prepared::new(accept, shares.w1_bits[p].clone(), nonce);
            let allocator = Allocator::new(id as u8, seal_to, vec![Bank::new(vec![], vec![])]);
            let mut steps = TestSteps {
                prepared: Some(prepared),
                allocator: Mutex::new(allocator),
                events: vec![],
            };
            let setup = OnlineSetup {
                signing_set: &SIGNING_SET,
                coordinator: SIGNING_SET[0],
                message: MESSAGE,
                public_key,
                key_share: &key_shares[p],
                caller: CALLER,
                lanes,
                salt: [id as u8; 32],
                ledgers: LedgerSetup {
                    durable_root: Some(root),
                    scheme: Scheme::v1(THRESHOLD),
                    cap: 16,
                },
                rounds: OnlineRounds::NETWORKED_RUN,
            };
            let ctx = match Ctx::new(&end, THRESHOLD, crate::protocol::committee::Level::MlDsa65) {
                Ok(ctx) => ctx.with_faults(watch),
                Err(e) => return (Err(TestError::from(e)), vec![]),
            };
            let result = run(ctx, &mut steps, &setup).await.map(view);
            (result, steps.events)
        }
    })
}

/// The tombstones in every party's durable ledger under `root`.
fn spent_entries(root: &Path) -> usize {
    let public_key = dealer_free_keygen::<MlDsa65>(
        THRESHOLD,
        N_PARTIES,
        &mut ChaCha20Rng::seed_from_u64(0x4b45),
    )
    .0
    .pk;
    let key_ctx = key_context(&public_key.to_bytes());
    (1..=N_PARTIES as PartyId)
        .map(|id| {
            DurableLedger::open(
                root,
                id,
                &key_ctx,
                Scheme::v1(THRESHOLD),
                16,
                Box::new(SyncedWrite),
            )
            .expect("reopen")
            .spent_count()
        })
        .sum()
}

#[test]
fn the_driver_seals_before_round_1_and_consumes_before_the_reveal() {
    let root = ledger_root("order");
    let watch = RevealWatch::default();
    let ends = run_attempt(true, CALLER, &root, &watch);
    let order = [
        "before Commit",
        "after Commit",
        "before Seal",
        "after Seal",
        "before Round1",
        "after Round1",
        "before Round2",
        "after Round2",
    ];
    for (p, (result, events)) in ends.into_iter().enumerate() {
        let id = p as PartyId + 1;
        assert_eq!(events, order, "party {id}");
        let Ok(View::Online {
            seal_summary,
            spent,
            note,
            rows_sent,
        }) = result
        else {
            panic!("party {id}: no online part")
        };
        assert!(
            seal_summary.contains("entry=2 attempt=0"),
            "party {id}: {seal_summary}"
        );
        if SIGNING_SET.contains(&id) {
            assert!(spent, "party {id}: entry not consumed");
            assert!(
                note.starts_with("durable=consumed-before-reveal"),
                "party {id}: {note}"
            );
            assert_eq!(rows_sent, SIGNING_SET.len() as u64 - 1);
        } else {
            assert!(!spent, "party {id} is outside S");
            assert_eq!(note, "durable=none");
        }
    }
    let mut offered = watch.offered.lock().expect("reveal watch").clone();
    offered.sort_unstable();
    assert_eq!(offered, SIGNING_SET);
}

#[test]
fn a_rejected_clearance_ends_the_attempt_before_the_entry() {
    let root = ledger_root("gate");
    let watch = RevealWatch::default();
    for (p, (result, events)) in run_attempt(false, CALLER, &root, &watch)
        .into_iter()
        .enumerate()
    {
        assert!(
            matches!(result, Ok(View::Rejected)),
            "party {}: {result:?}",
            p + 1
        );
        assert!(events.is_empty(), "party {}: {events:?}", p + 1);
    }
    assert!(watch.offered.lock().expect("reveal watch").is_empty());
    assert_eq!(spent_entries(&root), 0);
}

#[test]
fn a_failed_seal_stops_the_attempt_before_the_ledger_and_the_reveal() {
    let root = ledger_root("seal");
    let watch = RevealWatch::default();
    let other = Caller {
        entry: CALLER.entry,
        attempt: CALLER.attempt + 1,
    };
    for (p, (result, events)) in run_attempt(true, other, &root, &watch)
        .into_iter()
        .enumerate()
    {
        assert!(
            matches!(result, Err(TestError::Alloc(AllocError::SealMismatch))),
            "party {}: {:?}",
            p + 1,
            result.as_ref().err()
        );
        assert_eq!(
            events,
            ["before Commit", "after Commit", "before Seal"],
            "party {}",
            p + 1
        );
    }
    assert!(watch.offered.lock().expect("reveal watch").is_empty());
    assert_eq!(spent_entries(&root), 0);
}

#[test]
fn the_key_context_is_the_networked_runs() {
    // The harness's test key (seed 0x5354B45, (n, T) = (5, 3)) and the key context of its
    // golden transcript (tests/golden/harness_65_3of5/summary.txt).
    let (coordinator, _) =
        dealer_free_keygen::<MlDsa65>(3, 5, &mut ChaCha20Rng::seed_from_u64(0x535_4B45));
    let key_ctx = key_context(&coordinator.pk.to_bytes());
    assert_eq!(
        durable_ledger::hex(&key_ctx),
        "9d4158756faf093d544c7165db6a38ea80379bdd10fbb907690f33b770f6da7c"
    );
}

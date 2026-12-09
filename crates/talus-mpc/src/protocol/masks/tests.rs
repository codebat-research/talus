//! Full-field masks between parties: honest committees get bits and values that reconstruct
//! to one mask in `[0, q)`; the faults of the networked run abort or take the expected branch.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use super::*;
use crate::protocol::test_support::{deal_triples, reconstruct, run_committee_with_timeout};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use talus_core::sharing::PartyId;

/// Round timeout of the test committees.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(5);
/// Coordinates in these tests.
const COORDINATES: usize = 6;
/// Triples dealt to each party: enough for two selection rounds and retries.
const TRIPLES: usize = 8 * COORDINATES * (MASK_BITS + 22);

/// A trusted dealer's triples, handed out in order, and the requests seen.
struct Dealt {
    triples: Vec<Triple>,
    requests: Vec<(String, usize, bool)>,
}

impl MaskTripleSource for Dealt {
    async fn take(&mut self, request: TripleRequest<'_>) -> Result<TakenTriples, String> {
        if request.count > self.triples.len() {
            return Err(format!(
                "{} triples requested, {} left",
                request.count,
                self.triples.len()
            ));
        }
        self.requests.push((
            request.phase.to_string(),
            request.count,
            request.from_reserve,
        ));
        let triples = self.triples.drain(..request.count).collect();
        Ok(TakenTriples {
            triples,
            note: None,
        })
    }
}

type PartyResult = Result<(Masks, Vec<(String, usize, bool)>, Vec<String>), ProtocolError>;

/// Runs the masks at every party of an (n, t) committee with `faults`.
fn run(n: usize, t: usize, faults: &(dyn FaultInjector + Sync)) -> Vec<PartyResult> {
    let mut dealer = ChaCha20Rng::seed_from_u64(0x3a5c);
    let triples = deal_triples(TRIPLES, t, n, &mut dealer);
    run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let mut source = Dealt {
            triples: triples[(id - 1) as usize].clone(),
            requests: vec![],
        };
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let mut stages = Vec::new();
            let rounds = MaskRounds::NETWORKED_RUN;
            let masks = full_field_masks(ctx, COORDINATES, &rounds, &mut source, &mut |s| {
                stages.push(s.to_string())
            })
            .await?;
            Ok((masks, source.requests, stages))
        }
    })
}

/// The value with shares `shares` (party order) at threshold `t`.
fn open(shares: &[u64], t: usize) -> u64 {
    reconstruct(shares, t)
}

#[test]
fn honest_committees_get_uniform_range_masks_in_both_forms() {
    for (n, t) in [(5, 3), (3, 2), (7, 4)] {
        let results: Vec<_> = run(n, t, &NoFaults)
            .into_iter()
            .map(|r| r.expect("honest"))
            .collect();
        let (first, requests, stages) = &results[0];
        assert_eq!(first.report.rounds, 1, "({n},{t})");
        assert_eq!(
            first.report.raw_candidates,
            CANDIDATES_PER_COORDINATE * COORDINATES
        );
        assert_eq!(
            stages,
            &["qmask_bits_r0", "qmask_range_r0[products_per_word=22]"]
        );
        let phases: Vec<&str> = requests.iter().map(|r| r.0.as_str()).collect();
        assert_eq!(phases, ["mbit_src_r0", "mbit_sq_r0", "qmask_range_r0"]);
        assert!(
            requests.iter().all(|r| !r.2),
            "round 0 draws from the main bank"
        );
        for j in 0..COORDINATES {
            let value: Vec<u64> = results.iter().map(|r| r.0.values[j]).collect();
            let value = open(&value, t);
            assert!(value < Q);
            let mut recomposed = 0;
            for i in 0..MASK_BITS {
                let bit: Vec<u64> = results.iter().map(|r| r.0.bits[j][i]).collect();
                let bit = open(&bit, t);
                assert!(bit <= 1, "({n},{t}) coordinate {j} bit {i}");
                recomposed += bit << i;
            }
            assert_eq!(recomposed, value, "({n},{t}) coordinate {j}");
        }
    }
}

/// The networked run's mask faults.
enum Fault {
    /// Party 5 adds 1 to its first share of the first opened square.
    SquareShare,
    /// Every party sets the first opened square to 0 (the zero-square retry).
    ZeroSquare,
    /// Every party multiplies the second opened square by a non-square.
    NonSquare,
    /// Every party sends the first coordinate to the refill path.
    Refill,
}

/// The round of the first square opening.
const FIRST_OPEN: Round = MaskRounds::NETWORKED_RUN.squares + 1;

impl FaultInjector for Fault {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let FaultTarget::FieldAt {
            round: FIRST_OPEN,
            values,
        } = target
        else {
            return;
        };
        match (self, point, party) {
            (Fault::SquareShare, FaultPoint::BitGeneration, 5) => values[0] = (values[0] + 1) % Q,
            (Fault::ZeroSquare, FaultPoint::OpenedSquares, _) => values[0] = 0,
            (Fault::NonSquare, FaultPoint::OpenedSquares, _) => {
                values[1] = values[1] * smallest_non_square() % Q
            }
            _ => {}
        }
    }

    fn force_branch(&self, point: FaultPoint, _party: PartyId) -> bool {
        matches!((self, point), (Fault::Refill, FaultPoint::MaskRefill))
    }
}

fn common_error(results: Vec<PartyResult>) -> String {
    let errors: Vec<String> = results
        .into_iter()
        .map(|r| r.map(|_| ()).expect_err("detected").to_string())
        .collect();
    assert!(errors.iter().all(|e| e == &errors[0]), "{errors:?}");
    errors[0].clone()
}

#[test]
fn a_wrong_square_share_aborts_at_the_square_opening() {
    let error = common_error(run(5, 3, &Fault::SquareShare));
    assert_eq!(
        error,
        "stage=qbit_square_open reason=[InconsistentShares(5)]"
    );
}

#[test]
fn a_non_square_aborts() {
    let error = common_error(run(5, 3, &Fault::NonSquare));
    assert_eq!(
        error,
        "stage=qbit_nonsquare: opened square is not a square mod q (abort)"
    );
}

#[test]
fn a_zero_square_is_retried_from_the_reserve() {
    for r in run(5, 3, &Fault::ZeroSquare) {
        let (masks, requests, _) = r.expect("retry succeeds");
        assert!(masks
            .report
            .notes
            .contains(&"qbits_r0[n=276,zero_retries=1,retry_passes=1]".to_string()));
        assert!(requests.contains(&("mbit_retry_src_r0_0".to_string(), 1, true)));
    }
}

#[test]
fn the_refill_branch_takes_a_second_selection_round() {
    for r in run(5, 3, &Fault::Refill) {
        let (masks, requests, stages) = r.expect("refill succeeds");
        assert_eq!(masks.report.rounds, 2);
        assert_eq!(
            masks.report.raw_candidates,
            CANDIDATES_PER_COORDINATE * (COORDINATES + 1)
        );
        assert!(stages.contains(&"qmask_range_r1[products_per_word=22]".to_string()));
        assert!(requests.contains(&("mbit_src_r1".to_string(), 46, true)));
        assert!(requests.contains(&("qmask_range_r1".to_string(), 44, true)));
    }
}

#[test]
fn committees_without_checkable_openings_are_refused() {
    let results = run_committee_with_timeout(3, ROUND_TIMEOUT, |_id, end| async move {
        // the step's own refusal, behind the context's gate (`Ctx::new` refuses n = T as well)
        let ctx = Ctx::any_shape(&end, 3);
        let mut source = Dealt {
            triples: vec![],
            requests: vec![],
        };
        let rounds = MaskRounds::NETWORKED_RUN;
        full_field_masks(ctx, 1, &rounds, &mut source, &mut |_| {}).await
    });
    assert!(results
        .iter()
        .all(|r| matches!(r, Err(ProtocolError::Unsupported(_)))));
}

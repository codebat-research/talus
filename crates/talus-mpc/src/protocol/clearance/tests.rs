//! Decomposition and clearance against FIPS 204, in the clear and between parties.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use super::super::checked_open::Q;
use super::super::decompose::{convert, public_word, shared_word, HIGH_BITS, LOW_BITS, WORD_BITS};
use super::super::lanes::{run_ready, BeaverMultiplier, ClearMultiplier, LaneCircuit, Wire};
use super::super::test_support::{deal_bits, deal_triples, reconstruct, run_committee};
use super::super::{Ctx, ProtocolError};
use super::*;
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use crate::transport::InProcessTransport;
use talus_core::level::{MlDsa65, MlDsaLevel};
use talus_core::sharing::PartyId;

const GAMMA2: u64 = MlDsa65::GAMMA2 as u64;
const BETA: u64 = MlDsa65::BETA as u64;
const ALPHA: u64 = 2 * GAMMA2;

/// Values of W around every rounding boundary, the FIPS 204 special case near q - 1, and the
/// clearance thresholds.
fn boundary_values() -> Vec<u64> {
    let mut w = vec![
        0,
        1,
        2,
        Q - 1,
        Q - 2,
        Q - GAMMA2,
        Q - GAMMA2 - 1,
        Q - GAMMA2 + 1,
    ];
    let offsets = [
        0,
        1,
        GAMMA2 - BETA - 1,
        GAMMA2 - BETA,
        GAMMA2,
        GAMMA2 + 1,
        GAMMA2 + BETA,
        GAMMA2 + BETA + 1,
        GAMMA2 + BETA + 2,
        ALPHA - 1,
    ];
    for m in 0..16u64 {
        for d in offsets {
            w.push(m * ALPHA + d);
        }
    }
    w.retain(|&v| v < Q);
    w
}

/// FIPS 204 reference: (w1, W mod alpha, clearance bit `|r0| < gamma2 - beta`).
fn reference(w: u64) -> (u64, u64, u64) {
    let (w1, r0) = talus_core::mldsa::decompose(w as u32, GAMMA2 as u32);
    let clear = (r0.unsigned_abs() as u64) < GAMMA2 - BETA;
    (w1 as u64, w % ALPHA, clear as u64)
}

fn bits_of(v: u64) -> Vec<u64> {
    (0..WORD_BITS).map(|i| (v >> i) & 1).collect()
}

fn word_value(word: &[Wire], lane: usize) -> u64 {
    word.iter()
        .enumerate()
        .map(|(i, b)| b.lane(lane) << i)
        .sum()
}

#[test]
fn clear_circuit_matches_fips_204() {
    let w = boundary_values();
    let mut rng = ChaCha20Rng::seed_from_u64(1);
    let r: Vec<u64> = w.iter().map(|_| rng.gen_range(0..Q)).collect();
    let opened: Vec<u64> = w.iter().zip(&r).map(|(a, b)| (a + b) % Q).collect();
    let r_bits: Vec<Vec<u64>> = r.iter().map(|&v| bits_of(v)).collect();
    let mut circuit = LaneCircuit::new(ClearMultiplier, w.len(), 0);
    let (d, pass) = run_ready(async {
        let mask = shared_word(&r_bits)?;
        let d = convert(&mut circuit, &public_word(&opened), &mask, GAMMA2).await?;
        let pass = lane_pass(&mut circuit, &d, GAMMA2, BETA).await?;
        Ok::<_, ProtocolError>((d, pass))
    })
    .expect("clear circuit");
    for (j, &wj) in w.iter().enumerate() {
        let got = (word_value(&d.high, j), word_value(&d.low, j), pass.lane(j));
        assert_eq!(got, reference(wj), "W = {wj}");
    }
    assert_eq!(circuit.products(), products_per_lane(GAMMA2, BETA).unwrap());
}

#[test]
fn another_gamma2_is_refused() {
    let mut circuit = LaneCircuit::new(ClearMultiplier, 1, 0);
    let zero = public_word(&[0]);
    // FIPS 204 has (q - 1) / 32 and (q - 1) / 88; any other value is refused
    let gamma2_other = (Q - 1) / 16;
    let err = run_ready(convert(&mut circuit, &zero, &zero, gamma2_other)).unwrap_err();
    assert!(matches!(err, ProtocolError::Unsupported(_)), "{err}");
}

#[test]
fn a_threshold_outside_the_committee_is_refused() {
    let net = crate::transport::InProcessNetwork::new(3);
    let end = net.endpoint(1);
    assert!(matches!(
        Ctx::new(&end, 0, crate::protocol::committee::Level::MlDsa65),
        Err(ProtocolError::Unsupported(_))
    ));
    assert!(matches!(
        Ctx::new(&end, 4, crate::protocol::committee::Level::MlDsa65),
        Err(ProtocolError::Unsupported(_))
    ));
    // n = T: the openings would have no redundancy
    assert!(matches!(
        Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65),
        Err(ProtocolError::Unsupported(_))
    ));
    // (3, 2) is validated at ML-DSA-65, not at ML-DSA-87
    assert!(Ctx::new(&end, 2, crate::protocol::committee::Level::MlDsa65).is_ok());
    assert!(matches!(
        Ctx::new(&end, 2, crate::protocol::committee::Level::MlDsa87),
        Err(ProtocolError::Unsupported(_))
    ));
    assert!(Ctx::unvalidated(&end, 2).is_ok());
}

/// One party's shares: high and low bits per lane (lane-major), the pass bits, and the
/// accept bit.
struct Shares {
    high: Vec<u64>,
    low: Vec<u64>,
    pass: Vec<u64>,
    accept: Accept,
}

/// Run decomposition, clearance and the accept bit at every party of an (n, t) committee on
/// the coefficients `w`, with the fault injector `faults` at every party.
fn run_networked(
    w: &[u64],
    t: usize,
    n: usize,
    faults: &(dyn FaultInjector + Sync),
) -> Vec<Result<Shares, ProtocolError>> {
    let k = w.len();
    let mut rng = ChaCha20Rng::seed_from_u64(7);
    let r: Vec<u64> = w.iter().map(|_| rng.gen_range(0..Q)).collect();
    let opened: Vec<u64> = w.iter().zip(&r).map(|(a, b)| (a + b) % Q).collect();
    let r_bits = deal_bits(&r, WORD_BITS, t, n, &mut rng);
    let per_lane = products_per_lane(GAMMA2, BETA).unwrap();
    let circuit_triples = deal_triples(k * per_lane, t, n, &mut rng);
    let accept_triples = deal_triples(tree_triples(k), t, n, &mut rng);
    run_committee(n, |id: PartyId, end: InProcessTransport| {
        let p = id as usize - 1;
        let mask_bits = r_bits[p].clone();
        let circuit_t = circuit_triples[p].clone();
        let accept_t = accept_triples[p].clone();
        let opened = opened.clone();
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let plan = RoundPlan::NETWORKED_RUN;
            let multiplier = BeaverMultiplier::new(ctx, circuit_t);
            let mut circuit = LaneCircuit::new(multiplier, k, plan.circuit);
            let mask = shared_word(&mask_bits)?;
            let d = convert(&mut circuit, &public_word(&opened), &mask, GAMMA2).await?;
            let pass = lane_pass(&mut circuit, &d, GAMMA2, BETA).await?;
            circuit.check_all_triples_used()?;
            let accept = accept_bit(ctx, &pass, accept_t, plan).await?;
            let lane_major = |word: &[Wire]| -> Vec<u64> {
                (0..k)
                    .flat_map(|j| word.iter().map(move |b| b.lane(j)))
                    .collect()
            };
            Ok(Shares {
                high: lane_major(&d.high),
                low: lane_major(&d.low),
                pass: pass.values().to_vec(),
                accept,
            })
        }
    })
}

/// The values behind `field(shares)` of the first `t` parties, as integers of `width` bits
/// per lane.
fn open_words(
    outputs: &[Shares],
    t: usize,
    width: usize,
    field: fn(&Shares) -> &Vec<u64>,
) -> Vec<u64> {
    let positions = field(&outputs[0]).len();
    let bits: Vec<u64> = (0..positions)
        .map(|pos| {
            let shares: Vec<u64> = outputs.iter().take(t).map(|o| field(o)[pos]).collect();
            reconstruct(&shares, t)
        })
        .collect();
    bits.chunks(width)
        .map(|lane| lane.iter().enumerate().map(|(i, &b)| b << i).sum())
        .collect()
}

fn check_committee(w: &[u64], t: usize, n: usize) {
    let outputs: Vec<Shares> = run_networked(w, t, n, &NoFaults)
        .into_iter()
        .map(|r| r.expect("honest run"))
        .collect();
    let high = open_words(&outputs, t, HIGH_BITS, |o| &o.high);
    let low = open_words(&outputs, t, LOW_BITS, |o| &o.low);
    let pass = open_words(&outputs, t, 1, |o| &o.pass);
    let mut all_pass = 1;
    for (j, &wj) in w.iter().enumerate() {
        assert_eq!(
            (high[j], low[j], pass[j]),
            reference(wj),
            "({t},{n}) W = {wj}"
        );
        all_pass &= pass[j];
    }
    for o in &outputs {
        assert_eq!(o.accept.value, all_pass, "accept bit ({t},{n})");
        assert_eq!(o.accept, outputs[0].accept);
    }
}

#[test]
fn committees_compute_fips_204_on_shares() {
    let mut rng = ChaCha20Rng::seed_from_u64(3);
    let passing: Vec<u64> = (0..9)
        .map(|m| m * ALPHA + rng.gen_range(0..GAMMA2 - BETA))
        .collect();
    check_committee(&passing, 3, 5);
    check_committee(&passing, 2, 3);
    check_committee(&boundary_values()[..24], 3, 5);
    check_committee(&boundary_values()[24..48], 4, 7);
}

/// Adds 1 to the first share party 5 sends in every checked opening of the circuit.
struct SkewParty5;

impl FaultInjector for SkewParty5 {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        if let (FaultPoint::ConversionOpening, 5, FaultTarget::Field(v)) = (point, party, target) {
            v[0] = (v[0] + 1) % Q;
        }
    }
}

#[test]
fn a_share_off_the_polynomial_aborts_every_party() {
    let w: Vec<u64> = (0..4).map(|m| m * ALPHA).collect();
    for result in run_networked(&w, 3, 5, &SkewParty5) {
        match result {
            Err(ProtocolError::InconsistentOpening { round, reason }) => {
                assert_eq!(round, RoundPlan::NETWORKED_RUN.circuit);
                assert!(reason.contains("InconsistentShares"), "{reason}");
            }
            Err(other) => panic!("unexpected error {other}"),
            Ok(_) => panic!("the fault was not detected"),
        }
    }
}

/// Adds 1 to the first share party 5 sends in its `call`-th checked opening (counting from 1),
/// and leaves every other opening alone.
struct SkewOneOpening {
    call: usize,
    seen: std::sync::atomic::AtomicUsize,
}

impl SkewOneOpening {
    fn new(call: usize) -> Self {
        Self {
            call,
            seen: std::sync::atomic::AtomicUsize::new(0),
        }
    }
}

impl FaultInjector for SkewOneOpening {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let (FaultPoint::ConversionOpening, 5, FaultTarget::Field(v)) = (point, party, target)
        else {
            return;
        };
        let this_call = self.seen.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
        if this_call == self.call {
            v[0] = (v[0] + 1) % Q;
        }
    }
}

/// The rounds of the decomposition and clearance circuit on `w` (evaluated in the clear with a
/// shared mask, as between parties) and the AND-tree rounds of an honest run at (3, 5).
fn honest_round_counts(w: &[u64]) -> (u64, u64) {
    let zero_bits: Vec<Vec<u64>> = w.iter().map(|_| bits_of(0)).collect();
    let mut circuit = LaneCircuit::new(ClearMultiplier, w.len(), 0);
    run_ready(async {
        let mask = shared_word(&zero_bits)?;
        let d = convert(&mut circuit, &public_word(w), &mask, GAMMA2).await?;
        lane_pass(&mut circuit, &d, GAMMA2, BETA).await?;
        Ok::<_, ProtocolError>(())
    })
    .expect("clear circuit");
    let honest = run_networked(w, 3, 5, &NoFaults);
    let tree_rounds = honest[0].as_ref().expect("honest run").accept.tree_rounds;
    (circuit.rounds(), tree_rounds)
}

/// Every party aborts with `InconsistentOpening` at `round`.
fn assert_all_abort_at(results: Vec<Result<Shares, ProtocolError>>, round: Round) {
    for result in results {
        match result {
            Err(ProtocolError::InconsistentOpening { round: r, reason }) => {
                assert_eq!(r, round);
                assert!(reason.contains("InconsistentShares"), "{reason}");
            }
            Err(other) => panic!("unexpected error {other}"),
            Ok(_) => panic!("the fault in round {round} was not detected"),
        }
    }
}

#[test]
fn a_fault_in_a_later_opening_aborts_at_that_opening() {
    let w: Vec<u64> = (0..4).map(|m| m * ALPHA + 7).collect();
    let plan = RoundPlan::NETWORKED_RUN;
    let (circuit, tree) = honest_round_counts(&w);
    assert!(
        circuit > 2 && tree > 0,
        "the run has later openings to fault"
    );
    // A middle round of the circuit, the first round of the AND tree, and the accept bit.
    let cases = [
        (circuit as usize / 2, plan.circuit + circuit / 2 - 1),
        (circuit as usize + 1, plan.tree),
        ((circuit + tree) as usize + 1, plan.accept),
    ];
    for (call, round) in cases {
        let faults = SkewOneOpening::new(call);
        assert_all_abort_at(run_networked(&w, 3, 5, &faults), round);
    }
}

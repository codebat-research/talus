//! The bridge between parties: the GF(2^8) shares open to the F_q-shared bits; a wrong share of
//! `d` aborts every party at the opening.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use super::*;
use crate::boolean::{bopen, bshare};
use crate::protocol::lanes::Wire;
use crate::protocol::test_support::{deal_triples, run_committee_with_timeout, shamir};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use talus_core::sharing::PartyId;

/// Round timeout of the test committees.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);
/// Bits per lane (the width of `w1` at ML-DSA-65).
const WIDTH: usize = 4;
/// Lanes of the test (more than one polynomial of packed openings).
const LANES: usize = 300;

/// Every party's inputs: `(bit word, daBits (binary, field), triples)`, and the bits in the
/// clear (`[lane][bit]`).
struct Inputs {
    words: Vec<Word>,
    binary: Vec<Vec<u8>>,
    field: Vec<Vec<u32>>,
    triples: Vec<Vec<Triple>>,
    bits: Vec<Vec<u8>>,
}

fn inputs(n: usize, t: usize) -> Inputs {
    let mut rng = ChaCha20Rng::seed_from_u64(0xb1d6e);
    let bits: Vec<Vec<u8>> = (0..LANES)
        .map(|_| (0..WIDTH).map(|_| rng.gen_range(0..2)).collect())
        .collect();
    let mut wires = vec![vec![vec![0u64; LANES]; WIDTH]; n];
    for (j, lane) in bits.iter().enumerate() {
        for (i, &bit) in lane.iter().enumerate() {
            let shares = shamir(u64::from(bit), t, n, &mut rng);
            for p in 0..n {
                wires[p][i][j] = shares[p];
            }
        }
    }
    let words = wires
        .into_iter()
        .map(|w| w.into_iter().map(Wire::Shared).collect())
        .collect();
    let (mut binary, mut field) = (vec![Vec::new(); n], vec![Vec::new(); n]);
    for _ in 0..LANES * WIDTH {
        let r: u8 = rng.gen_range(0..2);
        let gf = bshare(r, t, n, &mut rng).expect("sharing");
        let fq = shamir(u64::from(r), t, n, &mut rng);
        for p in 0..n {
            binary[p].push(gf[p].value);
            field[p].push(fq[p] as u32);
        }
    }
    let triples = deal_triples(LANES * WIDTH, t, n, &mut rng);
    Inputs {
        words,
        binary,
        field,
        triples,
        bits,
    }
}

/// One party's result: its GF(2^8) shares, lane by lane.
type PartyResult = Result<Vec<Vec<BitShare>>, ProtocolError>;

fn run(n: usize, t: usize, faults: &(dyn FaultInjector + Sync)) -> (Inputs, Vec<PartyResult>) {
    let inputs = inputs(n, t);
    let results = run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let p = (id - 1) as usize;
        let inputs = &inputs;
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let dabits = DaBits {
                binary: &inputs.binary[p],
                field: &inputs.field[p],
            };
            to_binary(
                ctx,
                &inputs.words[p],
                dabits,
                &inputs.triples[p],
                BridgeRounds::NETWORKED_RUN,
            )
            .await
        }
    });
    (inputs, results)
}

#[test]
fn the_binary_shares_open_to_the_field_bits() {
    for (n, t) in [(5, 3), (7, 4), (3, 2)] {
        let (inputs, results) = run(n, t, &NoFaults);
        let shares: Vec<Vec<Vec<BitShare>>> =
            results.into_iter().map(|r| r.expect("honest")).collect();
        for j in 0..LANES {
            for i in 0..WIDTH {
                let column: Vec<BitShare> = shares.iter().map(|s| s[j][i]).collect();
                assert_eq!(
                    bopen(&column[..t]),
                    inputs.bits[j][i],
                    "({n},{t}) lane {j} bit {i}"
                );
                assert_eq!(
                    bopen(&column),
                    inputs.bits[j][i],
                    "({n},{t}) lane {j} bit {i}, all shares"
                );
            }
        }
    }
}

/// Party 5 adds 1 to the first share of `d` it sends.
struct WrongDelta;

impl FaultInjector for WrongDelta {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let deltas = BridgeRounds::NETWORKED_RUN.deltas;
        if let (FaultPoint::BitGeneration, 5, FaultTarget::FieldAt { round, values }) =
            (point, party, target)
        {
            if round == deltas {
                values[0] = (values[0] + 1) % Q;
            }
        }
    }
}

#[test]
fn a_wrong_share_of_d_aborts_every_party() {
    let (_, results) = run(5, 3, &WrongDelta);
    for r in results {
        let error = r.expect_err("detected").to_string();
        assert_eq!(
            error,
            "stage=qbridge_delta_open reason=[InconsistentShares(5)]"
        );
    }
}

#[test]
fn counts_that_do_not_match_are_refused() {
    let inputs = inputs(5, 3);
    let results = run_committee_with_timeout(5, ROUND_TIMEOUT, |id, end| {
        let p = (id - 1) as usize;
        let inputs = &inputs;
        async move {
            let ctx = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65)?;
            let short = &inputs.field[p][1..];
            let dabits = DaBits {
                binary: &inputs.binary[p],
                field: short,
            };
            to_binary(
                ctx,
                &inputs.words[p],
                dabits,
                &inputs.triples[p],
                BridgeRounds::NETWORKED_RUN,
            )
            .await
        }
    });
    assert!(results
        .iter()
        .all(|r| matches!(r, Err(ProtocolError::Shape(_)))));
}

//! Unit tests of the allocator's rules, the controls and the fixtures.

use super::controls;
use super::fixtures::{self, Fixture};
use super::sizing::{MainBank, NonceCheck, SizingInput};
use super::*;
use crate::protocol::nonce::NonceParams;
use talus_core::level::{MlDsa65, MlDsaLevel};

const CURRENT: Caller = Caller {
    entry: 2,
    attempt: 1,
};
const ME: u8 = 3;

fn allocator(gf: usize, da: usize, fq: usize) -> Allocator {
    let gf_triples: Vec<GfTriple> = (0..gf).map(|i| (i as u8, 1, 2)).collect();
    let dabits: Vec<DaBit> = (0..da).map(|i| ((i % 2) as u8, i as u32)).collect();
    let fq_triples: Vec<FqTriple> = (0..fq).map(|i| (i as u32, 1, 2)).collect();
    Allocator::new(
        ME,
        CURRENT,
        vec![Bank::new(gf_triples, dabits).with_fq(fq_triples)],
    )
}

#[test]
fn slices_are_consecutive_and_logged() {
    let mut al = allocator(10, 10, 10);
    assert_eq!(
        al.gf_triples(CURRENT, 0, "a", ME, 3).unwrap(),
        vec![(0, 1, 2), (1, 1, 2), (2, 1, 2)]
    );
    assert_eq!(al.gf_triples(CURRENT, 0, "b", ME, 2).unwrap()[0], (3, 1, 2));
    assert_eq!(
        al.dabits(CURRENT, 0, "c", ME, 2).unwrap(),
        (vec![0, 1], vec![0, 1])
    );
    assert_eq!(
        al.fq_triples(CURRENT, 0, "d", ME, 1).unwrap(),
        vec![(0, 1, 2)]
    );
    assert_eq!(
        al.log(),
        [
            "2|1|b0|a:gf[0..3)",
            "2|1|b0|b:gf[3..5)",
            "2|1|b0|c:da[0..2)",
            "2|1|b0|d:q[0..1)"
        ]
    );
    assert_eq!(
        al.summary(),
        "entry=2 attempt=1 phases=4 b0:gf=5/10,da=2/10,q=1/10"
    );
}

#[test]
fn every_refusal_has_the_networked_text() {
    let mut al = allocator(2, 2, 2);
    al.gf_triples(CURRENT, 0, "p", ME, 1).unwrap();
    let stale = Caller {
        entry: 2,
        attempt: 0,
    };
    let cases: Vec<(Result<Vec<GfTriple>, AllocError>, &str)> = vec![
        (al.gf_triples(CURRENT, 0, "p", ME, 1), "allocator: phase 2|1|b0|p already allocated (replay refused)"),
        (al.gf_triples(CURRENT, 0, "q", ME, 2), "allocator: GF shortage in bank 0 (2 requested, 1 left)"),
        (al.gf_triples(CURRENT, 0, "r", ME + 1, 1), "allocator: point 4 != own point 3"),
        (al.gf_triples(stale, 0, "s", ME, 1), "allocator: context (entry 2, attempt 0) != current (2, 1): stale attempt or context mismatch refused"),
        (al.gf_triples(CURRENT, 9, "t", ME, 1), "allocator: bank 9 absent"),
    ];
    for (result, text) in cases {
        assert_eq!(result.unwrap_err().to_string(), text);
    }
    let da = al.dabits(CURRENT, 0, "u", ME, 3).unwrap_err();
    assert_eq!(
        da.to_string(),
        "allocator: daBit shortage in bank 0 (3 requested, 2 left)"
    );
    let fq = al.fq_triples(CURRENT, 0, "v", ME, 3).unwrap_err();
    assert_eq!(
        fq.to_string(),
        "allocator: F_q triple shortage in bank 0 (3 requested, 2 left)"
    );
    assert_eq!(
        al.seal(stale).unwrap_err().to_string(),
        "seal: entry/attempt mismatch"
    );
    assert_eq!(
        al.seal(CURRENT).unwrap(),
        "entry=2 attempt=1 phases=1 b0:gf=1/2,da=0/2,q=0/2"
    );
    let sealed = al.gf_triples(CURRENT, 0, "w", ME, 1).unwrap_err();
    assert_eq!(
        sealed.to_string(),
        "allocator: sealed (entry already bound to the ledger); allocation refused"
    );
    assert_eq!(
        al.add_fq_bank(vec![]).unwrap_err().to_string(),
        "q fallback bank after seal"
    );
    assert_eq!(
        al.add_refill_bank(1, vec![], vec![])
            .unwrap_err()
            .to_string(),
        "refill bank 1 out of order or after seal"
    );
}

#[test]
fn refill_banks_come_in_round_order() {
    let mut al = allocator(1, 1, 1);
    assert!(al.add_refill_bank(2, vec![], vec![]).is_err());
    al.add_refill_bank(1, vec![(7, 7, 7)], vec![(1, 5)])
        .unwrap();
    assert_eq!(
        al.gf_triples(CURRENT, 1, "x", ME, 1).unwrap(),
        vec![(7, 7, 7)]
    );
    assert_eq!(al.add_fq_bank(vec![(1, 1, 1)]).unwrap(), 2);
}

#[test]
fn the_controls_hold_and_leave_two_empty_phases() {
    let mut al = allocator(4, 4, 4);
    let result = controls::run(&mut al, 4, 4);
    let text = result.to_string();
    assert_eq!(text, "alloc_controls[phase_replay=true shortage=true wrong_point=true reuse=true late_write=true stale_attempt=true wrong_entry=true absent_bank=true q_replay=true q_shortage=true q_ctx=true q_point=true]");
    assert_eq!(
        al.summary(),
        "entry=2 attempt=1 phases=2 b0:gf=0/4,da=0/4,q=0/4"
    );
}

#[test]
fn the_fixtures_cause_their_refusals() {
    let mut al = allocator(4, 4, 4);
    fixtures::apply(&mut al, &Fixture::TruncateGf { keep: 3 });
    assert!(matches!(
        al.gf_triples(CURRENT, 0, "a", ME, 4),
        Err(AllocError::GfShortage { left: 3, .. })
    ));
    fixtures::apply(&mut al, &Fixture::TruncateGf { keep: usize::MAX });
    assert_eq!(
        al.summary(),
        "entry=2 attempt=1 phases=0 b0:gf=0/3,da=0/4,q=0/4"
    );
    fixtures::apply(&mut al, &Fixture::DropLastFq);
    assert!(matches!(
        al.fq_triples(CURRENT, 0, "b", ME, 4),
        Err(AllocError::FqShortage { left: 3, .. })
    ));
    fixtures::apply(
        &mut al,
        &Fixture::Allocated {
            phases: vec!["nq_bitness".into()],
        },
    );
    assert!(matches!(
        al.fq_triples(CURRENT, 0, "nq_bitness", ME, 0),
        Err(AllocError::Replay(_))
    ));
    fixtures::apply(&mut al, &Fixture::OwnPoint { point: 4 });
    assert!(matches!(
        al.dabits(CURRENT, 0, "c", ME, 1),
        Err(AllocError::WrongPoint { point: 3, own: 4 })
    ));
    fixtures::apply(&mut al, &Fixture::Attempt { attempt: 2 });
    assert!(matches!(
        al.dabits(CURRENT, 0, "d", 4, 1),
        Err(AllocError::StaleCaller { .. })
    ));
}

#[test]
fn the_measured_main_bank_is_sized_as_in_the_networked_run() {
    let nonce = NonceParams::for_level::<MlDsa65>(5).unwrap();
    let k = MlDsa65::K * talus_core::params::N;
    let kn = MlDsa65::L * talus_core::params::N;
    let input = SizingInput {
        coordinates: k,
        checked_lanes: kn,
        committee_size: 5,
        threshold: 3,
        nonce: &nonce,
        nonce_check: NonceCheck::FieldRange,
        full_field_masks: true,
        reserve_bits: 64,
        gamma2: u64::from(MlDsa65::GAMMA2),
        beta: u64::from(MlDsa65::BETA),
    };
    let plan = MainBank::plan(&input).unwrap();
    let (rp, pl) = (plan.range_products_per_word, plan.products_per_lane);
    let reserve = 2 * 64 + 2 * (2 * 23 * 2 + 2 * rp);
    let expected = crate::protocol::nonce::range_check_triples(&nonce, kn * 5)
        + 2 * (2 * k * 23)
        + 2 * k * rp
        + k * pl
        + (k - 1)
        + 4 * k
        + reserve;
    assert_eq!(
        (
            plan.gf_triples,
            plan.dabits,
            plan.fq_triples,
            plan.reserve_fq_triples
        ),
        (0, 4 * k, expected, reserve)
    );
}

/// The terms of the main bank that depend on the committee, at the committees of the derivation
/// (`n = 2T - 1`, ML-DSA-65, with the bridge bucket size of `bank::bucket_bound`): the F_q
/// triples of the nonce range check
/// (`L N n (2 w(n) - 2)`), the bridge daBits and their bucket parameters, and the raw bits each
/// supplier deals (`O + g M`). The other terms depend on the level only.
#[test]
fn the_main_bank_is_sized_per_committee() {
    let k = MlDsa65::K * talus_core::params::N;
    let kn = MlDsa65::L * talus_core::params::N;
    // (n, T, nonce F_q triples, bridge g, raw bits per supplier)
    let derived = [
        (3, 2, 138_240, 23, 150_528),
        (5, 3, 217_600, 23, 150_528),
        (9, 5, 368_640, 24, 156_672),
        (19, 10, 729_600, 24, 156_672),
    ];
    for (n, t, nonce_triples, g, raw_per_supplier) in derived {
        let nonce = NonceParams::for_level::<MlDsa65>(n).unwrap();
        let input = SizingInput {
            coordinates: k,
            checked_lanes: kn,
            committee_size: n,
            threshold: t,
            nonce: &nonce,
            nonce_check: NonceCheck::FieldRange,
            full_field_masks: true,
            reserve_bits: 0,
            gamma2: u64::from(MlDsa65::GAMMA2),
            beta: u64::from(MlDsa65::BETA),
        };
        let plan = MainBank::plan(&input).unwrap();
        let at_five = {
            let five = NonceParams::for_level::<MlDsa65>(5).unwrap();
            MainBank::plan(&SizingInput {
                committee_size: 5,
                threshold: 3,
                nonce: &five,
                ..input
            })
            .unwrap()
        };
        assert_eq!(
            crate::protocol::nonce::range_check_triples(&nonce, kn * n),
            nonce_triples,
            "({n},{t})"
        );
        assert_eq!(
            plan.fq_triples as i64 - at_five.fq_triples as i64 + 217_600,
            nonce_triples as i64,
            "({n},{t}): only the nonce term changes"
        );
        assert_eq!(plan.dabits, 4 * k, "({n},{t})");
        assert_eq!(
            plan.buckets,
            crate::protocol::bank::BucketParams {
                bucket_size: g,
                audited: 9216
            },
            "({n},{t})"
        );
        assert_eq!(
            plan.buckets.audited + plan.buckets.bucket_size * plan.dabits,
            raw_per_supplier,
            "({n},{t})"
        );
    }
}

/// One committee of the derivation at a level: `(n, T)`, the F_q triples of the nonce range
/// check, the bridge bucket size, the raw bits each supplier deals (`O + g M`) and the F_q
/// triples of the main bank without reserve.
type LevelRow = (usize, usize, usize, usize, usize, usize);

/// The main bank of the level `L` at `rows`, with `products_per_lane` per coordinate and `w1_bits`
/// bridge daBits per coordinate (audit `O = 3 M / 2`).
fn check_level_rows<L: MlDsaLevel>(products_per_lane: usize, w1_bits: usize, rows: &[LevelRow]) {
    let k = L::K * talus_core::params::N;
    let kn = L::L * talus_core::params::N;
    let dabits = w1_bits * k;
    for &(n, t, nonce_triples, g, raw_per_supplier, fq_triples) in rows {
        let nonce = NonceParams::for_level::<L>(n).unwrap();
        let input = SizingInput {
            coordinates: k,
            checked_lanes: kn,
            committee_size: n,
            threshold: t,
            nonce: &nonce,
            nonce_check: NonceCheck::FieldRange,
            full_field_masks: true,
            reserve_bits: 0,
            gamma2: u64::from(L::GAMMA2),
            beta: u64::from(L::BETA),
        };
        let plan = MainBank::plan(&input).unwrap();
        assert_eq!(
            crate::protocol::nonce::range_check_triples(&nonce, kn * n),
            nonce_triples,
            "({n},{t})"
        );
        assert_eq!(plan.products_per_lane, products_per_lane, "({n},{t})");
        assert_eq!(plan.dabits, dabits, "({n},{t})");
        assert_eq!(
            plan.buckets,
            crate::protocol::bank::BucketParams {
                bucket_size: g,
                audited: 3 * dabits / 2
            },
            "({n},{t})"
        );
        assert_eq!(
            plan.buckets.audited + plan.buckets.bucket_size * plan.dabits,
            raw_per_supplier,
            "({n},{t})"
        );
        assert_eq!(plan.fq_triples, fq_triples, "({n},{t})");
    }
}

/// The main bank at ML-DSA-44 and ML-DSA-87 at the committees `n = 2T - 1`, `T = 2, 3, 5, 10`
/// ML-DSA-44: 6 bits of `w1`, so the bridge batch is the measured one
/// (`M = 6144`, `O = 9216`) and its bucket sizes are ML-DSA-65's; 304 products per coordinate.
/// ML-DSA-87: `M = 8192`, `O = 12288`, the ML-DSA-65 bucket sizes (the bucket rule is evaluated
/// at the measured batch, see `bank::bucket_bound`); 185 products.
/// These levels are not validated (`protocol::committee`); the sizing is level-generic.
#[test]
fn the_main_bank_is_sized_per_committee_at_ml_dsa_44_and_87() {
    use talus_core::level::{MlDsa44, MlDsa87};
    check_level_rows::<MlDsa44>(
        304,
        6,
        &[
            (3, 2, 98_304, 23, 150_528, 556_031),
            (5, 3, 153_600, 23, 150_528, 611_327),
            (9, 5, 258_048, 24, 156_672, 715_775),
            (19, 10, 505_856, 24, 156_672, 963_583),
        ],
    );
    check_level_rows::<MlDsa87>(
        185,
        4,
        &[
            (3, 2, 193_536, 23, 200_704, 861_183),
            (5, 3, 304_640, 23, 200_704, 972_287),
            (9, 5, 516_096, 24, 208_896, 1_183_743),
            (19, 10, 1_021_440, 24, 208_896, 1_689_087),
        ],
    );
    // ML-DSA-65 at (5, 3) by the same rows: the measured bank without reserve
    check_level_rows::<MlDsa65>(186, 4, &[(5, 3, 217_600, 23, 150_528, 719_871)]);
}

/// The refill round layout as bounds: at most 100 pending coordinates per mask round, mask
/// rounds below 200 (`refill::check_layout`, applied by `refill::refill_bank` before it sends
/// anything).
#[test]
fn the_refill_layout_is_bounded() {
    use super::refill::{check_layout, RefillRequest, REFILL_MAX_PENDING, REFILL_MAX_ROUNDS};
    use crate::protocol::bank::{BitCheck, Encoding};
    use crate::protocol::ProtocolError;
    let request = |round: u64, pending: usize| RefillRequest {
        caller: CURRENT,
        round,
        pending,
        check: BitCheck::PerWitness,
        encoding: Encoding::Test,
        chunk_bytes: 1,
    };
    assert_eq!((REFILL_MAX_PENDING, REFILL_MAX_ROUNDS), (100, 200));
    assert_eq!(check_layout(&request(1, 100)), Ok(()));
    assert_eq!(check_layout(&request(199, 2)), Ok(()));
    assert!(matches!(
        check_layout(&request(1, 101)),
        Err(ProtocolError::Unsupported(_))
    ));
    assert!(matches!(
        check_layout(&request(200, 1)),
        Err(ProtocolError::Unsupported(_))
    ));
}

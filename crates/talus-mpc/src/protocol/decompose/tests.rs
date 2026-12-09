//! The decomposition and the clearance bit at every level against FIPS 204: the corner rows of
//! each level, a random sample, the product and round counts, and (ignored: long) every `W` in
//! `[0, q)`. The reference is FIPS 204 Algorithm 36 written out below, checked against
//! `talus_core::mldsa::decompose` on every value it is used for.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};

use super::super::clearance::{lane_pass, products_per_lane};
use super::super::lanes::{run_ready, ClearMultiplier};
use super::*;

/// The constants of one parameter set.
#[derive(Clone, Copy, Debug)]
struct Params {
    name: &'static str,
    gamma2: u64,
    beta: u64,
}

impl Params {
    fn of<L: MlDsaLevel>(name: &'static str) -> Self {
        Params {
            name,
            gamma2: L::GAMMA2 as u64,
            beta: L::BETA as u64,
        }
    }

    fn alpha(self) -> u64 {
        2 * self.gamma2
    }

    /// `(q - 1) / alpha`: 44 at ML-DSA-44, 16 at ML-DSA-65 and ML-DSA-87.
    fn blocks(self) -> u64 {
        (Q - 1) / self.alpha()
    }
}

fn levels() -> [Params; 3] {
    [
        Params::of::<MlDsa44>("ML-DSA-44"),
        Params::of::<MlDsa65>("ML-DSA-65"),
        Params::of::<MlDsa87>("ML-DSA-87"),
    ]
}

/// FIPS 204 Algorithm 36 (`Decompose`) for `0 <= r < q`: `r0 = r mod+- alpha` in
/// `(-gamma2, gamma2]`; if `r - r0 = q - 1` then `(0, r0 - 1)`, else `((r - r0) / alpha, r0)`.
fn fips_decompose(r: u64, gamma2: u64) -> (u64, i64) {
    let alpha = 2 * gamma2;
    let mut r0 = (r % alpha) as i64;
    if r0 > gamma2 as i64 {
        r0 -= alpha as i64;
    }
    let quotient_part = r as i64 - r0;
    if quotient_part == Q as i64 - 1 {
        (0, r0 - 1)
    } else {
        ((quotient_part / alpha as i64) as u64, r0)
    }
}

/// `(w1, W mod alpha, [|r0| < gamma2 - beta])` of FIPS 204 for `w`.
fn reference(w: u64, p: Params) -> (u64, u64, u64) {
    let (w1, r0) = fips_decompose(w, p.gamma2);
    let clear = r0.unsigned_abs() < p.gamma2 - p.beta;
    (w1, w % p.alpha(), clear as u64)
}

/// [`reference`], checked against `talus_core::mldsa::decompose`.
fn checked_reference(w: u64, p: Params) -> (u64, u64, u64) {
    let (w1, r0) = fips_decompose(w, p.gamma2);
    let (core_w1, core_r0) = talus_core::mldsa::decompose(w as u32, p.gamma2 as u32);
    assert_eq!(
        (w1, r0),
        (u64::from(core_w1), i64::from(core_r0)),
        "{} W = {w}: the two references differ",
        p.name
    );
    reference(w, p)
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

/// What the clear circuit gives for a batch of lanes: per lane `(w1, W mod alpha, pass)`, and
/// the circuit's products and rounds.
struct ClearRun {
    lanes: Vec<(u64, u64, u64)>,
    products: usize,
    rounds: u64,
}

/// Conversion (`opened = W + mask`, the mask shared), decomposition and clearance of every `w`
/// in the clear. Checks the output widths against [`high_bits`] and [`low_bits`].
fn clear_run(w: &[u64], mask: &[u64], p: Params) -> ClearRun {
    let opened: Vec<u64> = w.iter().zip(mask).map(|(a, b)| (a + b) % Q).collect();
    let mask_bits: Vec<Vec<u64>> = mask.iter().map(|&v| bits_of(v)).collect();
    let mut circuit = LaneCircuit::new(ClearMultiplier, w.len(), 0);
    let (d, pass) = run_ready(async {
        let mask = shared_word(&mask_bits)?;
        let d = convert(&mut circuit, &public_word(&opened), &mask, p.gamma2).await?;
        let pass = lane_pass(&mut circuit, &d, p.gamma2, p.beta).await?;
        Ok::<_, ProtocolError>((d, pass))
    })
    .expect("clear circuit");
    assert_eq!(d.high.len(), high_bits(p.gamma2).unwrap(), "{}", p.name);
    assert_eq!(d.low.len(), low_bits(p.gamma2).unwrap(), "{}", p.name);
    let lanes = (0..w.len())
        .map(|j| (word_value(&d.high, j), word_value(&d.low, j), pass.lane(j)))
        .collect();
    ClearRun {
        lanes,
        products: circuit.products(),
        rounds: circuit.rounds(),
    }
}

/// The corner rows of a level: both sides of every rounding and clearance boundary in every
/// block, the FIPS 204 stripe `W - r0 = q - 1` (its start, the one residue where the plain
/// comparison passes and FIPS 204 does not, its neighbours) and the top of the range.
fn corner_rows(p: Params) -> Vec<u64> {
    let (g, b, alpha) = (p.gamma2, p.beta, p.alpha());
    let mut w = vec![
        0,
        1,
        Q - 1,
        Q - 2,
        Q - g - 1,
        Q - g,
        Q - g + 1,
        Q - g + b - 1,
        Q - g + b,
        Q - g + b + 1,
    ];
    let offsets = [
        0,
        1,
        g - b - 1,
        g - b,
        g,
        g + 1,
        g + b,
        g + b + 1,
        g + b + 2,
        alpha - 1,
    ];
    for m in 0..=p.blocks() {
        w.extend(offsets.iter().map(|d| m * alpha + d));
    }
    w.retain(|&v| v < Q);
    w
}

#[test]
fn the_corner_rows_match_fips_204_at_every_level() {
    let mut rng = ChaCha20Rng::seed_from_u64(44);
    for p in levels() {
        let w = corner_rows(p);
        let mask: Vec<u64> = w.iter().map(|_| rng.gen_range(0..Q)).collect();
        let run = clear_run(&w, &mask, p);
        for (j, &wj) in w.iter().enumerate() {
            assert_eq!(
                run.lanes[j],
                checked_reference(wj, p),
                "{} W = {wj}",
                p.name
            );
        }
    }
}

/// The rows of the ML-DSA-44 corner table that the circuit treats specially: `q - 1` (the
/// reduction of `H = 44` to 0, `r0 = -1`), the stripe's start `q - gamma2`, and
/// `q - gamma2 + beta`, where `x = gamma2 + beta + 1` passes the comparison and the corner
/// term must clear it.
#[test]
fn the_special_rows_at_ml_dsa_44() {
    let p = Params::of::<MlDsa44>("ML-DSA-44");
    let (g, b) = (p.gamma2, p.beta);
    let w = [
        Q - 1,
        Q - g,
        Q - g + b - 1,
        Q - g + b,
        Q - g + b + 1,
        43 * p.alpha() + g,
    ];
    let run = clear_run(&w, &[0; 6], p);
    assert_eq!(run.lanes[0], (0, 0, 1), "q - 1: FIPS (0, -1), passes");
    // q = 44 alpha + 1, so q - gamma2 = 43 alpha + gamma2 + 1
    assert_eq!(run.lanes[1], (0, g + 1, 0), "q - gamma2: FIPS (0, -gamma2)");
    assert_eq!(run.lanes[2], (0, g + b, 0));
    assert_eq!(run.lanes[3], (0, g + b + 1, 0), "the corner term clears it");
    assert_eq!(run.lanes[4], (0, g + b + 2, 1));
    assert_eq!(run.lanes[5], (43, g, 0), "the largest w1");
    for (j, &wj) in w.iter().enumerate() {
        assert_eq!(run.lanes[j], checked_reference(wj, p), "W = {wj}");
    }
}

#[test]
fn a_random_sample_matches_fips_204_at_every_level() {
    let mut rng = ChaCha20Rng::seed_from_u64(87);
    for p in levels() {
        let w: Vec<u64> = (0..4096).map(|_| rng.gen_range(0..Q)).collect();
        let mask: Vec<u64> = w.iter().map(|_| rng.gen_range(0..Q)).collect();
        let run = clear_run(&w, &mask, p);
        for (j, &wj) in w.iter().enumerate() {
            assert_eq!(
                run.lanes[j],
                checked_reference(wj, p),
                "{} W = {wj}",
                p.name
            );
        }
    }
}

/// Products and rounds per lane of conversion, decomposition and clearance: 304 and 277 at
/// ML-DSA-44, 186 and 169 at ML-DSA-65 (the harness golden's
/// `qconv_bcc[products_per_lane=186,rounds=169]`), 185 and 168 at ML-DSA-87 (the clearance
/// bounds differ through `beta`). The counts do not depend on the values.
#[test]
fn the_products_and_rounds_per_lane_are_pinned() {
    for (p, products, rounds) in [
        (Params::of::<MlDsa44>("ML-DSA-44"), 304, 277),
        (Params::of::<MlDsa65>("ML-DSA-65"), 186, 169),
        (Params::of::<MlDsa87>("ML-DSA-87"), 185, 168),
    ] {
        assert_eq!(
            products_per_lane(p.gamma2, p.beta).unwrap(),
            products,
            "{}",
            p.name
        );
        let one = clear_run(&[12345], &[678], p);
        assert_eq!((one.products, one.rounds), (products, rounds), "{}", p.name);
        let many = clear_run(&[0, Q - 1, 99, 4_000_000], &[1, 2, 3, 4], p);
        assert_eq!(
            (many.products, many.rounds),
            (products, rounds),
            "{}",
            p.name
        );
    }
}

#[test]
fn the_widths_follow_gamma2() {
    let gamma2_32 = (Q - 1) / 32;
    let gamma2_88 = (Q - 1) / 88;
    assert_eq!((high_bits(gamma2_32), low_bits(gamma2_32)), (Ok(4), Ok(19)));
    assert_eq!((high_bits(gamma2_88), low_bits(gamma2_88)), (Ok(6), Ok(18)));
    for other in [0, gamma2_32 + 1, (Q - 1) / 16, gamma2_88 - 1] {
        assert!(matches!(
            high_bits(other),
            Err(ProtocolError::Unsupported(_))
        ));
        assert!(matches!(
            low_bits(other),
            Err(ProtocolError::Unsupported(_))
        ));
    }
    // the width of w1 is the width of FIPS 204 w1Encode at the level
    use crate::w1_row_decode::w1_value_bits;
    assert_eq!(
        high_bits(MlDsa44::GAMMA2 as u64),
        Ok(w1_value_bits::<MlDsa44>())
    );
    assert_eq!(
        high_bits(MlDsa65::GAMMA2 as u64),
        Ok(w1_value_bits::<MlDsa65>())
    );
    assert_eq!(
        high_bits(MlDsa87::GAMMA2 as u64),
        Ok(w1_value_bits::<MlDsa87>())
    );
}

/// Lanes per batch of the exhaustive check: bounds the memory of one circuit (each wire holds
/// one value per lane).
const EXHAUSTIVE_CHUNK: u64 = 1 << 16;

/// Every `W` in `[0, q)` at every level, in batches of [`EXHAUSTIVE_CHUNK`] lanes, against the
/// FIPS 204 reference; also the number of passing residues, `m (2B - 1)` with
/// `m = (q - 1) / alpha` and `B = gamma2 - beta` (8 373 508, 8 374 128 and 8 376 560). Long
/// (minutes): run with `cargo test --release -p talus-mpc -- --ignored every_w`.
#[test]
#[ignore]
fn every_w_matches_fips_204_at_every_level() {
    for (p, passing) in [
        (Params::of::<MlDsa44>("ML-DSA-44"), 8_373_508u64),
        (Params::of::<MlDsa65>("ML-DSA-65"), 8_374_128),
        (Params::of::<MlDsa87>("ML-DSA-87"), 8_376_560),
    ] {
        let mut passed = 0;
        let mut start = 0;
        while start < Q {
            let end = (start + EXHAUSTIVE_CHUNK).min(Q);
            let w: Vec<u64> = (start..end).collect();
            let run = clear_run(&w, &vec![0; w.len()], p);
            for (j, &wj) in w.iter().enumerate() {
                assert_eq!(run.lanes[j], reference(wj, p), "{} W = {wj}", p.name);
                passed += run.lanes[j].2;
            }
            start = end;
        }
        let blocks = p.blocks();
        let bound = p.gamma2 - p.beta;
        assert_eq!(passed, blocks * (2 * bound - 1), "{}", p.name);
        assert_eq!(passed, passing, "{}", p.name);
        println!("{}: every W in [0, q) matches; {passed} pass", p.name);
    }
}

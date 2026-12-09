//! Regression: the on-shares BCC_F test fed by the REAL CEF outputs.
//! For dealers [w, 0, 0, 0, 0] with zero masks (|C| = n = 5, T = 3), the CEF returns shared
//! (w1, x) = (HighBits_FIPS(w), w mod alpha); the old per-coordinate predicate BCC_C (coord_pass) and the
//! bcc_pass (BCC_F) are compared with an INDEPENDENT FIPS 204 Decompose of w, at the boundary
//! residue q - gamma2 + beta, its neighbours, q-1, 0 and the strict comparator endpoints, at ML-DSA-44/65/87.
//! Also counts authenticated ANDs / bit openings and times one attempt's worth of coordinates at ML-DSA-65.

use std::time::Instant;

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
use talus_core::mldsa::decompose;
use talus_core::params::Q;
use talus_mpc::boolean::{bopen, bshare};
use talus_mpc::commstats;
use talus_mpc::legacy_cef::bcc::{bcc_pass, coord_pass, coord_pass_f};
use talus_mpc::legacy_cef::cef::cef_combine_coord;
use talus_mpc::legacy_cef::cef_adder::SharedInt;

const C: usize = 5;
const T: usize = 3;
const N: usize = 5;

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}
fn share_int(v: u64, width: usize, rng: &mut ChaCha20Rng) -> SharedInt {
    (0..width)
        .map(|i| bshare(((v >> i) & 1) as u8, T, N, rng).unwrap())
        .collect()
}
fn open_int(bits: &SharedInt) -> u64 {
    bits.iter()
        .enumerate()
        .map(|(i, b)| (bopen(&b[..T]) as u64) << i)
        .sum()
}
/// Independent FIPS 204 Decompose (Algorithm 36) -> (r1, r0).
fn fips_decompose(r: u64, g2: u64) -> (u64, i64) {
    let q = Q as i64;
    let a = 2 * g2 as i64;
    let mut r0 = (r as i64) % a;
    if r0 > g2 as i64 {
        r0 -= a;
    }
    if r as i64 - r0 == q - 1 {
        (0, r0 - 1)
    } else {
        (((r as i64 - r0) / a) as u64, r0)
    }
}

fn cef_outputs<P: MlDsaLevel>(w: u64, rng: &mut ChaCha20Rng) -> (SharedInt, SharedInt) {
    let alpha = P::ALPHA;
    let q = Q as u64;
    let m = (q - 1) / alpha;
    let (l_alpha, m_width) = (wbits(alpha - 1), wbits(m));
    let whs = [w, 0, 0, 0, 0];
    let rho: Vec<SharedInt> = (0..C).map(|_| share_int(0, l_alpha, rng)).collect();
    let w1h: Vec<SharedInt> = whs
        .iter()
        .map(|&v| share_int(v / alpha, m_width, rng))
        .collect();
    let b: u64 = whs.iter().map(|&v| v % alpha).sum();
    let out =
        cef_combine_coord(&rho, &w1h, b, alpha, q, P::GAMMA2 as u64, C, T, N, rng).expect("cef");
    (out.w1, out.x)
}

fn check_level<P: MlDsaLevel>(name: &str) -> usize {
    let g2 = P::GAMMA2 as u64;
    let beta = P::BETA as u64;
    let alpha = P::ALPHA;
    let q = Q as u64;
    let w0 = q - g2 + beta;
    let mut fails = 0;
    let points = [
        w0 - 1,
        w0,
        w0 + 1,
        q - 1,
        0,
        g2 - beta - 1,
        g2 - beta,
        g2 + beta,
        g2 + beta + 1,
        alpha + g2 - beta - 1,
        alpha + g2 + beta + 1,
        q - 1 - g2,
        q - g2,
    ];
    for (i, &w) in points.iter().enumerate() {
        let mut rng = ChaCha20Rng::seed_from_u64(7000 + i as u64);
        let (w1, x) = cef_outputs::<P>(w, &mut rng);
        let (hb, lb) = fips_decompose(w, g2);
        assert_eq!(
            decompose(w as u32, P::GAMMA2).0 as u64,
            hb,
            "{name}: talus decompose != FIPS at w={w}"
        );
        assert_eq!(open_int(&w1), hb, "{name}: CEF w1 != HighBits at w={w}");
        assert_eq!(
            open_int(&x),
            w % alpha,
            "{name}: CEF x != w mod alpha at w={w}"
        );
        let expected = lb.unsigned_abs() < g2 - beta;
        let old = bopen(&coord_pass(&x, g2, beta, T, N, &mut rng).unwrap()[..T]) == 1;
        let new = bcc_pass(
            std::slice::from_ref(&x),
            std::slice::from_ref(&w1),
            g2,
            beta,
            T,
            N,
            &mut rng,
        )
        .unwrap();
        let ok = new == expected && (w != w0 || (old && !new));
        if !ok {
            fails += 1;
        }
        println!(
            "[{}] {name} w={w}: w1={hb} x={} LowBits={lb} BCC_F={expected} old BCC_C={old} new={new}",
            if ok { "PASS" } else { "FAIL" },
            w % alpha
        );
    }
    fails
}

#[test]
fn bcc_f_on_real_cef_outputs_all_levels() {
    let f = check_level::<MlDsa44>("ML-DSA-44")
        + check_level::<MlDsa65>("ML-DSA-65")
        + check_level::<MlDsa87>("ML-DSA-87");
    assert_eq!(f, 0, "{f} failure(s)");
}

#[test]
fn bcc_f_cost_ml65() {
    let g2 = MlDsa65::GAMMA2 as u64;
    let beta = MlDsa65::BETA as u64;
    let mut rng = ChaCha20Rng::seed_from_u64(4490);
    let (w1, x) = cef_outputs::<MlDsa65>(1_234_567, &mut rng);
    commstats::reset();
    let _ = coord_pass(&x, g2, beta, T, N, &mut rng).unwrap();
    let c_old = commstats::snapshot();
    commstats::reset();
    let _ = coord_pass_f(&x, &w1, g2, beta, T, N, &mut rng).unwrap();
    let c_new = commstats::snapshot();
    println!(
        "cost ML-DSA-65 |C|=5 T=3: widths |x|={} |w1|={}; per coordinate ANDs BCC_C={} BCC_F={} (+{}); bit openings {} -> {}",
        x.len(), w1.len(), c_old.auth_ands, c_new.auth_ands, c_new.auth_ands - c_old.auth_ands, c_old.bit_opens, c_new.bit_opens
    );
    let coords = 6 * 256; // k*N at ML-DSA-65
    println!(
        "cost per attempt (1536 coordinates): +{} ANDs (+{} bit openings) on top of the CEF+BCC subtotal 7,033,343",
        coords as u64 * (c_new.auth_ands - c_old.auth_ands) as u64,
        coords as u64 * (c_new.bit_opens - c_old.bit_opens) as u64
    );
    // runtime: one attempt's worth of per-coordinate predicates, single process, matched
    let reps = coords;
    let t0 = Instant::now();
    for _ in 0..reps {
        let _ = coord_pass(&x, g2, beta, T, N, &mut rng).unwrap();
    }
    let t_old = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    for _ in 0..reps {
        let _ = coord_pass_f(&x, &w1, g2, beta, T, N, &mut rng).unwrap();
    }
    let t_new = t1.elapsed().as_secs_f64();
    println!(
        "cost runtime for 1536 coordinates (single process): BCC_C {:.3} s, BCC_F {:.3} s",
        t_old, t_new
    );
}

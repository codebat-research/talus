//! Up-front validation of `(n, T)` for the library CEF path.
//!
//! The CEF conversion needs `2|C|(alpha-1) < q` (plus `|C| < alpha` and `m >= |C|+1`, which
//! are weaker). The library rejects a larger committee up front with a clear error, before
//! any preprocessing attempt. These tests pin the bound, check that it agrees with the
//! per-coordinate check inside `cef_combine_coord`, and check each entry point.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_core::{
    error::TalusError,
    level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel},
    params::Q,
};
use talus_mpc::dealer_free_keygen;
use talus_mpc::legacy_cef::{
    cef::cef_combine_coord,
    cef_max_committee, check_library_params,
    preprocess::{batch_preprocess_mpc, preprocess_one},
    try_preprocess_one, TalusSession,
};

#[test]
fn max_committee_per_level() {
    assert_eq!(cef_max_committee::<MlDsa44>(), 22);
    assert_eq!(cef_max_committee::<MlDsa65>(), 8);
    assert_eq!(cef_max_committee::<MlDsa87>(), 8);
}

fn bound_is_tight<P: MlDsaLevel>() {
    let (q, a) = (Q as u128, P::ALPHA as u128);
    let c = cef_max_committee::<P>() as u128;
    assert!(
        2 * c * (a - 1) < q,
        "max committee violates 2|C|(alpha-1) < q"
    );
    assert!(
        2 * (c + 1) * (a - 1) >= q,
        "max committee is not the largest"
    );
    // The per-coordinate check in the CEF rejects max + 1 (it validates the public parameters
    // before touching the inputs, so empty inputs suffice).
    let mut rng = ChaCha20Rng::seed_from_u64(1);
    let r = cef_combine_coord(
        &[],
        &[],
        0,
        P::ALPHA,
        Q as u64,
        P::GAMMA2 as u64,
        (c + 1) as usize,
        3,
        5,
        &mut rng,
    );
    assert!(
        matches!(r, Err(TalusError::InvalidParameter(_))),
        "CEF accepted |C| = max + 1"
    );
}

#[test]
fn bound_matches_the_cef_check() {
    bound_is_tight::<MlDsa44>();
    bound_is_tight::<MlDsa65>();
    bound_is_tight::<MlDsa87>();
}

#[test]
fn supported_and_unsupported_shapes() {
    for (t, n) in [(2, 3), (3, 5), (4, 7), (4, 8), (1, 1), (1, 8)] {
        assert!(
            check_library_params::<MlDsa65>(t, n).is_ok(),
            "({n}, {t}) at 65"
        );
        assert!(
            check_library_params::<MlDsa87>(t, n).is_ok(),
            "({n}, {t}) at 87"
        );
    }
    for (t, n) in [(5, 9), (10, 19), (4, 9)] {
        let e = check_library_params::<MlDsa65>(t, n).unwrap_err();
        assert_eq!((e.committee, e.threshold, e.max_committee), (n, t, 8));
        let msg = e.to_string();
        assert!(
            msg.contains("ML-DSA-65")
                && msg.contains("n <= 8")
                && msg.contains("2|C|(alpha-1) < q"),
            "{msg}"
        );
        assert!(check_library_params::<MlDsa87>(t, n).is_err());
    }
    for (t, n) in [(10, 19), (11, 21), (11, 22)] {
        assert!(
            check_library_params::<MlDsa44>(t, n).is_ok(),
            "({n}, {t}) at 44"
        );
    }
    assert!(check_library_params::<MlDsa44>(12, 23).is_err());
    assert!(check_library_params::<MlDsa44>(20, 39).is_err());
    // honest majority and T >= 1 are checked too
    assert!(check_library_params::<MlDsa65>(3, 4).is_err());
    assert!(check_library_params::<MlDsa65>(0, 5).is_err());
}

#[test]
fn entry_points_reject_up_front() {
    let mut rng = ChaCha20Rng::seed_from_u64(7);
    // Key generation itself is defined for any n >= 2T-1; the session refuses before keygen.
    let err = TalusSession::<MlDsa65>::try_keygen(5, 9, &mut rng)
        .err()
        .expect("try_keygen accepted (9, 5)");
    assert_eq!(err.max_committee, 8);
    let (coord, _) = dealer_free_keygen::<MlDsa65>(5, 9, &mut rng);
    let set: Vec<u32> = (1..=5).collect();
    let Err(e) = try_preprocess_one::<MlDsa65>(&coord, &set, &mut rng) else {
        panic!("try_preprocess_one accepted (9, 5)");
    };
    assert_eq!((e.committee, e.threshold), (9, 5));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut rng = ChaCha20Rng::seed_from_u64(8);
        preprocess_one::<MlDsa65>(&coord, &set, &mut rng)
    }));
    let msg = r
        .err()
        .and_then(|p| p.downcast_ref::<String>().cloned())
        .expect("preprocess_one did not panic");
    assert!(
        msg.starts_with("unsupported (n, T) = (9, 5) at ML-DSA-65"),
        "{msg}"
    );
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        batch_preprocess_mpc::<MlDsa65>(&coord, &set, 4, &mut rng)
    }));
    assert!(r.is_err(), "batch_preprocess_mpc did not reject (9, 5)");
}

#[test]
#[should_panic(expected = "unsupported (n, T) = (9, 5) at ML-DSA-87")]
fn session_keygen_panics_with_a_clear_message() {
    let mut rng = ChaCha20Rng::seed_from_u64(3);
    let _ = TalusSession::<MlDsa87>::keygen(5, 9, &mut rng);
}

//! The high-level `TalusSession`: keygen once, then sign in a single call, and
//! the result verifies under a stock ML-DSA verifier. This proves the ergonomic
//! facade produces valid FIPS-204 threshold signatures without exposing the
//! step-by-step protocol plumbing.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
use talus_mpc::legacy_cef::TalusSession;

fn one_call_signs<P: MlDsaLevel>(seed: u64) {
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let mut session = TalusSession::<P>::keygen(3, 5, &mut rng);

    let msg = b"the whole flow in one call";
    let sig = session
        .sign(msg)
        .expect("session.sign produced a signature");

    // A stock, unmodified ML-DSA verifier accepts it.
    assert!(
        sig.verify(session.public_key(), msg),
        "threshold sig failed stock verify"
    );
    // A different message must not verify against the same signature.
    assert!(!sig.verify(session.public_key(), b"a different message"));
}

#[test]
fn session_signs_ml_dsa_44() {
    one_call_signs::<MlDsa44>(0xA11CE);
}

#[test]
fn session_signs_ml_dsa_65() {
    one_call_signs::<MlDsa65>(0xB0B);
}

#[test]
fn session_signs_ml_dsa_87() {
    one_call_signs::<MlDsa87>(0xC0FFEE);
}

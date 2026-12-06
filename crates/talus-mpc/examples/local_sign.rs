//! Threshold-sign a message with TALUS-MPC in one process through the
//! `TalusSession` facade (`keygen`, then `sign`), then verify it with the crate's
//! FIPS 204 verifier. For a step-by-step transcript of the same flow, see the
//! `quickstart` example.
//!
//!     cargo run --release -p talus-mpc --example local_sign
//!
//! It runs all parties in-process (for a real over-the-network deployment the
//! parties live on separate hosts; see the `distributed_*` binaries in talus-bench).
//! The signature is an ordinary ML-DSA signature: the threshold construction is
//! invisible to the verifier.
//!
//! NOTE ON SPEED: this single process simulates every party. With 3 threads
//! (`RAYON_NUM_THREADS=3`) the run took about 9 s here at ML-DSA-44, after an
//! incremental release build; most of the time is the offline preprocessing. That is
//! the cost of the single-process simulation, not a latency measurement of a
//! deployment, where the parties run in parallel on separate hosts. Change `MlDsa44`
//! to `MlDsa65` / `MlDsa87` for the higher levels; the call is identical.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_core::level::MlDsa44;
use talus_mpc::TalusSession;

fn main() {
    // A 3-of-5 signing group. (Seeded RNG so the run is reproducible; use
    // `ChaCha20Rng::from_entropy()` for real key material.)
    let mut rng = ChaCha20Rng::seed_from_u64(0x7A155);
    let threshold = 3;
    let parties = 5;

    let mut session = TalusSession::<MlDsa44>::keygen(threshold, parties, &mut rng);
    println!("keygen: {threshold}-of-{parties} group, public key is stock ML-DSA-44 ({} bytes)",
             session.public_key().to_bytes().len());

    let message = b"transfer 42 to alice";
    let sig = session.sign(message).expect("threshold signing failed");
    println!("signed {} bytes -> signature {} bytes", message.len(), sig.to_bytes().len());

    // Any unmodified ML-DSA verifier accepts it; a different message does not.
    assert!(sig.verify(session.public_key(), message), "stock verify must accept");
    assert!(!sig.verify(session.public_key(), b"transfer 43 to mallory"), "tampered message must fail");
    println!("stock ML-DSA verify: OK (and a tampered message is rejected)");

    // The reuse guard is live: each signer has consumed exactly one nonce.
    for pid in 1..=threshold as u32 {
        println!("signer {pid}: {} signature(s) charged against its rotation cap",
                 session.signatures_by(pid).unwrap());
    }
}

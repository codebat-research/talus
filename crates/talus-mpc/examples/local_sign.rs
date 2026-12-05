//! Threshold-sign a message with TALUS-MPC in one process, then verify it with a
//! stock ML-DSA verifier. This is the shortest path from "I have the crate" to "I
//! produced a FIPS-204 threshold signature".
//!
//!     cargo run -p talus-mpc --example local_sign
//!
//! It runs all parties in-process (for a real over-the-network deployment the
//! parties live on separate hosts; see the `distributed_*` binaries in talus-bench).
//! The signature it prints verifies under any unmodified ML-DSA verifier — the
//! threshold construction is invisible to the verifier.
//!
//! NOTE ON SPEED: this single process simulates every party's shares and every
//! authenticated gate of the offline preprocessing, which is minutes per nonce even
//! at ML-DSA-44 (the fastest level, used here). That cost is the reference
//! simulation, not the protocol — a real deployment runs the parties in parallel on
//! separate hosts. Change `MlDsa44` to `MlDsa65` / `MlDsa87` for the higher levels;
//! the call is identical.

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

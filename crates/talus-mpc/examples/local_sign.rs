//! Threshold-sign a message with TALUS in one process through `talus_mpc::local` (`keygen`,
//! then `sign`), then verify it with the FIPS 204 verifier of `talus-core`. For a transcript of
//! every attempt, see the `quickstart` example.
//!
//!     cargo run --release -p talus-mpc --example local_sign
//!
//! Every member runs on its own thread with an in-process network and runs the networked
//! member's code (`talus_mpc::attempt`, `talus_mpc::preprocessing`). For members on separate
//! hosts, see `networked_party` in talus-bench. The signature is an ordinary ML-DSA signature:
//! the threshold construction is invisible to the verifier.
//!
//! The run is reproducible (a TEST seed): every share follows from the seed. Use
//! `Randomness::Os` for real key material.

use talus_core::level::MlDsa65;
use talus_mpc::local::{self, Committee, Request};
use talus_mpc::preprocessing::Randomness;

/// The TEST seed of this example.
const SEED: u64 = 0x7A155;
/// Attempts before giving up (about one in three passes the clearance bit).
const MAX_ATTEMPTS: u64 = 64;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let committee = Committee {
        parties: 5,
        threshold: 3,
    };
    let randomness = Randomness::Seeded(SEED);
    let key = local::keygen::<MlDsa65>(committee, randomness)?;
    println!(
        "keygen: 3-of-5 committee, public key is stock ML-DSA-65 ({} bytes)",
        key.public_key.to_bytes().len()
    );

    let message = b"transfer 42 to alice";
    let request = Request {
        message,
        randomness,
        entry: 0,
        signing_set: None,
        max_attempts: MAX_ATTEMPTS,
    };
    let signed = local::sign(&key, &request)?;
    let signature = &signed.signature;
    println!(
        "signed {} bytes -> signature {} bytes after {} attempt(s)",
        message.len(),
        signature.to_bytes().len(),
        signed.attempts.len()
    );

    // Any unmodified ML-DSA verifier accepts it; a different message does not.
    assert!(
        signature.verify(&key.public_key, message),
        "stock verify must accept"
    );
    assert!(
        !signature.verify(&key.public_key, b"transfer 43 to mallory"),
        "tampered message must fail"
    );
    println!("stock ML-DSA verify: OK (and a tampered message is rejected)");
    Ok(())
}

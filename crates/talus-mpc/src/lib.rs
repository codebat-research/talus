//! # TALUS-MPC Protocol
//!
//! TALUS-MPC achieves threshold ML-DSA signing with secure multiparty computation: a
//! dealer-free key generation (Quorus GEN; no Feldman VSS; computed in one process here), a
//! preprocessing that computes `w1` by exact FIPS 204 decomposition on shares, and two online
//! rounds.
//!
//! The protocol runs one party per call over a `transport::Transport` (`protocol`, driven per
//! attempt by `attempt` and `preprocessing`); `local` runs a whole committee in one process.
//! `legacy_cef` (feature `legacy-cef`) is the former single-process CEF path. "VSS" in this
//! crate means plain Shamir dealing; consistency is only checked at checked openings.
#![forbid(unsafe_code)]

/// Declares a step that takes the caller's random generator: `pub` in a test build (the crate's
/// unit tests, or the TEST-ONLY feature `test-deterministic`), crate-private otherwise.
///
/// A caller that hands such a step a generator can fix or repeat the member's private
/// randomness, a nonce included. In a production build these steps are reached only through
/// `preprocessing::MemberSteps`, whose private streams come from the operating system
/// (`preprocessing::Randomness::Os`). Wrap the documented function in `test_pub! { ... }`.
macro_rules! test_pub {
    ($(#[$attr:meta])* pub $($item:tt)*) => {
        #[cfg(any(test, feature = "test-deterministic"))]
        $(#[$attr])*
        pub $($item)*

        #[cfg(not(any(test, feature = "test-deterministic")))]
        $(#[$attr])*
        #[allow(dead_code)]
        pub(crate) $($item)*
    };
}

pub mod attempt;
pub mod bitltc;
pub mod blame;
pub mod boolean;
pub mod bounded_nonce;
pub mod cef_and;
pub mod commstats;
pub mod dabit;
pub mod decompose;
pub mod dkg;
pub mod durable_ledger;
pub mod f_rand;
pub mod keygen;
#[cfg(feature = "legacy-cef")]
pub mod legacy_cef;
pub mod local;
pub mod mpc;
pub mod nonce_gen;
pub mod nonce_ledger;
pub mod open_b;
pub mod preprocessing;
pub mod protocol;
pub mod refresh;
pub mod rho_mask;
pub mod sign;
#[cfg(any(test, feature = "fault-injection"))]
pub mod testing;
pub mod transport;
pub mod w1_commit;
pub mod w1_row_decode;
pub mod w1_sharing_commit;
pub mod w1_subset_verify;

pub use dkg::{open_coeffs, open_coeffs_checked, share_coeffs, PartyShare};
pub use keygen::{dealer_free_keygen, MpcCoordinatorState, MpcSignerState};
pub use refresh::refresh_shares;

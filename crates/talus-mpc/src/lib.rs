//! # TALUS-MPC Protocol
//!
//! TALUS-MPC achieves threshold ML-DSA signing with secure multiparty computation, using a
//! dealer-free distributed key generation (Quorus GEN; no Feldman VSS) and the
//! CEF for distributed w1 computation.
//! Parameterized by `MlDsaLevel` to support ML-DSA-44/65/87.
//!
//! This crate is a single-process reference: every function computes all parties' shares in
//! one process. The networked runs are in `talus-bench`. "VSS" in this crate means plain
//! Shamir dealing; consistency is only checked at checked openings.
#![forbid(unsafe_code)]

pub mod keygen;
pub mod dkg;
pub mod mpc;
pub mod boolean;
pub mod dabit;
pub mod bitltc;
pub mod f_rand;
pub mod nonce_gen;
pub mod nonce_ledger;
pub mod decompose;
pub mod bounded_nonce;
pub mod rho_mask;
pub mod open_b;
pub mod commstats;
pub mod cef_and;
pub mod cef_adder;
pub mod cef_compare;
pub mod cef;
pub mod bcc;
pub mod w1_sharing_commit;
pub mod w1_subset_verify;
pub mod w1_row_decode;
pub mod preprocess;
pub mod refresh;
pub mod sign;
pub mod blame;
pub mod w1_commit;
pub mod session;

pub use keygen::{dealer_free_keygen, MpcCoordinatorState, MpcSignerState};
pub use session::{SessionError, TalusSession};
pub use dkg::{open_coeffs, open_coeffs_checked, share_coeffs, PartyShare};
pub use preprocess::{batch_preprocess_mpc, multicore, set_multicore, MpcPreprocessedNonce};
pub use refresh::refresh_shares;
pub use sign::{mpc_online_sign, MpcSignResult};

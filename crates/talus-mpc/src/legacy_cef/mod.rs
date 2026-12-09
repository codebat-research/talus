//! The single-process CEF conversion path: LEGACY, no production caller.
//!
//! **What.** The library's former signing path: a single-process reference that computes every
//! party's shares in one process, with nonce DKG, range proof, per-member decomposition, masked
//! opening of `B`, the CEF carry elimination on shares ([`cef`]), the clearance filter ([`bcc`]),
//! the preprocessed entry ([`preprocess`]), the coordinator ([`online`]) and the facade
//! [`TalusSession`] ([`session`]).
//!
//! **How to use.** Do not, for new code: sign with [`crate::local`] (one process) or the
//! networked members of `crate::attempt` and `crate::preprocessing`, which run the construction
//! of the paper (exact decomposition on shares). The module is compiled only with the feature
//! `legacy-cef`, which no library path and no default build enables; it is kept for the legacy
//! demo binaries `setup`, `distributed_coordinator` and `distributed_signer` of talus-bench
//! (built only with that crate's feature `legacy-cef`) and for its own tests.
//!
//! **How it works.** The CEF needs `2|C|(alpha - 1) < q`, so it supports at most 8 parties at
//! ML-DSA-65/87 and 22 at ML-DSA-44 ([`check_library_params`] refuses larger committees).

pub mod bcc;
pub mod cef;
pub mod cef_adder;
pub mod cef_compare;
pub mod online;
pub mod preprocess;
pub mod session;

pub use online::{mpc_online_sign, MpcSignResult};
pub use preprocess::{
    batch_preprocess_mpc, cef_max_committee, check_library_params, multicore, set_multicore,
    try_preprocess_one, MpcPreprocessedNonce, UnsupportedParams,
};
pub use session::{SessionError, TalusSession};

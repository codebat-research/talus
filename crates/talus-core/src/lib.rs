//! # talus-core
//!
//! Core cryptographic primitives for the TALUS threshold signature scheme.
//!
//! ## Modules
//!
//! - [`params`]: ML-DSA constants (Q, N) + Montgomery arithmetic
//! - [`ring`]: Polynomial ring `Z_q[X]/(X^256+1)`, NTT, PolyVec
//! - [`level`]: ML-DSA security levels (MlDsa44, MlDsa65, MlDsa87) + traits
//! - [`mldsa`]: FIPS 204 building blocks (Decompose, SampleInBall, Power2Round, …)
//! - [`bcc`]: BCC condition check (offline filter for preprocessing)
//! - [`cef`]: Carry Elimination Framework (TALUS-MPC w1 aggregation)
//! - [`sharing`]: Shamir SS, dealer-free Nonce DKG (no Feldman VSS; see `keygen`)
//! - [`types`]: Shared types (ThresholdPublicKey, ThresholdSignature, …)
#![forbid(unsafe_code)]

pub mod bcc;
pub mod cef;
pub mod error;
pub mod level;
pub mod mldsa;
pub mod params;
pub mod ring;
pub mod sharing;
pub mod types;

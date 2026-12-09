//! Secret sharing primitives for TALUS.

pub mod nonce_dkg;
pub mod shamir;

pub use crate::ring::{mod_add, mod_inverse, mod_mul, mod_sub};
pub use shamir::{lagrange_coefficient, reconstruct, ShamirShare, ShamirSharing};

/// Party identifier (1-indexed for Lagrange interpolation)
pub type PartyId = u32;

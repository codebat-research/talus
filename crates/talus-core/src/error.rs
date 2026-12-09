//! Error types for TALUS.

use std::fmt;

/// Errors arising from TALUS operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TalusError {
    /// Threshold or party count is invalid (e.g., T=0, T > N, N=0).
    InvalidParameter(&'static str),
    /// Deserialization of a public key or signature failed.
    DeserializationFailed(&'static str),
    /// Lagrange coefficient is not an integer (non-consecutive party IDs
    /// with integer Lagrange — use mod-q Lagrange instead).
    LagrangeNotInteger,
    /// Lagrange coefficient overflows i64.
    LagrangeOverflow,
    /// Modular inverse does not exist (element is zero or not coprime to q).
    NoModularInverse,
    /// A Shamir share is inconsistent with the reconstructed degree-(T-1)
    /// polynomial (honest-majority consistency check; the open aborts). Carries a
    /// diagnostic party id, not an attribution.
    InconsistentShares(u32),
}

impl fmt::Display for TalusError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidParameter(msg) => write!(f, "invalid parameter: {}", msg),
            Self::DeserializationFailed(msg) => write!(f, "deserialization failed: {}", msg),
            Self::LagrangeNotInteger => write!(
                f,
                "integer Lagrange coefficient is not an integer for this party set"
            ),
            Self::LagrangeOverflow => write!(f, "Lagrange coefficient overflows i64"),
            Self::NoModularInverse => write!(f, "modular inverse does not exist"),
            Self::InconsistentShares(pid) => {
                write!(f, "inconsistent Shamir share from party {}", pid)
            }
        }
    }
}

impl std::error::Error for TalusError {}

/// Convenience alias for TALUS results.
pub type Result<T> = std::result::Result<T, TalusError>;

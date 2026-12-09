//! talus-bench: benchmark helpers and the distributed TALUS reference harness.
//!
//! The distributed reference (see the `distributed_coordinator` and
//! `distributed_signer` binaries) exchanges length-prefixed bincode messages
//! over mutually-authenticated TLS channels. The reusable pieces live here so
//! the two binaries share a single implementation:
//!
//! * [`framing`]  — length-prefixed bincode read/write, generic over the stream.
//! * [`protocol`] — the coordinator/signer wire message enums.
//! * [`tls`]      — mutual-TLS configuration + a TEST-ONLY PKI.

pub mod bank_note;
pub mod big_stack;
pub mod framing;
pub mod net_add;
pub mod net_and;
pub mod net_and_batch;
pub mod net_cef;
pub mod net_cef_batch;
pub mod net_compare;
pub mod net_config;
pub mod net_measure;
pub mod net_mesh;
pub mod net_nonce;
pub mod net_openb;
pub mod net_pipeline;
pub mod net_vss;
pub mod party_auth;
pub mod protocol;
pub mod tls;
pub mod transcript;

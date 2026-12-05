//! Wire protocol messages exchanged by the distributed coordinator and signer.
//!
//! These enums are the on-the-wire contract shared by both binaries; keeping a
//! single definition here prevents the two ends from drifting out of sync.

use serde::{Deserialize, Serialize};

/// A signer's Round-1 echo, authenticated with its Ed25519 identity key so the other signers
/// can verify it really came from that party (not a coordinator forging cross-signer
/// agreement). `signature` is over `blame::echo_signing_message(digest)`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedEcho {
    pub party_id: u32,
    pub digest: [u8; 32],
    pub signature: Vec<u8>,
}

/// Messages sent by the coordinator to each signer.
#[derive(Debug, Serialize, Deserialize)]
pub enum CoordMessage {
    /// Handshake round 0 (identity binding): a fresh per-connection challenge the
    /// signer must sign with the identity key registered for the `party_id` it claims. This
    /// binds the wire `party_id` to an authenticated identity — the shared signer TLS cert
    /// proves "a legitimate signer" but not *which* party, so the coordinator pins the id
    /// here before trusting anything the signer says.
    Hello { challenge: [u8; 32] },
    /// Round 1: request a partial signature for the preprocessed nonce at `nonce_index`.
    ///
    /// The signer derives EVERYTHING security-relevant — `w1`, its commitment, and the
    /// session id — from its OWN stored nonce; it never trusts a coordinator-supplied
    /// `w1`/commitment/`sid`. This is what makes the one-time-use ledger sound against a
    /// malicious coordinator: a reused `nonce_index` re-derives the SAME sid → `Replay`,
    /// so the coordinator cannot relabel a reused nonce under a fresh sid to harvest two
    /// partial responses on one `ŷ_i` (the nonce-reuse key recovery). Only `quorum`
    /// (checked against the nonce's bound signing set) and `message` come from the wire.
    SignRequest {
        nonce_index: u32,
        quorum: Vec<u32>,
        message: Vec<u8>,
    },
    /// Echo round: the coordinator relays EVERY signer's SIGNED echo. Each signer checks that
    /// every echo's signature verifies under the sender's registered identity key, that its
    /// own echo is present, and that all digests agree — BEFORE releasing `z_i`. Signing the
    /// echoes stops a coordinator from forging a per-signer "consensus" set out of unsigned
    /// digests.
    EchoSet { echoes: Vec<SignedEcho> },
    /// Signal that no further requests will be sent.
    Done,
}

/// Messages sent by a signer back to the coordinator.
#[derive(Debug, Serialize, Deserialize)]
pub enum SignerMessage {
    /// Answered after the coordinator's `Hello`, carrying the signer's claimed `party_id`
    /// and an Ed25519 `proof` (signature over the challenge under that id's registered
    /// identity key). The coordinator verifies it with `blame::verify_identity`; a party
    /// claiming an id whose key it does not hold is rejected here (no impersonation).
    Ready { party_id: u32, proof: Vec<u8> },
    /// Echo round: the signer's SIGNED digest of the `(w1, com, message)` view it will act on.
    /// The signature (over the digest, under this signer's identity key) lets the other
    /// signers authenticate the echo; a mismatch across signers is equivocation.
    Echo { echo: SignedEcho },
    /// Round 2: a partial response `z_i` (only after the echo agreed).
    SignResponse { party_id: u32, z_i_bytes: Vec<u8> },
    /// The signer aborted (com-verify failed, or the echo did not agree).
    Abort { party_id: u32, reason: String },
}

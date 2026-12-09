//! Ergonomic, in-process signing session.
//!
//! The step-by-step API (`dealer_free_keygen` → `preprocess_one` /
//! `batch_preprocess_mpc` → `compute_partial_response_mpc` → `mpc_online_sign`)
//! is the low-level protocol surface: every step is exposed so the reference
//! tests can inspect and KAT-pin it. For ordinary use that is a lot of plumbing,
//! so this bundles the coordinator and signer states behind a single
//! `keygen` / `sign(message)` pair. It is pure convenience — same protocol,
//! same output, nothing hidden that changes the result.
//!
//! This runs all parties in one process (for local use and tests). Real
//! deployments run the parties across the network; see the `distributed_*`
//! binaries in `talus-bench`.
//!
//! ## Nonce-reuse guard (not optional)
//!
//! Each signer keeps its own [`ConsumedLedger`]. Before any signer releases its
//! `z_i` for a nonce, `sign` consumes that nonce's session id
//! ([`sid_from_commitment`]) on every signing-set ledger (atomic mark-before-emit,
//! the paper's nonce-lifecycle rules). A reused nonce re-derives the same sid and is
//! refused as [`LedgerReject::Replay`]; the per-signer cap ([`q_s_cap`]) triggers a
//! required rotation. Without this a caller that persisted and replayed a nonce
//! could harvest two partial responses on one `ŷ_i` and recover the secret share
//! (see `nonce_ledger`'s RED test) — so the facade enforces it rather than leaving
//! it to the caller.

use std::collections::HashMap;

use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;

use talus_core::{
    level::MlDsaLevel,
    mldsa::sample_challenge_poly,
    sharing::PartyId,
    types::{compute_challenge_hash, ThresholdPublicKey, ThresholdSignature},
};

use crate::{
    keygen::{dealer_free_keygen, MpcCoordinatorState, MpcSignerState},
    legacy_cef::online::{mpc_online_sign, MpcSignResult},
    legacy_cef::preprocess::{check_library_params, preprocess_one, UnsupportedParams},
    nonce_ledger::{q_s_cap, sid_from_commitment, ConsumedLedger, LedgerReject},
    sign::compute_partial_response_mpc,
};

/// Why a [`TalusSession::sign`] call did not return a signature. Distinguishes a
/// benign "keep trying" from the terminal states a caller must react to (a cap that
/// requires rotation, a replayed nonce), instead of collapsing every failure into a
/// bare `None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionError {
    /// No nonce cleared the offline BCC filter and both online rejections within the
    /// retry budget. Transient — try again (draws fresh nonces).
    NoUsableNonce,
    /// A signing-set party has no share in this session (bad `set_signing_set`).
    MissingShare(PartyId),
    /// The nonce ledger refused to admit the nonce for a signer. `CapReached`
    /// mandates key rotation; `Replay`/`QuorumMismatch`/`PersistFailed` signal a
    /// reuse attempt or a durability fault — in every case no `z_i` was released.
    Ledger(LedgerReject),
}

impl std::fmt::Display for SessionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoUsableNonce => write!(f, "no usable nonce within the retry budget"),
            Self::MissingShare(pid) => write!(f, "no signing share for party {pid}"),
            Self::Ledger(r) => write!(f, "nonce ledger refused the request: {r:?}"),
        }
    }
}

impl std::error::Error for SessionError {}

/// A ready-to-use TALUS signing session: keygen once, then `sign(message)`.
pub struct TalusSession<P: MlDsaLevel> {
    coord: MpcCoordinatorState<P>,
    signers: HashMap<PartyId, MpcSignerState<P>>,
    /// Per-signer consumed-nonce ledgers — the nonce-reuse / cap guard. One per party
    /// so the in-process session faithfully mirrors "each signer checks its own ledger
    /// before emitting `z_i`". Non-durable ([`ConsumedLedger::new`]); a networked
    /// deployment backs each with a crash-durable store.
    ledgers: HashMap<PartyId, ConsumedLedger>,
    signing_set: Vec<PartyId>,
    rng: ChaCha20Rng,
}

impl<P: MlDsaLevel> TalusSession<P> {
    /// Run distributed key generation and bundle the result. The signing set
    /// defaults to the first `threshold` parties; change it with
    /// [`set_signing_set`](Self::set_signing_set).
    ///
    /// # Panics
    /// If `(num_parties, threshold)` is not supported by the library CEF path
    /// ([`check_library_params`]); such a session could never sign. Use
    /// [`try_keygen`](Self::try_keygen) to get the error instead.
    pub fn keygen(threshold: usize, num_parties: usize, rng: &mut ChaCha20Rng) -> Self {
        Self::try_keygen(threshold, num_parties, rng).unwrap_or_else(|e| panic!("{e}"))
    }

    /// [`keygen`](Self::keygen), with an unsupported `(num_parties, threshold)` rejected up
    /// front as an error, before any key material is generated.
    pub fn try_keygen(
        threshold: usize,
        num_parties: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Self, UnsupportedParams> {
        check_library_params::<P>(threshold, num_parties)?;
        let (coord, signers) = dealer_free_keygen::<P>(threshold, num_parties, rng);
        let signing_set: Vec<PartyId> =
            (1..=coord.threshold as u32).map(|i| i as PartyId).collect();
        // One ledger per party (cap per the level), so a reused nonce is caught on
        // the signer that owns the reused share.
        let ledgers: HashMap<PartyId, ConsumedLedger> = signers
            .iter()
            .map(|s| (s.party_id, ConsumedLedger::new(q_s_cap::<P>())))
            .collect();
        // Fork an independent session RNG so `sign` is deterministic in the
        // seeded-test setting without consuming the caller's stream further.
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        let signers = signers.into_iter().map(|s| (s.party_id, s)).collect();
        Ok(Self {
            coord,
            signers,
            ledgers,
            signing_set,
            rng: ChaCha20Rng::from_seed(seed),
        })
    }

    /// The stock FIPS-204 public key any unmodified ML-DSA verifier accepts.
    pub fn public_key(&self) -> &ThresholdPublicKey<P> {
        &self.coord.pk
    }

    /// Choose which parties sign (at least `threshold` of them).
    pub fn set_signing_set(&mut self, parties: Vec<PartyId>) {
        self.signing_set = parties;
    }

    /// Signatures produced by `party` so far (its ledger's `q_s`), or `None` if the
    /// party is not in this session. Lets a caller see how close a signer is to the
    /// cap that forces rotation.
    pub fn signatures_by(&self, party: PartyId) -> Option<u64> {
        self.ledgers.get(&party).map(|l| l.signatures())
    }

    /// Produce one standard FIPS-204 threshold signature over `message`.
    ///
    /// Internally: draw a BCC-clearing nonce (preprocess), compute the challenge,
    /// admit the nonce on every signer's ledger (mark-before-emit reuse guard),
    /// collect each party's partial response, and assemble. Returns:
    /// * [`SessionError::NoUsableNonce`] if the retry budget was exhausted;
    /// * [`SessionError::Ledger`] if a signer's ledger refused the nonce (cap /
    ///   replay / quorum / persist) — no `z_i` was released;
    /// * [`SessionError::MissingShare`] if the signing set names an unknown party.
    pub fn sign(&mut self, message: &[u8]) -> Result<ThresholdSignature<P>, SessionError> {
        // BCC clears ~1/3 of nonces, so a handful of draws suffices; cap
        // defensively so a broken configuration cannot loop forever.
        for _ in 0..64 {
            let Some(nonce) = preprocess_one::<P>(&self.coord, &self.signing_set, &mut self.rng)
            else {
                continue; // this nonce failed the offline BCC check — no z released yet
            };

            // Mark-before-emit (nonce lifecycle): every signer in the quorum must
            // consume this nonce's sid on its OWN ledger BEFORE releasing z_i. The sid
            // is derived from the nonce's own w1 commitment, so a genuine reuse
            // re-derives it and is refused. Consume up front, all-or-nothing.
            let sid = sid_from_commitment(&nonce.com_w1);
            for &pid in &self.signing_set {
                if !self.ledgers.contains_key(&pid) {
                    return Err(SessionError::MissingShare(pid));
                }
            }
            for &pid in &self.signing_set {
                let ledger = self.ledgers.get_mut(&pid).expect("presence checked above");
                if let Err(r) = ledger.try_consume(&sid, &nonce.signing_set, &self.signing_set) {
                    // The nonce is burned on the signers that already consumed it (correct
                    // — it must never be reused); surface why we stopped.
                    return Err(SessionError::Ledger(r));
                }
            }

            let c_tilde = compute_challenge_hash::<P>(&nonce.w1, message, &self.coord.pk);
            let c_poly = sample_challenge_poly(c_tilde.as_ref(), P::TAU);

            let mut z_shares: HashMap<PartyId, P::S1Vec> = HashMap::new();
            for &pid in &self.signing_set {
                let signer = self
                    .signers
                    .get(&pid)
                    .ok_or(SessionError::MissingShare(pid))?;
                let y_i = nonce
                    .y_shares
                    .get(&pid)
                    .ok_or(SessionError::MissingShare(pid))?;
                z_shares.insert(pid, compute_partial_response_mpc::<P>(signer, y_i, &c_poly));
            }

            if let MpcSignResult::Success(sig) =
                mpc_online_sign::<P>(&nonce, message, &z_shares, &self.coord)
            {
                return Ok(sig);
            }
            // ZBoundFail / HintFail are rare online rejections. The nonce is already
            // consumed (z_i were released), so it must not be reused — draw a FRESH
            // nonce and retry, exactly as the ledger's one-time-use rule requires.
        }
        Err(SessionError::NoUsableNonce)
    }
}

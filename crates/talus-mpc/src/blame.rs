//! Blame: offline-fault attribution from the AUTHENTICATED offline transcript.
//!
//! **Outside the paper's claims.** The paper's security model is abort WITHOUT
//! identification. This module is kept as engineering code; nothing here is claimed
//! as identifiable abort, and the sign path does not invoke it.
//!
//! # Paper scope (what this module does, and what it deliberately does not)
//!
//! In an earlier design, Blame "attributes faults from the
//! authenticated offline transcript, before the online round, and must never open a
//! post-`z` nonce" (opening a live post-`z` nonce would be the key-recovery of
//! the malicious-security discussion). Offline faults — a bad preprocessing contribution — are attributable
//! this way, and that is what this module implements. The residual case, a signer sending
//! a malformed online `z_h`, is explicitly **deferred to the extended version** in the
//! paper: a public per-party check would require publishing `A·y_h`, the bare error-free
//! lattice image that must stay hidden. This reference defers it identically (it is
//! documented here, not silently absent); [`Verdict::OnlineFaultDeferred`] names that case.
//!
//! # Why non-repudiable signatures (and not a MAC or a bare channel)
//!
//! The attribution must resist a **malicious coordinator**: it must not be able to frame
//! an honest party, and a corrupt party must not be able to escape. In the star topology
//! the coordinator relays every message, so channel authentication alone (mTLS) is
//! insufficient — the coordinator could misreport what an honest party contributed. A MAC
//! is insufficient for the same reason: whoever verifies also holds the key and could have
//! forged the tag. Sound attribution therefore rests on a per-party **non-repudiable
//! signature**: party `h` signs a commitment to its contribution with its identity key.
//! A coordinator cannot forge `h`'s signature (no framing); `h` cannot disown a
//! contribution it signed (no escape). The identity layer is classical Ed25519, sharing
//! the mTLS PKI trust root; the threshold signature output remains ML-DSA.

use std::collections::HashMap;

use ring::signature::{self, Ed25519KeyPair, KeyPair, UnparsedPublicKey};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use talus_core::sharing::PartyId;

/// Length of an Ed25519 public key / seed (bytes).
pub const ID_PUBKEY_LEN: usize = 32;

/// A party's long-term identity keypair (Ed25519). Derived deterministically from a
/// 32-byte seed so a deployment (and the KATs) can reproduce identities exactly.
pub struct IdentityKeypair {
    party_id: PartyId,
    key_pair: Ed25519KeyPair,
    public: [u8; ID_PUBKEY_LEN],
}

impl IdentityKeypair {
    /// Deterministically derive party `party_id`'s identity keypair from `seed`.
    pub fn from_seed(party_id: PartyId, seed: &[u8; 32]) -> Self {
        let key_pair = Ed25519KeyPair::from_seed_unchecked(seed)
            .expect("Ed25519 from a 32-byte seed is always valid");
        let mut public = [0u8; ID_PUBKEY_LEN];
        public.copy_from_slice(key_pair.public_key().as_ref());
        Self {
            party_id,
            key_pair,
            public,
        }
    }

    /// This party's id.
    pub fn party_id(&self) -> PartyId {
        self.party_id
    }

    /// The public half to register against `party_id` at setup.
    pub fn public_key(&self) -> IdentityPublicKey {
        IdentityPublicKey {
            party_id: self.party_id,
            public: self.public,
        }
    }
}

/// The public half of a party's identity, bound to its `party_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdentityPublicKey {
    pub party_id: PartyId,
    pub public: [u8; ID_PUBKEY_LEN],
}

/// The authenticated identity registry: the setup-time binding `party_id → identity key`.
/// A party cannot present a public key other than the one registered for its id, and two
/// parties cannot share an id. This is the "per-party authenticated `party_id`" of the requirements.
#[derive(Clone, Debug, Default)]
pub struct IdentityRegistry {
    keys: HashMap<PartyId, [u8; ID_PUBKEY_LEN]>,
}

impl IdentityRegistry {
    /// An empty registry.
    pub fn new() -> Self {
        Self {
            keys: HashMap::new(),
        }
    }

    /// Register `pk` for its `party_id`. Returns `false` (and does not overwrite) if the
    /// id is already bound — identities are fixed once, so a later party cannot rebind an
    /// existing id to a key it controls.
    pub fn register(&mut self, pk: &IdentityPublicKey) -> bool {
        if self.keys.contains_key(&pk.party_id) {
            return false;
        }
        self.keys.insert(pk.party_id, pk.public);
        true
    }

    /// The registered public key for `party_id`, if any.
    pub fn public_of(&self, party_id: PartyId) -> Option<&[u8; ID_PUBKEY_LEN]> {
        self.keys.get(&party_id)
    }
}

/// A per-party, non-repudiable signed commitment to one party's offline preprocessing
/// contribution for session `sid`. The signature binds `(sid, party_id, commitment)` to
/// the party's identity key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedContribution {
    pub party_id: PartyId,
    pub sid: [u8; 32],
    /// A hiding-and-binding commitment to the party's opened contribution.
    pub commitment: [u8; 32],
    /// Ed25519 signature over `contribution_signing_message(sid, party_id, commitment)`.
    pub signature: Vec<u8>,
}

/// The exact bytes a party signs when it commits to a contribution. Domain-separated and
/// binding the id + sid so a signature cannot be replayed for a different party or session.
fn contribution_signing_message(
    sid: &[u8; 32],
    party_id: PartyId,
    commitment: &[u8; 32],
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(23 + 32 + 4 + 32);
    msg.extend_from_slice(b"TALUS-offline-contrib\x00");
    msg.extend_from_slice(sid);
    msg.extend_from_slice(&party_id.to_le_bytes());
    msg.extend_from_slice(commitment);
    msg
}

/// A hiding-and-binding commitment to a contribution's bytes under a random opening, using
/// the same SHAKE-256 construction as the rest of the reference. Callers commit their
/// contribution with this, sign the result via [`sign_contribution`], and later reveal
/// `(bytes, opening)` for the binding check in [`attribute_offline_fault`].
pub fn commit_contribution(bytes: &[u8], opening: &[u8; 32]) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"TALUS-offline-commit\x00");
    h.update(bytes);
    h.update(opening);
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// Party `kp` signs its `commitment` for session `sid`, producing a non-repudiable
/// transcript entry.
pub fn sign_contribution(
    kp: &IdentityKeypair,
    sid: &[u8; 32],
    commitment: &[u8; 32],
) -> SignedContribution {
    let msg = contribution_signing_message(sid, kp.party_id, commitment);
    let signature = kp.key_pair.sign(&msg).as_ref().to_vec();
    SignedContribution {
        party_id: kp.party_id,
        sid: *sid,
        commitment: *commitment,
        signature,
    }
}

/// Whether `sc` is authentic: its signature verifies under the **registered** identity key
/// for `sc.party_id` (so both the signature and the id-binding hold). A fabricated or
/// mis-attributed entry — the shape of a coordinator's framing attempt — fails here.
pub fn verify_contribution(reg: &IdentityRegistry, sc: &SignedContribution) -> bool {
    let public = match reg.public_of(sc.party_id) {
        Some(p) => p,
        None => return false, // unregistered id — not an authenticated party
    };
    let msg = contribution_signing_message(&sc.sid, sc.party_id, &sc.commitment);
    UnparsedPublicKey::new(&signature::ED25519, public.as_ref())
        .verify(&msg, &sc.signature)
        .is_ok()
}

/// The bytes a party signs to prove, for a specific live `challenge`, that it controls the
/// identity key registered for `party_id`. Domain-separated from the offline-contribution
/// message so the two signature roles can never be confused.
fn party_auth_message(challenge: &[u8; 32], party_id: PartyId) -> Vec<u8> {
    let mut msg = Vec::with_capacity(18 + 32 + 4);
    msg.extend_from_slice(b"TALUS-party-auth\x00");
    msg.extend_from_slice(challenge);
    msg.extend_from_slice(&party_id.to_le_bytes());
    msg
}

/// Party `kp` proves control of its identity key by signing the coordinator's session
/// `challenge`. Sent alongside the claimed `party_id` in the connection handshake.
pub fn prove_identity(kp: &IdentityKeypair, challenge: &[u8; 32]) -> Vec<u8> {
    kp.key_pair
        .sign(&party_auth_message(challenge, kp.party_id))
        .as_ref()
        .to_vec()
}

/// The coordinator verifies that `proof` authenticates the claimed `party_id` under the
/// **registered** identity key for that id and this exact `challenge`. This is the per-party
/// authenticated-`party_id` binding: a signer cannot claim an id whose key it does not hold
/// (no impersonation), and a replayed proof from another session fails (challenge freshness).
pub fn verify_identity(
    reg: &IdentityRegistry,
    party_id: PartyId,
    challenge: &[u8; 32],
    proof: &[u8],
) -> bool {
    let public = match reg.public_of(party_id) {
        Some(p) => p,
        None => return false,
    };
    UnparsedPublicKey::new(&signature::ED25519, public.as_ref())
        .verify(&party_auth_message(challenge, party_id), proof)
        .is_ok()
}

/// The bytes a party signs to authenticate its Round-1 echo `digest`. Domain-separated from
/// the other signature roles so an echo signature can never be replayed as a contribution or
/// party-auth signature.
fn echo_signing_message(digest: &[u8; 32]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(16 + 32);
    msg.extend_from_slice(b"TALUS-echo-auth\x00");
    msg.extend_from_slice(digest);
    msg
}

/// Party `kp` signs its Round-1 echo `digest`, so the other signers can verify the echo
/// really came from it (not a coordinator forging cross-signer agreement).
pub fn sign_echo(kp: &IdentityKeypair, digest: &[u8; 32]) -> Vec<u8> {
    kp.key_pair
        .sign(&echo_signing_message(digest))
        .as_ref()
        .to_vec()
}

/// Verify that `signature` authenticates `digest` as party `party_id`'s echo, under the
/// registered identity key for that id.
pub fn verify_echo(
    reg: &IdentityRegistry,
    party_id: PartyId,
    digest: &[u8; 32],
    signature: &[u8],
) -> bool {
    let public = match reg.public_of(party_id) {
        Some(p) => p,
        None => return false,
    };
    UnparsedPublicKey::new(&signature::ED25519, public.as_ref())
        .verify(&echo_signing_message(digest), signature)
        .is_ok()
}

/// The outcome of offline-fault attribution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every authenticated contribution is well-formed — no offline fault.
    NoFault,
    /// Party `id` is attributably at fault: its **authenticated** contribution opens to a
    /// value that fails the well-formedness predicate. Non-repudiable — `id` signed it.
    Guilty(PartyId),
    /// A malformed contribution was presented but could NOT be pinned to any party from the
    /// authenticated transcript (no valid signature, or it does not open to the signed
    /// commitment). The frame fails closed: no honest party is blamed.
    NotAttributable,
    /// Reserved marker for the residual online malformed-`z_h` case, which the paper defers
    /// to the extended version (attributing it would require publishing the hidden `A·y_h`).
    /// This module never opens a post-`z` nonce, so it returns this rather than guessing.
    OnlineFaultDeferred,
}

/// Attribute an offline fault from the authenticated transcript. Each entry pairs a party's
/// signed commitment with its revealed contribution `C`. For each entry we require, in
/// order: (1) a valid signature under the registered identity key (authenticated + id-bound),
/// and (2) the revealed contribution opens to the signed commitment (binding). Only then do
/// we apply `well_formed`. A party is [`Verdict::Guilty`] iff its entry passes (1)+(2) and
/// FAILS `well_formed`. A malformed entry that fails (1) or (2) is a framing/forgery attempt
/// and yields [`Verdict::NotAttributable`] — never a `Guilty` on an honest party.
///
/// - `open`: recompute the commitment from the revealed contribution (the binding check).
/// - `well_formed`: the offline predicate (e.g. the nonce range check, VSS consistency).
///
/// The scan is deterministic (input order): it returns the first attributable culprit, so
/// callers should present entries in a canonical order for reproducible verdicts.
pub fn attribute_offline_fault<C>(
    reg: &IdentityRegistry,
    transcript: &[(SignedContribution, C)],
    open: impl Fn(&C) -> [u8; 32],
    well_formed: impl Fn(&C) -> bool,
) -> Verdict {
    let mut saw_unattributable_fault = false;
    for (sc, contrib) in transcript {
        if well_formed(contrib) {
            continue; // this contribution is fine, authenticated or not
        }
        // A malformed contribution: attribute it only if it is genuinely this party's.
        let authentic = verify_contribution(reg, sc);
        let opens = open(contrib) == sc.commitment;
        if authentic && opens {
            return Verdict::Guilty(sc.party_id);
        }
        saw_unattributable_fault = true;
    }
    if saw_unattributable_fault {
        Verdict::NotAttributable
    } else {
        Verdict::NoFault
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A concrete offline contribution: a party's nonce coefficients plus the opening for
    /// its commitment. The well-formedness predicate is the paper's per-session range check
    /// on the nonce contribution (`ŷ_c ∈ [-BOUND, BOUND]`, cf. the Block-0 hygiene fix); the
    /// opening makes the commitment hiding.
    struct RangeContribution {
        coeffs: Vec<i64>,
        opening: [u8; 32],
    }

    const BOUND: i64 = 1 << 17; // stand-in for γ1/|C|; exact value is irrelevant to the test

    fn open(c: &RangeContribution) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(c.coeffs.len() * 8);
        for &v in &c.coeffs {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        commit_contribution(&bytes, &c.opening)
    }

    fn well_formed(c: &RangeContribution) -> bool {
        c.coeffs.iter().all(|&v| (-BOUND..=BOUND).contains(&v))
    }

    /// A signed transcript entry for a party contributing `coeffs`, committed + signed with
    /// its own identity key (the honest flow).
    fn signed_entry(
        kp: &IdentityKeypair,
        sid: &[u8; 32],
        coeffs: Vec<i64>,
        opening: [u8; 32],
    ) -> (SignedContribution, RangeContribution) {
        let contrib = RangeContribution { coeffs, opening };
        let sc = sign_contribution(kp, sid, &open(&contrib));
        (sc, contrib)
    }

    fn three_party_setup() -> (IdentityRegistry, [IdentityKeypair; 3], [u8; 32]) {
        let kps = [
            IdentityKeypair::from_seed(1, &[1u8; 32]),
            IdentityKeypair::from_seed(2, &[2u8; 32]),
            IdentityKeypair::from_seed(3, &[3u8; 32]),
        ];
        let mut reg = IdentityRegistry::new();
        for kp in &kps {
            assert!(reg.register(&kp.public_key()));
        }
        (reg, kps, [0x5au8; 32])
    }

    /// Baseline: an all-honest transcript yields NoFault, and a corrupt party that SIGNS a
    /// genuinely out-of-range contribution is caught (cannot escape).
    #[test]
    fn escape_is_impossible_signed_malformed_is_attributed() {
        let (reg, kps, sid) = three_party_setup();

        // All honest → NoFault.
        let honest: Vec<_> = kps
            .iter()
            .enumerate()
            .map(|(i, kp)| signed_entry(kp, &sid, vec![1, 2, 3], [i as u8; 32]))
            .collect();
        assert_eq!(
            attribute_offline_fault(&reg, &honest, open, well_formed),
            Verdict::NoFault
        );

        // Party 2 signs an out-of-range contribution: authenticated + opens + malformed →
        // Guilty(2). It cannot later disown it — its own signature is non-repudiable.
        let mut bad = honest;
        bad[1] = signed_entry(&kps[1], &sid, vec![BOUND + 1, 0, 0], [9u8; 32]);
        assert_eq!(
            attribute_offline_fault(&reg, &bad, open, well_formed),
            Verdict::Guilty(2)
        );
    }

    /// RED→GREEN — a malicious coordinator tries to FRAME honest party 2 for a malformed
    /// contribution it never made.
    ///
    /// RED (the unauthenticated unsound world): attribution trusts the supplied `(party_id, value)`
    /// pair with no authentication, so a fabricated malformed value tagged "party 2" is
    /// attributed to party 2. `naive_attribute` reproduces exactly that logic and returns
    /// Guilty(2) on the frame.
    ///
    /// GREEN: `attribute_offline_fault` requires party 2's own signature over the
    /// contribution's commitment. The coordinator cannot forge it, so the frame is
    /// [`Verdict::NotAttributable`] — honest party 2 is never blamed.
    #[test]
    fn framing_an_honest_party_fails() {
        let (reg, kps, sid) = three_party_setup();

        // Honest transcript.
        let mut transcript: Vec<_> = kps
            .iter()
            .enumerate()
            .map(|(i, kp)| signed_entry(kp, &sid, vec![1, 2, 3], [i as u8; 32]))
            .collect();

        // The coordinator fabricates a malformed contribution and forges a transcript entry
        // that CLAIMS to be party 2's (a bogus signature it cannot make valid).
        let framed = RangeContribution {
            coeffs: vec![BOUND + 5, 0, 0],
            opening: [7u8; 32],
        };
        let forged = SignedContribution {
            party_id: 2,
            sid,
            commitment: open(&framed),
            signature: vec![0u8; 64], // not a valid Ed25519 signature by party 2
        };
        transcript[1] = (forged, framed);

        // RED: the naive (unauthenticated) attribution frames party 2.
        assert_eq!(
            naive_attribute(&transcript, open, well_formed),
            Some(2),
            "RED: unauthenticated attribution frames the honest party"
        );

        // GREEN: sound attribution refuses to pin it — the frame fails closed.
        assert_eq!(
            attribute_offline_fault(&reg, &transcript, open, well_formed),
            Verdict::NotAttributable,
            "GREEN: no valid signature by party 2 → not attributable, honest party safe"
        );
    }

    /// A corrupt party cannot escape by revealing a value that differs from what it signed:
    /// the binding check (`open(reveal) == committed`) fails, so a malformed reveal that does
    /// not open to the signed commitment is NotAttributable rather than silently accepted —
    /// and a party that signs a malformed commitment is caught by the escape test above.
    /// Here we confirm the binding half: a signed WELL-FORMED commitment with a swapped
    /// malformed reveal does not let anyone pin party 2, but also does not frame it.
    #[test]
    fn reveal_must_open_to_the_signed_commitment() {
        let (reg, kps, sid) = three_party_setup();
        let mut transcript: Vec<_> = kps
            .iter()
            .enumerate()
            .map(|(i, kp)| signed_entry(kp, &sid, vec![1, 2, 3], [i as u8; 32]))
            .collect();

        // Party 2 signed a well-formed commitment; someone swaps in a malformed reveal that
        // does NOT open to that commitment.
        let (good_sc, _) = &transcript[1];
        let swapped = RangeContribution {
            coeffs: vec![BOUND + 1, 0, 0],
            opening: [42u8; 32],
        };
        transcript[1] = (good_sc.clone(), swapped);

        assert_eq!(
            attribute_offline_fault(&reg, &transcript, open, well_formed),
            Verdict::NotAttributable
        );
    }

    /// Identity binding: a party cannot sign as another. Party 3 signs a malformed
    /// contribution but stamps it `party_id: 2`; verification uses party 2's registered key,
    /// so the signature (made with party 3's key) fails and the entry is not attributable to
    /// party 2. Impersonation cannot frame party 2.
    #[test]
    fn one_party_cannot_sign_as_another() {
        let (reg, kps, sid) = three_party_setup();

        // Party 3 crafts a malformed contribution but labels the transcript entry party 2.
        let contrib = RangeContribution {
            coeffs: vec![BOUND + 1, 0, 0],
            opening: [3u8; 32],
        };
        let commitment = open(&contrib);
        // Sign with party 3's key but claim id 2.
        let msg = contribution_signing_message(&sid, 2, &commitment);
        let signature = kps[2].key_pair.sign(&msg).as_ref().to_vec();
        let impersonating = SignedContribution {
            party_id: 2,
            sid,
            commitment,
            signature,
        };

        assert!(
            !verify_contribution(&reg, &impersonating),
            "a signature by party 3 must not verify as party 2"
        );
        let transcript = vec![(impersonating, contrib)];
        assert_eq!(
            attribute_offline_fault(&reg, &transcript, open, well_formed),
            Verdict::NotAttributable
        );
    }

    /// A signature is bound to its session id: replaying party 2's honest signature under a
    /// different `sid` does not verify.
    #[test]
    fn signature_is_bound_to_the_session() {
        let (reg, kps, sid) = three_party_setup();
        let (mut sc, _c) = signed_entry(&kps[1], &sid, vec![1, 2, 3], [0u8; 32]);
        assert!(verify_contribution(&reg, &sc));
        sc.sid = [0xffu8; 32]; // replay under a different session
        assert!(
            !verify_contribution(&reg, &sc),
            "signature must not verify under a new sid"
        );
    }

    /// Identity binding: a party proves control of its registered key over a live
    /// challenge; a party cannot pass the check for an id whose key it does not hold, and a
    /// proof does not survive a change of challenge (freshness).
    #[test]
    fn identity_proof_binds_party_id_and_challenge() {
        let (reg, kps, _sid) = three_party_setup();
        let challenge = [0x11u8; 32];

        // Honest: party 2 proves party 2.
        let proof2 = prove_identity(&kps[1], &challenge);
        assert!(
            verify_identity(&reg, 2, &challenge, &proof2),
            "honest proof must verify"
        );

        // Impersonation: party 3 tries to authenticate AS party 2 (signs the party-2 message
        // with its own key). Verification uses party 2's registered key → fails.
        let forged = kps[2]
            .key_pair
            .sign(&party_auth_message(&challenge, 2))
            .as_ref()
            .to_vec();
        assert!(
            !verify_identity(&reg, 2, &challenge, &forged),
            "party 3 cannot authenticate as party 2"
        );

        // Freshness: party 2's valid proof does not verify under a different challenge.
        let other = [0x22u8; 32];
        assert!(
            !verify_identity(&reg, 2, &other, &proof2),
            "proof must not replay to a new challenge"
        );

        // Unregistered id: no key to check against.
        assert!(
            !verify_identity(&reg, 99, &challenge, &proof2),
            "unregistered id is not authenticated"
        );
    }

    /// An echo signature authenticates a specific `(digest, signer)`; a coordinator
    /// cannot forge one signer's echo as another, and it does not transfer to a different
    /// digest — so a signer's `EchoSet` check cannot be satisfied by a fabricated consensus.
    #[test]
    fn echo_signature_binds_the_digest_and_signer() {
        let (reg, kps, _sid) = three_party_setup();
        let digest = [0x77u8; 32];
        let sig2 = sign_echo(&kps[1], &digest);
        assert!(
            verify_echo(&reg, 2, &digest, &sig2),
            "honest echo signature must verify"
        );
        assert!(
            !verify_echo(&reg, 2, &[0x78u8; 32], &sig2),
            "signature is bound to the digest"
        );
        // Party 3 signs `digest` but it is checked as party 2 → fails (no impersonation).
        let forged = sign_echo(&kps[2], &digest);
        assert!(
            !verify_echo(&reg, 2, &digest, &forged),
            "party 3 cannot echo as party 2"
        );
    }

    /// The unauthenticated unsound attribution: trusts the supplied `(party_id, value)` with no
    /// authentication and no binding — exactly the M-1 audit finding this module closes.
    /// Present only in the test, to make the RED explicit.
    fn naive_attribute<C>(
        transcript: &[(SignedContribution, C)],
        _open: impl Fn(&C) -> [u8; 32],
        well_formed: impl Fn(&C) -> bool,
    ) -> Option<PartyId> {
        for (sc, contrib) in transcript {
            if !well_formed(contrib) {
                return Some(sc.party_id); // blindly trusts the claimed id
            }
        }
        None
    }
}

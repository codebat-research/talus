//! Per-signer consumed-nonce ledger (the nonce-reuse guard).
//!
//! A preprocessed nonce may be signed AT MOST ONCE. Reusing the same nonce across
//! two signing sessions with different challenges lets an observer of both partial
//! responses recover the signer's secret share: with `z0 = ŷ_i + c0·s1_i` and
//! `z1 = ŷ_i + c1·s1_i` on the SAME `ŷ_i`,
//! `s1_i = (c0 − c1)^{-1}·(z0 − z1)` (a ring inverse when `c0 − c1` is invertible).
//! The test module reproduces this recovery exactly.
//!
//! This ledger is the single admission gate for a signing request, enforcing three of
//! the normative nonce-lifecycle requirements (the paper's nonce-lifecycle rules) in [`ConsumedLedger::try_consume`], which a signer MUST call — and
//! succeed — BEFORE emitting any `z_i` (atomic mark-before-emit):
//!   * **One-time use.** Each `Sid` is consumed at most once; a repeat is
//!     [`LedgerReject::Replay`]. The `Sid` is derived from the signer's OWN committed
//!     nonce ([`sid_from_commitment`]), never a coordinator label, so a real reuse
//!     re-derives the same `Sid`.
//!   * **Quorum binding.** A nonce's shares reach only its owner quorum `S`; a request
//!     naming `S' ≠ S` is [`LedgerReject::QuorumMismatch`] (blocks the cross-quorum
//!     reuse variant).
//!   * **Rollback protection.** The consumed set + counter are persisted through a
//!     [`LedgerStore`] BEFORE the mark is acknowledged; a crash that loses them would
//!     permit replay and key recovery, so a deployment MUST supply a crash-durable
//!     store (the reference default [`MemoryStore`] is NOT durable — see
//!     talus-bench's file-backed store). A persist failure is
//!     [`LedgerReject::PersistFailed`] and the caller MUST NOT emit `z`.
//!
//! A per-signer signature cap ([`LedgerReject::CapReached`]) additionally bounds the
//! number of signatures before the key must be rotated (key generation re-run to a fresh pk; proactive share-refresh does not reset this budget).

use std::collections::HashSet;

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use talus_core::level::MlDsaLevel;
use talus_core::sharing::PartyId;

/// A globally-unique session/nonce identifier.
pub type Sid = [u8; 32];

/// Derive the session id for a preprocessed nonce, bound to its offline `w1`
/// commitment. The commitment carries a random 32-byte opening, so distinct
/// nonces yield distinct sids with overwhelming probability, while the SAME nonce
/// always yields the SAME sid — which is exactly what makes a real reuse show up
/// as a [`LedgerReject::Replay`]. Domain-separated so the sid can never collide
/// with the `w1` commitment itself (which uses a different prefix).
pub fn sid_from_commitment(com_w1: &[u8; 32]) -> Sid {
    let mut h = Shake256::default();
    h.update(b"TALUS-sid\x00");
    h.update(com_w1);
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// Why a signing request was refused by the ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerReject {
    /// This `Sid` was already consumed — a nonce-reuse attempt.
    Replay,
    /// The per-signer signature cap has been reached; the key must be rotated.
    CapReached,
    /// The request's quorum does not match the one this nonce is bound to
    /// (nonce-lifecycle quorum binding): a cross-quorum reuse attempt.
    QuorumMismatch,
    /// The durable store could not persist the consumed mark
    /// (nonce-lifecycle rollback protection). The mark was NOT recorded and the
    /// caller MUST NOT emit `z_i`; retry or abort.
    PersistFailed,
}

/// Crash-durable backing store for the consumed-nonce ledger — the realization of
/// The nonce lifecycle's **rollback protection**. The consumed set and the signature
/// counter MUST survive a process crash/restart, or a restart would reset the ledger
/// and permit nonce replay → key recovery.
///
/// [`ConsumedLedger`] calls [`record`](LedgerStore::record) BEFORE it acknowledges a
/// consume, so a durable implementation (append + fsync, a monotone counter, an HSM,
/// …) guarantees a consumed `Sid` is never forgotten. The in-memory [`MemoryStore`] is
/// a NON-durable default for the single-process reference and tests only.
pub trait LedgerStore {
    /// Restore the previously-persisted `(consumed sids, signature count)` at startup.
    /// Returns empty state for a fresh store.
    fn load(&mut self) -> (HashSet<Sid>, u64);
    /// Durably record a newly-consumed `sid` together with the resulting signature
    /// count `q_s`. Called by [`ConsumedLedger::try_consume`] BEFORE the mark is
    /// acknowledged, so this MUST be crash-durable before it returns `Ok`. An `Err`
    /// means the mark was not persisted; the ledger then rejects with
    /// [`LedgerReject::PersistFailed`] and the caller must not emit `z`.
    fn record(&mut self, sid: &Sid, q_s: u64) -> std::io::Result<()>;
}

/// Non-durable in-memory store: the single-process reference / test default. A real
/// deployment MUST replace it with a crash-durable [`LedgerStore`]
/// (nonce-lifecycle rollback protection).
#[derive(Debug, Default, Clone, Copy)]
pub struct MemoryStore;

impl LedgerStore for MemoryStore {
    fn load(&mut self) -> (HashSet<Sid>, u64) {
        (HashSet::new(), 0)
    }
    fn record(&mut self, _sid: &Sid, _q_s: u64) -> std::io::Result<()> {
        Ok(())
    }
}

/// Per-signer record of consumed session ids and a signature counter, backed by a
/// durable [`LedgerStore`] (default [`MemoryStore`], non-durable, for the reference).
#[derive(Debug)]
pub struct ConsumedLedger<S: LedgerStore = MemoryStore> {
    seen: HashSet<Sid>,
    q_s: u64,
    cap: u64,
    store: S,
}

impl ConsumedLedger<MemoryStore> {
    /// A non-durable ledger that admits at most `cap` signatures before requiring
    /// rotation (single-process reference / tests). A deployment MUST use
    /// [`ConsumedLedger::with_store`] with a crash-durable store.
    pub fn new(cap: u64) -> Self {
        Self {
            seen: HashSet::new(),
            q_s: 0,
            cap,
            store: MemoryStore,
        }
    }
}

impl<S: LedgerStore> ConsumedLedger<S> {
    /// A ledger backed by a durable `store`; restores any persisted `(seen, q_s)` on
    /// open so a restart never forgets a consumed nonce (nonce-lifecycle rollback
    /// protection).
    pub fn with_store(cap: u64, mut store: S) -> Self {
        let (seen, q_s) = store.load();
        Self {
            seen,
            q_s,
            cap,
            store,
        }
    }

    /// Attempt to consume `sid` for a request naming `request_quorum`, against the
    /// nonce's own `bound_quorum` (`S`, from the signer's preprocessed nonce). The
    /// single admission gate: enforces quorum binding, one-time use, the cap, and
    /// durable rollback protection, in that order. On `Ok` the mark is durably
    /// recorded; this MUST be called (and succeed) BEFORE the signer emits its `z_i`.
    ///
    /// Rejections (nothing is consumed on any `Err`):
    /// * [`LedgerReject::QuorumMismatch`] — `request_quorum ≠ bound_quorum`.
    /// * [`LedgerReject::CapReached`] — the signature cap is hit; rotation required.
    /// * [`LedgerReject::Replay`] — `sid` was already consumed (a reuse attempt).
    /// * [`LedgerReject::PersistFailed`] — the durable store could not record the mark.
    pub fn try_consume(
        &mut self,
        sid: &Sid,
        bound_quorum: &[PartyId],
        request_quorum: &[PartyId],
    ) -> Result<(), LedgerReject> {
        // Quorum binding (nonce lifecycle): a request naming S' != S is refused,
        // blocking the cross-quorum nonce-reuse variant. bound_quorum is the signer's
        // OWN view (from its nonce), so a malicious coordinator cannot forge it.
        if !quorum_matches(bound_quorum, request_quorum) {
            return Err(LedgerReject::QuorumMismatch);
        }
        if self.q_s >= self.cap {
            return Err(LedgerReject::CapReached);
        }
        if self.seen.contains(sid) {
            return Err(LedgerReject::Replay);
        }
        // Rollback protection (nonce lifecycle): persist the consumed mark + the new
        // counter DURABLY before acknowledging, so a crash after this point cannot
        // resurrect the nonce. Only after the store confirms do we update memory.
        self.store
            .record(sid, self.q_s + 1)
            .map_err(|_| LedgerReject::PersistFailed)?;
        self.seen.insert(*sid);
        self.q_s += 1;
        Ok(())
    }

    /// Whether `sid` has already been consumed.
    pub fn is_consumed(&self, sid: &Sid) -> bool {
        self.seen.contains(sid)
    }

    /// Signatures produced so far.
    pub fn signatures(&self) -> u64 {
        self.q_s
    }

    /// The configured signature cap.
    pub fn cap(&self) -> u64 {
        self.cap
    }
}

/// Quorum binding: a preprocessed nonce is bound to exactly one signing quorum
/// `S` (its `signing_set`). A request must present that same quorum; a different
/// quorum `S' ≠ S` is refused even under a fresh `Sid`. This blocks the cross-quorum
/// nonce-reuse variant, where two quorums sharing a corrupt minority would otherwise
/// each obtain a partial response on the same nonce. Comparison is set-wise.
/// (Enforced inside [`ConsumedLedger::try_consume`]; exposed for callers that need the
/// predicate on its own.)
pub fn quorum_matches(nonce_quorum: &[PartyId], request_quorum: &[PartyId]) -> bool {
    if nonce_quorum.len() != request_quorum.len() {
        return false;
    }
    let mut a = nonce_quorum.to_vec();
    let mut b = request_quorum.to_vec();
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

/// The recommended per-signer signature cap for level `P` (`2^13` at ML-DSA-44,
/// `2^14` at ML-DSA-65 and ML-DSA-87). Beyond this the key is rotated.
pub fn q_s_cap<P: MlDsaLevel>() -> u64 {
    if P::K == 4 {
        1 << 13
    } else {
        1 << 14
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keygen::dealer_free_keygen;
    use crate::sign::compute_partial_response_mpc;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::{MlDsa44, MlDsaLevel, PolyVecOps};
    use talus_core::mldsa::sample_challenge_poly;
    use talus_core::params::{N, Q};
    use talus_core::ring::{Poly, PolyNtt};
    use talus_core::types::compute_challenge_hash;

    /// A fixed quorum for the ledger tests that don't exercise the quorum-binding
    /// branch: the request quorum equals the nonce's bound quorum, so `try_consume`
    /// proceeds to the reuse/cap/persist logic.
    const Q3: [PartyId; 3] = [1, 2, 3];

    /// Modular inverse of `a` mod q via Fermat (q prime): `a^{q-2}`.
    fn inv_mod_q(a: u32) -> u32 {
        let mut result = 1u64;
        let mut base = a as u64 % Q as u64;
        let mut exp = (Q - 2) as u64;
        while exp > 0 {
            if exp & 1 == 1 {
                result = result * base % Q as u64;
            }
            base = base * base % Q as u64;
            exp >>= 1;
        }
        result as u32
    }

    /// Recover `s1_i` from `diff = (c0−c1)·s1_i` given `cdiff = c0−c1`, by pointwise
    /// division in the NTT domain (requires `cdiff` invertible). `None` if not.
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn recover_poly(diff: &Poly, cdiff: &Poly) -> Option<Poly> {
        let dn = diff.ntt();
        let cn = cdiff.ntt();
        let mut sn = [0u32; N];
        for k in 0..N {
            if cn.coeffs[k] == 0 {
                return None; // cdiff not invertible at this frequency
            }
            let inv = inv_mod_q(cn.coeffs[k]);
            sn[k] = (dn.coeffs[k] as u64 * inv as u64 % Q as u64) as u32;
        }
        Some(PolyNtt { coeffs: sn }.intt())
    }

    /// RED: without the ledger, reusing one nonce share `ŷ_i` under two distinct
    /// challenges exposes both `z0`, `z1` and the signer's secret share `s1_i` is
    /// recovered exactly.
    #[test]
    fn nonce_reuse_recovers_the_secret_share() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let (_coord, signers) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signer = &signers[0];

        // One fixed nonce share ŷ_i (the value the honest signer would reuse).
        let seed: [u8; 32] = rng.gen();
        let y_i = MlDsa44::sample_y(&seed, 0);

        // Two distinct challenges on the SAME nonce; keep searching messages until
        // c0 − c1 is invertible (so the recovery is exact, not merely a leak).
        let w1 = MlDsa44::s2_zero();
        let c0 = sample_challenge_poly(
            compute_challenge_hash::<MlDsa44>(&w1, b"message-0", &signer.pk).as_ref(),
            MlDsa44::TAU,
        );
        let mut recovered = false;
        for idx in 0..64u32 {
            let m1 = format!("message-{idx}-x");
            let c1 = sample_challenge_poly(
                compute_challenge_hash::<MlDsa44>(&w1, m1.as_bytes(), &signer.pk).as_ref(),
                MlDsa44::TAU,
            );
            if c0.coeffs == c1.coeffs {
                continue;
            }
            let cdiff = c0.sub(&c1);
            // z0 = ŷ_i + c0·s1_i, z1 = ŷ_i + c1·s1_i on the SAME ŷ_i.
            let z0 = compute_partial_response_mpc::<MlDsa44>(signer, &y_i, &c0);
            let z1 = compute_partial_response_mpc::<MlDsa44>(signer, &y_i, &c1);
            // Recover s1_i share per polynomial: (z0−z1) = (c0−c1)·s1_i.
            let mut ok = true;
            for l in 0..MlDsa44::L {
                let diff = z0.poly(l).sub(z1.poly(l));
                match recover_poly(&diff, &cdiff) {
                    Some(rec) if rec.coeffs == signer.s1_share.poly(l).coeffs => {}
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                recovered = true;
                break;
            }
        }
        assert!(
            recovered,
            "nonce reuse must recover s1_i exactly (the attack works without the ledger)"
        );
    }

    /// GREEN: the ledger refuses the second use of the same session id, so the
    /// second `z_i` (needed for the recovery above) is never emitted.
    #[test]
    fn ledger_blocks_nonce_reuse_and_enforces_cap() {
        let mut ledger = ConsumedLedger::new(3);
        let sid_a: Sid = [0xaa; 32];
        let sid_b: Sid = [0xbb; 32];

        // First use of each sid succeeds; a repeat is rejected as replay.
        assert_eq!(ledger.try_consume(&sid_a, &Q3, &Q3), Ok(()));
        assert_eq!(
            ledger.try_consume(&sid_a, &Q3, &Q3),
            Err(LedgerReject::Replay),
            "reuse must be rejected"
        );
        assert!(ledger.is_consumed(&sid_a));
        assert_eq!(ledger.try_consume(&sid_b, &Q3, &Q3), Ok(()));
        assert_eq!(ledger.signatures(), 2);

        // Cap enforcement: the 3rd distinct signature is allowed, the 4th is refused.
        assert_eq!(ledger.try_consume(&[0xcc; 32], &Q3, &Q3), Ok(()));
        assert_eq!(
            ledger.try_consume(&[0xdd; 32], &Q3, &Q3),
            Err(LedgerReject::CapReached),
            "cap must trigger"
        );
        assert_eq!(ledger.signatures(), 3);
    }

    /// The reuse guard is sound ONLY because the sid is derived from the signer's OWN
    /// committed nonce (never a coordinator-supplied label). This mirrors the signer's
    /// binding: a second request on the SAME nonce commitment re-derives the SAME sid and
    /// is therefore a `Replay`, regardless of any wire label a malicious coordinator picks.
    /// (If the signer consumed a coordinator-chosen sid instead, the coordinator could
    /// relabel a reused nonce under a fresh sid and harvest two `z_i` on one `ŷ_i`.)
    #[test]
    fn sid_derived_from_own_nonce_makes_reuse_a_replay() {
        let com_w1 = [0x42u8; 32]; // stands for the signer's own `nonces[i].com_w1`
        let mut ledger = ConsumedLedger::new(q_s_cap::<MlDsa44>());

        // First request on this nonce: the signer derives the sid from its own commitment.
        let sid = sid_from_commitment(&com_w1);
        assert_eq!(ledger.try_consume(&sid, &Q3, &Q3), Ok(()));

        // Second request on the SAME nonce: the signer re-derives the SAME sid → Replay,
        // whatever label the coordinator might have wanted to use.
        let sid_again = sid_from_commitment(&com_w1);
        assert_eq!(sid_again, sid, "same nonce must derive the same sid");
        assert_eq!(
            ledger.try_consume(&sid_again, &Q3, &Q3),
            Err(LedgerReject::Replay),
            "reusing the nonce must be a Replay"
        );

        // A DIFFERENT nonce derives a different sid and is admitted (distinct nonces sign).
        let other = sid_from_commitment(&[0x43u8; 32]);
        assert_ne!(other, sid);
        assert_eq!(ledger.try_consume(&other, &Q3, &Q3), Ok(()));
    }

    /// Quorum binding is now enforced INSIDE `try_consume`: a request whose quorum
    /// differs from the nonce's bound `S` is refused with `QuorumMismatch`, and — the
    /// key soundness point — the `sid` is NOT consumed on that reject (so the honest
    /// request under the correct quorum still succeeds afterward).
    #[test]
    fn try_consume_enforces_quorum_binding_without_consuming() {
        let mut ledger = ConsumedLedger::new(q_s_cap::<MlDsa44>());
        let sid = sid_from_commitment(&[0x77u8; 32]);
        let bound: [PartyId; 3] = [1, 2, 3];

        // Wrong quorum → QuorumMismatch, and the sid stays unconsumed.
        assert_eq!(
            ledger.try_consume(&sid, &bound, &[1, 2, 4]),
            Err(LedgerReject::QuorumMismatch),
        );
        assert!(
            !ledger.is_consumed(&sid),
            "a quorum-mismatched request must NOT consume the sid"
        );
        assert_eq!(ledger.signatures(), 0);

        // The honest request under the bound quorum (any order) then succeeds.
        assert_eq!(ledger.try_consume(&sid, &bound, &[3, 1, 2]), Ok(()));
        assert!(ledger.is_consumed(&sid));
    }

    /// The standalone `quorum_matches` predicate (still exposed): the nonce's own
    /// quorum is accepted (order-independent); a different quorum `S' ≠ S` is refused.
    #[test]
    fn quorum_matches_predicate() {
        let s: Vec<PartyId> = vec![1, 2, 3];
        assert!(quorum_matches(&s, &[1, 2, 3]), "same quorum accepted");
        assert!(
            quorum_matches(&s, &[3, 1, 2]),
            "same quorum, different order accepted"
        );
        assert!(
            !quorum_matches(&s, &[1, 2, 4]),
            "S' with a different member refused"
        );
        assert!(!quorum_matches(&s, &[1, 2]), "wrong-size quorum refused");
        assert!(
            !quorum_matches(&s, &[2, 3, 4]),
            "disjoint-ish quorum refused"
        );
    }

    /// Rollback protection: a `LedgerStore` persists every consumed sid + counter, and
    /// a fresh ledger opened on the SAME store restores them — so a "restart" refuses
    /// the previously-consumed nonce as a `Replay` (a crash cannot resurrect it).
    #[test]
    fn durable_store_survives_restart() {
        use std::cell::RefCell;
        use std::rc::Rc;

        // A test store backed by shared state that outlives a `ConsumedLedger` (stands
        // in for a file / HSM that survives a process restart).
        #[derive(Debug, Clone, Default)]
        struct RecordingStore(Rc<RefCell<(HashSet<Sid>, u64)>>);
        impl LedgerStore for RecordingStore {
            fn load(&mut self) -> (HashSet<Sid>, u64) {
                self.0.borrow().clone()
            }
            fn record(&mut self, sid: &Sid, q_s: u64) -> std::io::Result<()> {
                let mut st = self.0.borrow_mut();
                st.0.insert(*sid);
                st.1 = q_s;
                Ok(())
            }
        }

        let backing = RecordingStore(Rc::new(RefCell::new((HashSet::new(), 0))));
        let sid = sid_from_commitment(&[0x99u8; 32]);

        // Session 1: consume the nonce; it is persisted to the backing store.
        {
            let mut ledger = ConsumedLedger::with_store(q_s_cap::<MlDsa44>(), backing.clone());
            assert_eq!(ledger.try_consume(&sid, &Q3, &Q3), Ok(()));
            assert_eq!(ledger.signatures(), 1);
        }
        // The backing store retained it (as a durable file would across a crash).
        assert!(backing.0.borrow().0.contains(&sid));
        assert_eq!(backing.0.borrow().1, 1);

        // Session 2 ("after a restart"): a fresh ledger over the same store refuses the
        // reused nonce, and the counter resumes (not reset to 0).
        let mut restarted = ConsumedLedger::with_store(q_s_cap::<MlDsa44>(), backing.clone());
        assert_eq!(
            restarted.signatures(),
            1,
            "counter must resume, not reset (rollback protection)"
        );
        assert_eq!(
            restarted.try_consume(&sid, &Q3, &Q3),
            Err(LedgerReject::Replay),
            "a persisted consumed nonce must stay consumed across a restart",
        );
    }

    /// If the durable store cannot persist the mark, `try_consume` returns
    /// `PersistFailed` and consumes NOTHING — the signer must not emit `z` without a
    /// recorded mark (else a crash-then-replay could harvest two `z_i`).
    #[test]
    fn persist_failure_rejects_and_does_not_consume() {
        #[derive(Debug, Default)]
        struct FailingStore;
        impl LedgerStore for FailingStore {
            fn load(&mut self) -> (HashSet<Sid>, u64) {
                (HashSet::new(), 0)
            }
            fn record(&mut self, _sid: &Sid, _q_s: u64) -> std::io::Result<()> {
                Err(std::io::Error::other("disk full"))
            }
        }

        let mut ledger = ConsumedLedger::with_store(q_s_cap::<MlDsa44>(), FailingStore);
        let sid = sid_from_commitment(&[0x55u8; 32]);
        assert_eq!(
            ledger.try_consume(&sid, &Q3, &Q3),
            Err(LedgerReject::PersistFailed)
        );
        assert!(
            !ledger.is_consumed(&sid),
            "a persist failure must NOT consume the sid"
        );
        assert_eq!(ledger.signatures(), 0);
    }

    #[test]
    fn per_level_caps() {
        assert_eq!(q_s_cap::<MlDsa44>(), 1 << 13);
        assert_eq!(q_s_cap::<talus_core::level::MlDsa65>(), 1 << 14);
        assert_eq!(q_s_cap::<talus_core::level::MlDsa87>(), 1 << 14);
    }

    /// SCOPE: the cap is PER-SIGNER, not a
    /// per-key shared total. `session.rs` builds one `ConsumedLedger` per party. With
    /// per-signer ledgers and quorum-switching, a corrupt party can spread consumption
    /// across DIFFERENT honest signers' quotas, so the per-key TOTAL number of exposed
    /// responses reaches `#honest × Q_cap`, exceeding a single cap. This exercises only the
    /// ledger admission gate at a shrunk cap — NO signatures are produced. It documents the
    /// deployment-scope gap (per-key total holds only under a fixed per-key quorum or a
    /// cross-quorum shared counter, neither enforced here); it is a scope test, not a claim
    /// that the protocol is broken.
    #[test]
    fn cross_quorum_spreads_budget_across_honest_signers() {
        let cap = 2u64; // shrunk cap so the scenario needs no signatures
                        // Corrupt = 1, honest A = 2, honest B = 3; T=2 quorums {1,2} and {1,3}.
        let qa: [PartyId; 2] = [1, 2];
        let qb: [PartyId; 2] = [1, 3];
        // One ledger per honest signer, mirroring session.rs's HashMap<PartyId, ConsumedLedger>.
        let mut ledger_a = ConsumedLedger::new(cap);
        let mut ledger_b = ConsumedLedger::new(cap);
        let mut total_exposed = 0u64;

        // Quorum {1,2}: honest A consumes its OWN quota (cap sessions), then refuses.
        for i in 0..cap {
            assert_eq!(
                ledger_a.try_consume(&sid_from_commitment(&[i as u8; 32]), &qa, &qa),
                Ok(())
            );
            total_exposed += 1;
        }
        assert_eq!(
            ledger_a.try_consume(&sid_from_commitment(&[0xA0; 32]), &qa, &qa),
            Err(LedgerReject::CapReached),
            "honest A's own ledger caps A at Q_cap"
        );
        // Corrupt SWITCHES to quorum {1,3}: honest B consumes its SEPARATE quota.
        for i in 0..cap {
            assert_eq!(
                ledger_b.try_consume(&sid_from_commitment(&[0x80 | i as u8; 32]), &qb, &qb),
                Ok(())
            );
            total_exposed += 1;
        }
        assert_eq!(
            ledger_b.try_consume(&sid_from_commitment(&[0xB0; 32]), &qb, &qb),
            Err(LedgerReject::CapReached),
            "honest B's own ledger caps B at Q_cap"
        );
        // Each honest ledger sits at its own cap, yet the per-key TOTAL exposed responses
        // (cap from A's quorum + cap from B's quorum) is 2*cap > a single cap.
        assert_eq!(ledger_a.signatures(), cap);
        assert_eq!(ledger_b.signatures(), cap);
        assert_eq!(
            total_exposed,
            2 * cap,
            "per-key total = #honest * Q_cap under quorum-switching"
        );
        assert!(
            total_exposed > cap,
            "per-signer caps do NOT bound the per-key total (no shared counter)"
        );
    }

    /// SCHEME B: bound the PER-KEY total number of
    /// exposed responses to `Q_key` WITHOUT any cross-quorum shared counter, by shrinking
    /// each signer's LOCAL quota to `L = floor(Q_key / (N − T + 1))`, while KEEPING quorum
    /// choice. Derivation: each counted response uses a T-quorum with at least `T − f`
    /// honest members, so `(T − f)·N_O ≤ (N − f)·L`; the worst case `f = T − 1` gives
    /// `N_O ≤ (N − T + 1)·L`, and `L = floor(Q_key/(N − T + 1))` makes that `≤ Q_key`.
    /// This exercises ONLY the ledger admission gate at the §8 shrunk values
    /// (Q_key = 6, N = 5, T = 3, f = 2 ⇒ L = 2) — NO signatures are produced. It shows the
    /// SAME quorum-switching adversary of `cross_quorum_spreads_budget_across_honest_signers`
    /// is now bounded by `Q_key` (6), where the full cap `Q_key` would have allowed
    /// `#honest·Q_key` (18). This bounds a COUNT; it is not a claim about the security bits
    /// that count corresponds to (that is obligation (ii), the joint distribution).
    #[test]
    fn budget_option_b_local_quota_bounds_per_key() {
        // §8 shrunk parameters (mirror ML-65 N=5,T=3 with Q_key standing in for Q_cap).
        const Q_KEY: u64 = 6;
        const N: u64 = 5;
        const T: u64 = 3;
        const F: u64 = 2; // = T − 1, the worst case for the bound
        let nt1 = N - T + 1; // = 3
        let l = Q_KEY / nt1; // scheme-B local quota = floor(6/3) = 2
        assert_eq!(l, 2);
        assert_eq!(F, T - 1);

        // f = 2 corrupt (parties 1,2); N − f = 3 honest (parties 3,4,5), each with a LOCAL
        // ledger capped at L (NOT at Q_key). The adversary retains quorum choice.
        let honest: [PartyId; 3] = [3, 4, 5];
        let mut ledgers: Vec<ConsumedLedger> =
            honest.iter().map(|_| ConsumedLedger::new(l)).collect();

        // Worst case f = T − 1: every session's quorum is {two corrupt, one honest} =
        // exactly T − f = 1 honest member, so each session consumes ONE honest quota unit.
        // The adversary spreads across all honest signers to maximize the per-key total.
        let mut total_exposed = 0u64;
        for (h, &hid) in honest.iter().enumerate() {
            let q: [PartyId; 3] = [1, 2, hid]; // 2 corrupt + this honest signer
            for i in 0..l {
                let sid = sid_from_commitment(&[(0x10u8 * (h as u8 + 1)) | i as u8; 32]);
                assert_eq!(ledgers[h].try_consume(&sid, &q, &q), Ok(()));
                total_exposed += 1;
            }
            // This honest signer's OWN local quota L caps its participation.
            assert_eq!(
                ledgers[h].try_consume(&sid_from_commitment(&[0xF0u8 | h as u8; 32]), &q, &q),
                Err(LedgerReject::CapReached),
                "each honest signer's local quota L caps its own participation"
            );
        }

        // Guarantee: per-key total ≤ Q_key with NO shared counter —
        // (T − f)·N_O ≤ (N − f)·L ⇒ N_O ≤ (N − T + 1)·L = 3·2 = 6 = Q_key (tight here).
        assert_eq!(total_exposed, nt1 * l, "per-key total = (N−T+1)·L");
        assert!(
            total_exposed <= Q_KEY,
            "scheme B bounds the per-key total by Q_key"
        );
        // Contrast: the SAME adversary against the FULL per-signer cap Q_key would reach
        // #honest·Q_key = 3·6 = 18 (the gap of cross_quorum_spreads_budget_across_honest_signers).
        assert!(
            (honest.len() as u64) * Q_KEY > Q_KEY,
            "full per-signer cap Q_key leaves the per-key total unbounded (#honest·Q_key = 18)"
        );
    }

    /// The sid derivation is deterministic per commitment and distinct across
    /// commitments — the two properties the reuse guard relies on.
    #[test]
    fn sid_is_deterministic_and_binds_the_commitment() {
        let com_a = [0x11; 32];
        let com_b = [0x22; 32];
        // Same commitment → same sid (a genuine reuse is caught as a replay).
        assert_eq!(sid_from_commitment(&com_a), sid_from_commitment(&com_a));
        // Different commitment → different sid (distinct nonces never collide).
        assert_ne!(sid_from_commitment(&com_a), sid_from_commitment(&com_b));
        // Domain separation: the sid is not the commitment itself.
        assert_ne!(sid_from_commitment(&com_a), com_a);
    }
}

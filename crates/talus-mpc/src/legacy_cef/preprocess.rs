//! TALUS-MPC offline preprocessing, the distributed pipeline — a straight
//! composition of the following steps. All parties are simulated in one process. A
//! passing nonce is carried through the on-shares pipeline and its `w1` equals
//! `HighBits(A·y)` byte-for-byte (checked by [`preprocess_one`]'s comparison test).
//! Three reference shortcuts remain: a plaintext clearance pre-check for failing
//! candidates, the reconstruction of `w1` from the first `T` output shares, and the
//! re-sharing of that `w1` by one process.
//!
//! Per nonce, over a committee `C` (`|C| = coord.num_parties ≥ 2T-1`) bound to the
//! signing quorum `S` (`signing_set`, `|S| = T`):
//!   1. [`nonce_gen::nonce_dkg`](crate::nonce_gen::nonce_dkg) — committee draws `ŷ_h`, VSS to `S`;
//!   2. [`bounded_nonce::prove_bounded_nonce`](crate::bounded_nonce::prove_bounded_nonce) — range proof, abort on an out-of-range contribution;
//!   3. [`decompose::decompose_and_deal`](crate::decompose::decompose_and_deal) — floor Decompose + VSS-deal;
//!   4. [`rho_mask::rand_stripe_coord`](crate::rho_mask::rand_stripe_coord) — full-stripe `[ρ_h]`;
//!   5. [`open_b::open_b`](crate::open_b::open_b) — open the masked aggregate `B`;
//!   6. [`cef::cef_combine_coord`](crate::legacy_cef::cef::cef_combine_coord) — on-shares carry elimination → `[w_1]_2`, `[x]_2`;
//!   7. [`bcc::bcc_pass`](crate::legacy_cef::bcc::bcc_pass) — BCC filter (discard + retry on fail);
//!   8. [`w1_commit`](crate::w1_commit) / [`w1_sharing_commit`](crate::w1_sharing_commit) — commitment binding Round 1.
//!
//! COST: simulating every party's shares and every authenticated AND for all
//! `n_ℓ·k` coordinates is the dominant cost of a single-process MPC reference: about
//! 12 s of wall time per passing nonce at ML-DSA-65 with 3 rayon threads (measured with
//! the `quickstart` example), more on one core. Batch tests that preprocess many nonces
//! are `#[ignore]`d (reference-vector generation on demand).

use std::collections::HashMap;

use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;
use talus_core::{
    error::{Result, TalusError},
    level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps},
    mldsa::decompose,
    params::{N, Q},
    sharing::PartyId,
};

use zeroize::Zeroize;

use crate::bounded_nonce::verify_committee_binding;
use crate::decompose::decompose_and_deal;
use crate::keygen::MpcCoordinatorState;
use crate::legacy_cef::bcc::bcc_pass;
use crate::legacy_cef::cef::cef_combine_coord;
use crate::legacy_cef::cef_adder::SharedInt;
use crate::nonce_gen::nonce_dkg;
use crate::open_b::open_b;
use crate::rho_mask::{rand_stripe_coord, CoordMask};

/// A preprocessed nonce for TALUS-MPC (interface unchanged from the PoC so the
/// online sign path and KATs are source-compatible).
///
/// Carries ephemeral secrets (`y_shares`, `ay_shares`, `r0`, `w1_shares`). Disclosure
/// of a nonce share is direct key recovery (see `nonce_ledger`'s RED test), so this
/// zeroizes those fields on drop and redacts them from `Debug` — the same treatment
/// `MpcSignerState` gives the long-term key shares.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct MpcPreprocessedNonce<P: MlDsaLevel> {
    /// `w1 = HighBits(A·y)`, computed by the real CEF. In this single-process reference it is
    /// the value the secret-shared `⟨w1⟩` (`w1_shares`) reconstructs to, kept for the online
    /// fast path; a fully-distributed deployment stores only the shares + commitment-to-shares
    /// and opens `w1` online in Round 1 (`open_w1_from_shares`).
    pub w1: P::S2Vec,
    /// Hiding-and-binding commitment to `w1` (Round-1 anti-equivocation; single-process fast path).
    pub com_w1: [u8; 32],
    /// The 32-byte opening for `com_w1`.
    pub w1_opening: [u8; 32],
    /// The secret-shared `⟨w1⟩` — a degree-`(T-1)`
    /// Shamir sharing of `w1` over the signing quorum. The pool commits to the SHARE ROWS, not
    /// to plaintext `w1`, so a preprocessing adversary never learns `w1` before `μ`.
    pub w1_shares: HashMap<PartyId, P::S2Vec>,
    /// Per-row 32-byte openings for the `⟨w1⟩` row commitments.
    pub w1_row_openings: HashMap<PartyId, [u8; 32]>,
    /// Hiding-and-binding commitment to the `⟨w1⟩` SHARING (`w1_sharing_commit`), opened online.
    pub w1_sharing_com: [u8; 32],
    /// Centered low part `r0 = LowBits(A·y)` (BCC target; not consumed by signing).
    pub r0: P::S2Vec,
    /// The quorum's nonce shares `ŷ_i` for `i ∈ S` (online `z_i = ŷ_i + c·s1_i`).
    pub y_shares: HashMap<PartyId, P::S1Vec>,
    /// `A·ŷ_i` shares for the quorum.
    pub ay_shares: HashMap<PartyId, P::S2Vec>,
    pub signing_set: Vec<PartyId>,
}

impl<P: MlDsaLevel> Drop for MpcPreprocessedNonce<P> {
    fn drop(&mut self) {
        // Zeroize the ephemeral secrets. w1 / com_w1 / openings are commitments
        // (already public in Round 1) and are left as-is.
        for v in self.y_shares.values_mut() {
            v.zeroize();
        }
        for v in self.ay_shares.values_mut() {
            v.zeroize();
        }
        self.r0.zeroize();
        for v in self.w1_shares.values_mut() {
            v.zeroize();
        }
    }
}

/// storage export (data isolation of the single-process TEST-HARNESS output; the
/// in-memory object keeps every share for the internal tests). A STORED file carries only
/// what its consumer reads online:
/// * signer `pid`: `signing_set`, `com_w1`, `w1`, `w1_opening`, `w1_sharing_com` and ITS OWN
///   `y_shares[pid]`; no other party's nonce share, no `ay_shares` / `w1_shares` /
///   `w1_row_openings`, and `r0` zeroed;
/// * coordinator: the same public fields with NO nonce share and `r0` zeroed.
///
/// The plaintext `w1` stays (documented reference deviation). Wire signing is unchanged.
impl<P: MlDsaLevel> MpcPreprocessedNonce<P> {
    fn public_projection(&self) -> Self {
        Self {
            w1: self.w1.clone(),
            com_w1: self.com_w1,
            w1_opening: self.w1_opening,
            w1_shares: HashMap::new(),
            w1_row_openings: HashMap::new(),
            w1_sharing_com: self.w1_sharing_com,
            r0: P::s2_zero(),
            y_shares: HashMap::new(),
            ay_shares: HashMap::new(),
            signing_set: self.signing_set.clone(),
        }
    }

    /// The file signer `pid` stores; `None` if `pid` is not in the signing set or has no share.
    pub fn export_for_signer(&self, pid: PartyId) -> Option<Self> {
        if !self.signing_set.contains(&pid) {
            return None;
        }
        let y = self.y_shares.get(&pid)?.clone();
        let mut out = self.public_projection();
        out.y_shares.insert(pid, y);
        Some(out)
    }

    /// The file the coordinator stores: public fields only, no nonce share.
    pub fn export_for_coordinator(&self) -> Self {
        self.public_projection()
    }

    fn has_no_unused_secrets(&self) -> bool {
        self.ay_shares.is_empty()
            && self.w1_shares.is_empty()
            && self.w1_row_openings.is_empty()
            && (0..P::K).all(|k| self.r0.poly(k).coeffs.iter().all(|&c| c == 0))
    }

    /// True iff this is exactly a signer-`pid` export (own nonce share only).
    pub fn is_signer_export(&self, pid: PartyId) -> bool {
        self.signing_set.contains(&pid)
            && self.y_shares.len() == 1
            && self.y_shares.contains_key(&pid)
            && self.has_no_unused_secrets()
    }

    /// True iff this is a coordinator export (no nonce share at all).
    pub fn is_coordinator_export(&self) -> bool {
        self.y_shares.is_empty() && self.has_no_unused_secrets()
    }
}

impl<P: MlDsaLevel> std::fmt::Debug for MpcPreprocessedNonce<P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MpcPreprocessedNonce")
            .field("signing_set", &self.signing_set)
            .field("com_w1", &"<commitment>")
            .field("y_shares", &"<REDACTED>")
            .field("ay_shares", &"<REDACTED>")
            .field("r0", &"<REDACTED>")
            .field("w1_shares", &"<REDACTED>")
            .finish_non_exhaustive()
    }
}

impl<P: MlDsaLevel> MpcPreprocessedNonce<P> {
    /// The online Round-1 `⟨w1⟩` open (the MPC-profile counterpart of revealing
    /// `w1_opening` for `com_w1`). Reveal every quorum row, verify all of them against the
    /// sharing commitment `w1_sharing_com`, then reconstruct `w1` by degree-`(T-1)` Lagrange
    /// interpolation at `0`. Returns the reconstructed `w1` — byte-identical to [`Self::w1`]
    /// for honest shares — or an error if a row was equivocated (commitment mismatch) or the
    /// sharing is inconsistent. This is the path a fully-distributed deployment runs so that
    /// plaintext `w1` is never formed during preprocessing.
    pub fn open_w1_from_shares(&self) -> Result<P::S2Vec> {
        let mut ids: Vec<PartyId> = self.w1_shares.keys().copied().collect();
        ids.sort_unstable();
        let mut revealed: Vec<(u32, Vec<u8>, [u8; 32])> = Vec::with_capacity(ids.len());
        let mut party_shares: Vec<crate::dkg::PartyShare> = Vec::with_capacity(ids.len());
        for pid in ids {
            let sv = &self.w1_shares[&pid];
            let opening = *self
                .w1_row_openings
                .get(&pid)
                .ok_or(TalusError::InvalidParameter(
                    "open_w1_from_shares: missing ⟨w1⟩ row opening",
                ))?;
            let mut row_bytes = Vec::with_capacity(P::K * N * 4);
            let mut polys: Vec<[u32; N]> = Vec::with_capacity(P::K);
            for k in 0..P::K {
                polys.push(sv.poly(k).coeffs);
                for c in 0..N {
                    row_bytes.extend_from_slice(&sv.poly(k).coeffs[c].to_le_bytes());
                }
            }
            revealed.push((pid, row_bytes, opening));
            party_shares.push(crate::dkg::PartyShare {
                party_id: pid,
                polys,
            });
        }
        if !crate::w1_sharing_commit::verify_w1_sharing(&revealed, &self.w1_sharing_com) {
            return Err(TalusError::InvalidParameter(
                "open_w1_from_shares: ⟨w1⟩ row commitment verification failed",
            ));
        }
        let coeffs = crate::dkg::open_coeffs(&party_shares)?;
        let mut w1 = P::s2_zero();
        for (k, coeff) in coeffs.iter().enumerate().take(P::K) {
            w1.poly_mut(k).coeffs = *coeff;
        }
        Ok(w1)
    }
}

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

fn share_int(v: u64, width: usize, threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> SharedInt {
    (0..width)
        .map(|i| crate::boolean::bshare(((v >> i) & 1) as u8, threshold, n, rng).unwrap())
        .collect()
}

/// Regroup per-committee full-stripe masks (per-coord `CoordMask.arith`) into the
/// per-party `S2Vec` sharing `open_b` consumes.
fn rho_to_party_shares<P: MlDsaLevel>(
    coords: &[CoordMask],
    committee: usize,
) -> HashMap<PartyId, P::S2Vec> {
    let mut map: HashMap<PartyId, P::S2Vec> =
        (1..=committee as u32).map(|i| (i, P::s2_zero())).collect();
    for (j, cm) in coords.iter().enumerate() {
        let (k, c) = (j / N, j % N);
        for sh in &cm.arith {
            map.get_mut(&sh.party_id).unwrap().poly_mut(k).coeffs[c] = sh.value;
        }
    }
    map
}

/// Whether the offline preprocess runs its two heavy per-coordinate loops (ρ-gen and
/// CEF) across cores. `true` (the default) uses rayon; `false` uses a single core. Both
/// modes drive the same closures over the same sequentially-drawn seeds, so the output is
/// byte-identical; the switch only trades cores for wall-time.
static USE_MULTICORE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// Set the multi-core switch. Process-global, read at each `preprocess_one`; the default
/// is multi-core.
pub fn set_multicore(on: bool) {
    USE_MULTICORE.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// The current value of the multi-core switch (default `true`).
pub fn multicore() -> bool {
    USE_MULTICORE.load(std::sync::atomic::Ordering::Relaxed)
}

/// An `(n, T)` the library's CEF conversion path cannot run, reported by
/// [`check_library_params`] before any key material or preprocessing work is produced.
/// Without the check, such a committee would only show up as every preprocessing attempt
/// being discarded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsupportedParams {
    /// `ML-DSA-44`, `ML-DSA-65` or `ML-DSA-87`.
    pub level: &'static str,
    /// Committee size `n = |C|`.
    pub committee: usize,
    /// Threshold `T`.
    pub threshold: usize,
    /// Largest committee the CEF path supports at this level ([`cef_max_committee`]).
    pub max_committee: usize,
    /// Which condition failed.
    pub reason: &'static str,
}

impl std::fmt::Display for UnsupportedParams {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unsupported (n, T) = ({}, {}) at {} for the library CEF path: {}; this level \
             supports n >= 2T-1 with n <= {} (the CEF conversion needs 2|C|(alpha-1) < q)",
            self.committee, self.threshold, self.level, self.reason, self.max_committee
        )
    }
}

impl std::error::Error for UnsupportedParams {}

/// The FIPS 204 name of level `P`, recognised by its matrix shape `(K, L)`.
fn level_name<P: MlDsaLevel>() -> &'static str {
    let shape = (P::K, P::L);
    if shape == (MlDsa44::K, MlDsa44::L) {
        "ML-DSA-44"
    } else if shape == (MlDsa65::K, MlDsa65::L) {
        "ML-DSA-65"
    } else if shape == (MlDsa87::K, MlDsa87::L) {
        "ML-DSA-87"
    } else {
        "this ML-DSA level"
    }
}

/// The largest committee `|C|` the library's CEF conversion supports at level `P`: the
/// largest `c` with `c < alpha`, `(q-1)/alpha >= c+1` and `2c(alpha-1) < q` — the public-
/// parameter limits [`cef_combine_coord`] enforces per coordinate. 8 at ML-DSA-65/87 and 22 at
/// ML-DSA-44. Validation only: this does not change the conversion.
pub fn cef_max_committee<P: MlDsaLevel>() -> usize {
    let (q, alpha) = (Q as u128, P::ALPHA as u128);
    let m = (q - 1) / alpha;
    // 2c(alpha-1) < q  <=>  c <= (q-1) / (2(alpha-1)).
    let by_b = (q - 1) / (2 * (alpha - 1));
    let by_alpha = alpha - 1; // c < alpha
    let by_m = m - 1; // m >= c + 1
    by_b.min(by_alpha).min(by_m) as usize
}

/// Up-front validation of `(threshold, committee)` for the library path (key generation for
/// signing, preprocessing, [`TalusSession`](crate::legacy_cef::TalusSession)): `T >= 1`, `n >= 2T-1`, and
/// `n <= cef_max_committee::<P>()`.
///
/// Returns the first condition that fails as [`UnsupportedParams`]; its `Display` names the
/// supported range. The last bound belongs to the CEF conversion, not to the protocol.
pub fn check_library_params<P: MlDsaLevel>(
    threshold: usize,
    committee: usize,
) -> std::result::Result<(), UnsupportedParams> {
    let max_committee = cef_max_committee::<P>();
    let err = |reason| UnsupportedParams {
        level: level_name::<P>(),
        committee,
        threshold,
        max_committee,
        reason,
    };
    if threshold < 1 {
        return Err(err("T must be at least 1"));
    }
    if threshold > committee / 2 + committee % 2 {
        // n < 2T-1, computed without `2*threshold` (no overflow).
        return Err(err("the committee needs n >= 2T-1 (honest majority)"));
    }
    if committee > max_committee {
        return Err(err(
            "the committee is larger than the CEF conversion supports",
        ));
    }
    Ok(())
}

/// [`preprocess_one`] with the up-front parameter check returned as an error instead of a
/// panic. `Ok(None)` is an ordinary discarded attempt (clearance or binding rejection).
pub fn try_preprocess_one<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    signing_set: &[PartyId],
    rng: &mut ChaCha20Rng,
) -> std::result::Result<Option<MpcPreprocessedNonce<P>>, UnsupportedParams> {
    check_library_params::<P>(coord.threshold, coord.num_parties)?;
    Ok(preprocess_one_unchecked(coord, signing_set, rng))
}

/// Run the real pipeline for ONE nonce. Returns `None` if the range proof / committee binding
/// rejects a committee member's contribution or the nonce fails BCC — both are
/// discard-and-retry cases in [`batch_preprocess_mpc`].
///
/// # Panics
/// If the committee is not supported by the library CEF path ([`check_library_params`]); the
/// message names the supported range. Use [`try_preprocess_one`] to get the error instead.
pub fn preprocess_one<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    signing_set: &[PartyId],
    rng: &mut ChaCha20Rng,
) -> Option<MpcPreprocessedNonce<P>> {
    try_preprocess_one(coord, signing_set, rng).unwrap_or_else(|e| panic!("{e}"))
}

fn preprocess_one_unchecked<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    signing_set: &[PartyId],
    rng: &mut ChaCha20Rng,
) -> Option<MpcPreprocessedNonce<P>> {
    // Nonce-DKG (produces the committee sharings the committee binding checks).
    let pooled = nonce_dkg::<P>(coord.num_parties, signing_set, coord.threshold, rng);
    preprocess_one_with_nonce(coord, pooled, signing_set, rng)
}

/// Structural validation of a `PooledNonce` for the preprocess entry — performs NO
/// cryptographic operations, so it runs BEFORE any indexing or the plaintext BCC. It
/// guarantees every later index (`contributions[h]`, `contrib_shares[h][&i]`, `shares[&i]`)
/// is in-bounds and that the quorum is internally consistent, so a deficient or mismatched
/// container is rejected (`Err`) rather than panicking mid-pipeline. The cryptographic
/// binding ([`verify_committee_binding`]) still re-checks the containers it indexes.
pub(crate) fn validate_pooled_structure<P: MlDsaLevel>(
    pooled: &crate::nonce_gen::PooledNonce<P>,
    signing_set: &[PartyId],
    committee_size: usize,
    threshold: usize,
) -> Result<()> {
    if threshold < 1 {
        return Err(TalusError::InvalidParameter(
            "preprocess: threshold must be >= 1",
        ));
    }
    if threshold > committee_size / 2 + committee_size % 2 {
        // n < 2T-1, computed without `2*threshold`/`n+1` (no overflow).
        return Err(TalusError::InvalidParameter(
            "preprocess: committee needs |C| >= 2T-1",
        ));
    }
    // Quorum: exactly `threshold` DISTINCT points, each INSIDE the committee {1..=|C|}.
    // The downstream derivation aggregates committee sharings on quorum points, so a quorum
    // point outside the committee has no sharing — reject it explicitly (this is the
    // documented restriction: the single-process reference maps the quorum onto committee
    // evaluation points 1..=|C|, not a disjoint global numbering).
    if signing_set.len() != threshold {
        return Err(TalusError::InvalidParameter(
            "preprocess: |signing_set| != threshold",
        ));
    }
    let mut seen = std::collections::HashSet::new();
    for &i in signing_set {
        if i < 1 || i as usize > committee_size {
            return Err(TalusError::InvalidParameter(
                "preprocess: quorum point outside committee 1..=|C|",
            ));
        }
        if !seen.insert(i) {
            return Err(TalusError::InvalidParameter(
                "preprocess: duplicate quorum point",
            ));
        }
    }
    // The pooled nonce's recorded quorum must match the signing set (as sets).
    let mut recorded = pooled.quorum.clone();
    let mut requested = signing_set.to_vec();
    recorded.sort_unstable();
    requested.sort_unstable();
    if recorded != requested {
        return Err(TalusError::InvalidParameter(
            "preprocess: pooled.quorum != signing_set",
        ));
    }
    // Committee-sized containers.
    if pooled.contributions.len() != committee_size {
        return Err(TalusError::InvalidParameter(
            "preprocess: contributions count != committee size",
        ));
    }
    if pooled.contrib_shares.len() != committee_size {
        return Err(TalusError::InvalidParameter(
            "preprocess: contrib_shares count != committee size",
        ));
    }
    for cs in &pooled.contrib_shares {
        if cs.len() != committee_size {
            return Err(TalusError::InvalidParameter(
                "preprocess: a member's share map is not the full committee",
            ));
        }
        for j in 1..=committee_size as u32 {
            if !cs.contains_key(&j) {
                return Err(TalusError::InvalidParameter(
                    "preprocess: a member's share map is missing a committee id",
                ));
            }
        }
    }
    // Online quorum shares: exactly the signing set (no missing, no extra).
    if pooled.shares.len() != threshold {
        return Err(TalusError::InvalidParameter(
            "preprocess: quorum share count != threshold",
        ));
    }
    for &i in signing_set {
        if !pooled.shares.contains_key(&i) {
            return Err(TalusError::InvalidParameter(
                "preprocess: missing a quorum share",
            ));
        }
    }
    Ok(())
}

/// Quorum-share connection (structural, no crypto): derive each online quorum share as the aggregate of the
/// binding-checked committee sharings on that point, requiring the supplied `pooled.shares`
/// to match coefficient-for-coefficient. Returns the derived shares, or `None` on any
/// mismatch. Assumes [`validate_pooled_structure`] has passed, so every index is in-bounds.
fn derive_quorum_shares_if_consistent<P: MlDsaLevel>(
    pooled: &crate::nonce_gen::PooledNonce<P>,
    signing_set: &[PartyId],
    committee: usize,
) -> Option<HashMap<PartyId, P::S1Vec>> {
    let q = Q as u64;
    let mut y_shares: HashMap<PartyId, P::S1Vec> = HashMap::new();
    for &i in signing_set {
        let supplied = pooled.shares.get(&i)?;
        let mut acc = P::s1_zero();
        let mut consistent = true;
        for li in 0..P::L {
            for c in 0..N {
                let mut v = 0u64;
                for h in 0..committee {
                    v = (v + pooled.contrib_shares[h].get(&i)?.poly(li).coeffs[c] as u64) % q;
                }
                acc.poly_mut(li).coeffs[c] = v as u32;
                if supplied.poly(li).coeffs[c] as u64 != v {
                    consistent = false;
                }
            }
        }
        if !consistent {
            return None; // supplied quorum share != aggregate of the verified committee shares
        }
        y_shares.insert(i, acc);
    }
    Some(y_shares)
}

/// Rounds `r` of the E-decomp linear-consistency check. Soundness per check is EXACTLY q^{-r}
/// (a standard linear-check argument), given fixed residuals, independent uniform challenges, and a
/// correct opening interface. With q = 8380417 < 2^23, 6·log2(q) ≈ 137.99, so q^{-6} ≈
/// 2^{-137.99} — i.e. ≤ 2^{-137}, NOT ≤ 2^{-138}. `r = 6` is a TENTATIVE implementation
/// parameter, NOT an approved overall security budget; a deployment sets `r` for its
/// q^{-r}·E[T] lifetime target. The paper keeps the exact q^{-r}.
const DECOMP_BINDING_ROUNDS: usize = 6;

/// Decomposition binding check (linear check).
///
/// SINGLE-PROCESS ARITHMETIC-CONSISTENCY CHECK — NOT a completed shared-protocol binding.
/// Checks the FIPS decomposition relation
/// ```text
///   R_h :  α·what_hi_h + r0_h − A·ŷ_h ≡ 0  (mod q)   (per coordinate)
/// ```
/// where `what_hi` is the SAME per-coordinate high value the CEF shares into the carry
/// combination (`⌊(A·ŷ_h)/α⌋`), `[r0_h]` is the dealt low the CEF consumes via `open_b`, and
/// `[ŷ_h]` is the SAME committee nonce sharing (`contrib_shares`, the g_h) the committee binding
/// checks — mapped through the public matrix `A`. `[r0_h] − A·[ŷ_h]` is a LOCAL linear
/// combination of degree-`(T-1)` committee sharings over `{1..=|C|}`. `d` is the per-`(h,coord)`
/// CONCATENATION of the residuals and `χ = concat(χ_h)` is a BLOCK challenge (one `χ_h` per
/// member), so the opened scalar is `⟨χ, d⟩ = Σ_h ⟨χ_h, e_h⟩` — NOT a sum of residuals: honest
/// blocks are 0 and drop out; distinct corrupt blocks are NOT forced to cancel (a fixed nonzero
/// `d` is missed with probability 1/q per round — independent `χ` can still occasionally hit
/// 0, but the concatenation does not make blocks cancel structurally). Honest `e_h = 0` is the
/// honest decomposition's correctness plus value-preserving sharing/conversion, not F_LSS alone.
/// Each round draws a uniform `χ` (fixed AFTER the shares) and opens `⟨χ, d⟩` via
/// [`crate::mpc::open_checked`]: honest ⇒ every residual is 0 ⇒ opens 0; a value `d ≠ 0`
/// survives all `r` rounds with probability exactly q^{-r}. Returns `Ok(false)` on a
/// nonzero open (reject), `Err` on an inconsistent share (abort) or a malformed container.
///
/// VISIBILITY MODEL (a model fact, not just wording):
/// * Current code: `what_hi` is a PLAINTEXT value the single-process reference reads, added
///   per-coordinate to check the arithmetic relation.
/// * Target protocol: `what_hi` MUST stay SECRET-SHARED — it is NOT a protocol-public value
///   just because this reference can read it. Adding `α·what_hi` as a per-coordinate constant is
///   a single-process convenience; a distributed run would have to make that constant known to
///   every party, changing the information available. A privacy proof must target the shared
///   high plus the CEF-conversion interface and must NOT be handed the honest party's high for
///   free.
///
/// WHAT THIS ESTABLISHES vs. NOT:
/// * Establishes: the reference's check and the CEF's `share_int(what_hi, …)` use the SAME
///   numeric high value (same variable, single-process data source).
/// * Does NOT establish: under malicious execution, the bit-shares fed into the CEF actually
///   represent the checked high. That is the high-conversion (A2B / on-shares) obligation — a
///   concrete gap, NOT "the distributed connection only needs to be put on the network".
///
/// DETECTION ONLY (not attribution), and mod-q algebraic equality ONLY: a non-canonical /
/// out-of-range but equation-preserving pair (e.g. `what_hi+1`, `r0−α`) STILL PASSES — see
/// `decomp_binding_boundary_equation_holds_but_not_a_legal_decomposition`; excluding those is
/// the integer-range / canonical / mod-q-wraparound obligation (edaBit), still open, as are the
/// failure/abort privacy transcript and the F_Coin/RO realization. `χ` here comes from the PRG (F_Coin idealization).
#[allow(clippy::too_many_arguments)] // the step's inputs, one argument each
fn verify_decomp_binding<P: MlDsaLevel>(
    what_hi: &[Vec<u64>],
    dealt: &[crate::decompose::DealtDecomp<P>],
    contrib_shares: &[HashMap<PartyId, P::S1Vec>],
    a: &P::AMatrix,
    committee: usize,
    threshold: usize,
    rounds: usize,
    rng: &mut ChaCha20Rng,
) -> Result<bool> {
    use talus_core::sharing::shamir::ShamirShare;
    // Validate BEFORE indexing (rounds >= 1, so zero rounds cannot vacuously accept).
    if rounds < 1 {
        return Err(TalusError::InvalidParameter(
            "decomp binding: rounds must be >= 1",
        ));
    }
    let total = P::K * N;
    if what_hi.len() != committee || dealt.len() != committee || contrib_shares.len() != committee {
        return Err(TalusError::InvalidParameter(
            "decomp binding: per-committee container length mismatch",
        ));
    }
    for h in 0..committee {
        if what_hi[h].len() != total {
            return Err(TalusError::InvalidParameter(
                "decomp binding: what_hi[h] length != K*N",
            ));
        }
        if dealt[h].r0_shares.len() != committee || contrib_shares[h].len() != committee {
            return Err(TalusError::InvalidParameter(
                "decomp binding: a member's share map is not the full committee",
            ));
        }
        for j in 1..=committee as u32 {
            if !dealt[h].r0_shares.contains_key(&j) || !contrib_shares[h].contains_key(&j) {
                return Err(TalusError::InvalidParameter(
                    "decomp binding: a member's share map is missing a committee id",
                ));
            }
        }
    }
    let q = Q as u64;
    let alpha = P::ALPHA;
    let points: Vec<u32> = (1..=committee as u32).collect();

    // A·[ŷ_h] at each committee point: the nonce sharing mapped through the public matrix, a
    // degree-(T-1) sharing of A·ŷ_h in the SAME F_q committee domain as [r0_h].
    let ay: Vec<Vec<P::S2Vec>> = (0..committee)
        .map(|h| {
            points
                .iter()
                .map(|&j| P::mat_vec_mul(a, &contrib_shares[h][&j]))
                .collect()
        })
        .collect();

    for _ in 0..rounds {
        // χ ← F_q^{|C|·k·N}, drawn AFTER the shares are fixed (single-process F_Coin
        // idealization). The SAME χ weights the residual at every committee point.
        let chi: Vec<u64> = (0..committee * total)
            .map(|_| talus_core::params::rand_mod_q(rng) as u64)
            .collect();
        // The χ-weighted residual is itself degree-(T-1) shared over the committee points; its
        // share at point j is Σ_{h,k,c} χ · (α·what_hi + r0 − A·ŷ)_h,k,c evaluated at j.
        let mut combo: Vec<ShamirShare> = Vec::with_capacity(committee);
        for (jx, &j) in points.iter().enumerate() {
            let mut s = 0u64;
            let mut ci = 0usize;
            for h in 0..committee {
                let r0 = &dealt[h].r0_shares[&j];
                let ayhj = &ay[h][jx];
                for k in 0..P::K {
                    for c in 0..N {
                        // residual share at point j: α·what_hi + r0 − A·ŷ. Reduce the (possibly
                        // out-of-range / faulty) high mod q FIRST so `α·what_hi` cannot overflow
                        // u64; the relation is mod q regardless (α, wh < q ⇒ α·wh < 2^46). The
                        // integer range of what_hi is a SEPARATE, still-open obligation.
                        let wh = what_hi[h][k * N + c] % q;
                        let resid = (alpha * wh
                            + r0.poly(k).coeffs[c] as u64
                            + (q - ayhj.poly(k).coeffs[c] as u64))
                            % q;
                        s = (s + chi[ci] * resid) % q;
                        ci += 1;
                    }
                }
            }
            combo.push(ShamirShare {
                party_id: j,
                value: s as u32,
            });
        }
        // Open ⟨χ, d⟩ with the honest-majority consistency check (|C| ≥ 2T-1 points).
        if crate::mpc::open_checked(&combo, threshold)? != 0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The pipeline for ONE nonce given an already-generated `pooled` nonce. Split out from
/// [`preprocess_one`] so a test can inject a fault at the real data handoff (a tampered
/// committee nonce sharing) and confirm the binding discards it (returns `None`) BEFORE
/// decompose/CEF — i.e. a failing candidate never reaches the signable pool.
pub(crate) fn preprocess_one_with_nonce<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    pooled: crate::nonce_gen::PooledNonce<P>,
    signing_set: &[PartyId],
    rng: &mut ChaCha20Rng,
) -> Option<MpcPreprocessedNonce<P>> {
    let a = P::expand_a(&coord.pk.rho);
    let threshold = coord.threshold;
    let committee = coord.num_parties; // |C| >= 2T-1
    let n = committee;
    let alpha = P::ALPHA;
    let gamma2 = P::GAMMA2 as u64;
    let beta = P::BETA as u64;
    let q = Q as u64;
    let l_alpha = wbits(alpha - 1);
    let m = (q - 1) / alpha;
    let m_width = wbits(m);
    let total = P::K * N;

    // Structural validation FIRST (no crypto): reject a deficient or mismatched container
    // HERE — before any indexing or the plaintext BCC below indexes `contributions[h]` — so
    // a bad handoff is discarded (`None`) instead of panicking mid-pipeline. The
    // cryptographic binding re-checks the containers its own path indexes.
    validate_pooled_structure::<P>(&pooled, signing_set, committee, threshold).ok()?;

    // Simulation optimization (NOT a protocol change): the aggregate BCC outcome is a
    // deterministic function of the nonce, so check it in plaintext up front and skip
    // the ~minutes of on-shares MPC (bounded proof + ρ edaBits + CEF) for a nonce the
    // real on-shares BCC (still run below) would discard anyway. This only
    // avoids wasted single-process simulation; it never changes which nonces are
    // output. `y`/`r0_plain` are reused for the returned `r0` + `ay_shares`.
    // Reconstruct the pooled nonce as the plaintext sum of the committee contributions
    // (equal to the Lagrange reconstruction of the quorum shares, but INDEPENDENT of the
    // supplied `pooled.shares`, so a tampered quorum share cannot steer this BCC check).
    let mut y = P::s1_zero();
    for h in 0..committee {
        for li in 0..P::L {
            for c in 0..N {
                let cur = y.poly(li).coeffs[c] as u64;
                y.poly_mut(li).coeffs[c] =
                    ((cur + pooled.contributions[h].poly(li).coeffs[c] as u64) % q) as u32;
            }
        }
    }
    let w_true = P::mat_vec_mul(&a, &y);
    let mut r0_plain = P::s2_zero();
    for k in 0..P::K {
        for c in 0..N {
            let (_, r0v) = decompose(w_true.poly(k).coeffs[c], P::GAMMA2);
            r0_plain.poly_mut(k).coeffs[c] = if r0v < 0 {
                (r0v as i64 + Q as i64) as u32
            } else {
                r0v as u32
            };
        }
    }
    if !talus_core::bcc::bcc_holds::<P>(&r0_plain) {
        return None;
    }

    // Range proof + committee binding to the committee nonce sharing (the SAME g_h that
    // produced the quorum shares). A failing candidate is discarded HERE — before
    // decompose/CEF — so it never reaches the signable pool.
    if !verify_committee_binding::<P>(&pooled, committee, threshold, rng).ok()? {
        return None;
    }

    // Quorum-share connection: tie the ONLINE quorum shares to the VERIFIED committee sharings — derive each
    // from the (binding-checked) `contrib_shares` and reject a supplied `pooled.shares` that
    // differs, so the sharing the binding checked and the sharing signing uses cannot be two
    // independently-substituted copies. The rejection stage is directly observed by the unit
    // test `p110b_rejects_inconsistent_quorum_share_directly`. This is the single-process
    // reference's connection; the distributed C→S delivery protocol remains an open
    // obligation.
    let y_shares = derive_quorum_shares_if_consistent::<P>(&pooled, signing_set, committee)?;

    // Floor Decompose + VSS-deal.
    let dealt =
        decompose_and_deal::<P>(&pooled.contributions, &a, committee, threshold, rng).ok()?;

    // Per-h plaintext product ŵ_h and its floor high `what_hi[h][j] = ⌊ŵ_h,j/α⌋` — the EXACT
    // high input the CEF shares into the carry combination (CEF). Computed HERE so the
    // E-decomp binding below checks the SAME high the CEF uses (not a dead parallel copy).
    let what: Vec<_> = pooled
        .contributions
        .iter()
        .map(|y| P::mat_vec_mul(&a, y))
        .collect();
    let what_hi: Vec<Vec<u64>> = what
        .iter()
        .map(|wh| {
            (0..total)
                .map(|j| wh.poly(j / N).coeffs[j % N] as u64 / alpha)
                .collect()
        })
        .collect();

    // Decomposition binding: SINGLE-PROCESS arithmetic-consistency check (NOT a completed
    // shared-protocol binding). Verify α·what_hi_h + [r0_h] − A·[ŷ_h] ≡ 0 (mod q) on the high
    // `what_hi` the CEF uses, the dealt low `[r0_h]` (fed to `open_b`→CEF), and the binding-checked
    // nonce sharing — BEFORE the CEF consumes them. NOTE: `what_hi` is plaintext HERE only; the
    // target protocol keeps it secret-shared, and the malicious-case guarantee that the CEF's
    // bit-shares represent this checked high (A2B / on-shares) is still OPEN. Detection only;
    // range/canonical/privacy/F_Coin obligations remain open.
    if !verify_decomp_binding::<P>(
        &what_hi,
        &dealt,
        &pooled.contrib_shares,
        &a,
        committee,
        threshold,
        DECOMP_BINDING_ROUNDS,
        rng,
    )
    .ok()?
    {
        return None;
    }

    let r0_shares: Vec<_> = dealt.iter().map(|d| d.r0_shares.clone()).collect();

    // ρ masks, parallelized. Each of the `committee × total` full-stripe masks is
    // independent, so draw a per-cell seed SEQUENTIALLY from the main stream (fixed count,
    // deterministic) and run the rejection sampling on cores. `rand_stripe_coord` is
    // deterministic per seed, so the result is identical to a sequential run and
    // independent of core count.
    let rho_seeds: Vec<[u8; 32]> = (0..committee * total)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            s
        })
        .collect();
    let gen_rho = |seed: &[u8; 32]| {
        rand_stripe_coord(alpha, threshold, n, &mut ChaCha20Rng::from_seed(*seed))
    };
    let rho_flat: Vec<CoordMask> = if multicore() {
        rho_seeds
            .par_iter()
            .map(&gen_rho)
            .collect::<Result<Vec<_>>>()
    } else {
        rho_seeds.iter().map(&gen_rho).collect::<Result<Vec<_>>>()
    }
    .ok()?;
    // Reshape flat[h*total + j] -> rho_coords[h][j].
    let rho_coords: Vec<Vec<CoordMask>> = {
        let mut it = rho_flat.into_iter();
        (0..committee)
            .map(|_| it.by_ref().take(total).collect())
            .collect()
    };
    let rho_party_shares: Vec<_> = rho_coords
        .iter()
        .map(|c| rho_to_party_shares::<P>(c, committee))
        .collect();

    // Open B (sequential barrier: no RNG, per-coordinate in value).
    let b = open_b::<P>(&r0_shares, &rho_party_shares, threshold).ok()?;

    // (`what_hi` — the per-(committee member, coord) floor highs as plain `u64`, so the parallel
    // CEF closure captures only `Sync` data — was computed above with `what`, and is the SAME
    // high the E-decomp binding checked.)

    // CEF per coordinate, parallelized the same way. Each coordinate is a pure
    // function of its own child RNG plus the read-only `rho_coords` / `what` / `b`, and
    // `w1` is the mask-independent HighBits(A·y) regardless — so running on cores never
    // changes the output. Seeds are drawn sequentially, so the run is deterministic.
    let cef_seeds: Vec<[u8; 32]> = (0..total)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            s
        })
        .collect();
    let cef_coord = |j: usize| -> Result<(u64, SharedInt, SharedInt)> {
        let (k, c) = (j / N, j % N);
        let mut cr = ChaCha20Rng::from_seed(cef_seeds[j]);
        let rho_bits: Vec<SharedInt> = rho_coords.iter().map(|h| h[j].boolean.clone()).collect();
        let w1h_bits: Vec<SharedInt> = what_hi
            .iter()
            .map(|wh_hi| share_int(wh_hi[j], m_width, threshold, n, &mut cr))
            .collect();
        let out = cef_combine_coord(
            &rho_bits,
            &w1h_bits,
            b[k][c] as u64,
            alpha,
            q,
            gamma2,
            committee,
            threshold,
            n,
            &mut cr,
        )?;
        let w1_j: u64 = out
            .w1
            .iter()
            .enumerate()
            .map(|(i, bit)| (crate::boolean::bopen(&bit[..threshold]) as u64) << i)
            .sum();
        // also return the SHARED w1 bits, consumed on shares by the BCC_F test below (the plaintext
        // `w1_j` above is the documented reference deviation and is not used by the test).
        Ok((w1_j, out.x, out.w1))
    };
    let cef_results: Vec<(u64, SharedInt, SharedInt)> = if multicore() {
        (0..total)
            .into_par_iter()
            .map(&cef_coord)
            .collect::<Result<Vec<_>>>()
    } else {
        (0..total).map(&cef_coord).collect::<Result<Vec<_>>>()
    }
    .ok()?;
    let mut w1 = P::s2_zero();
    let mut x_bits: Vec<SharedInt> = Vec::with_capacity(total);
    let mut w1_bits: Vec<SharedInt> = Vec::with_capacity(total);
    for (j, (w1_j, x, w1s)) in cef_results.into_iter().enumerate() {
        let (k, c) = (j / N, j % N);
        w1.poly_mut(k).coeffs[c] = w1_j as u32;
        x_bits.push(x);
        w1_bits.push(w1s);
    }

    // BCC filter: the specified BCC_F on shares, open only the aggregate bit.
    if !bcc_pass(&x_bits, &w1_bits, gamma2, beta, threshold, n, rng).ok()? {
        return None;
    }

    // Commit to w1 (opened in Round 1).
    let mut w1_opening = [0u8; 32];
    rand::Rng::fill(rng, &mut w1_opening);
    let com_w1 = crate::w1_commit::commit_w1::<P>(&w1, &w1_opening);

    // The MPC-profile secret-shared `⟨w1⟩` with a
    // commitment-to-SHARES. The distributed offline phase must never reconstruct plaintext
    // `w1` (an adversary running preprocessing before `μ` would otherwise see it — the ROS /
    // commit-before-message setting), so deal `w1` degree-`(T-1)` over the signing quorum `S`
    // (Shamir evaluation points `1..=T`) and commit each party's row via `w1_sharing_commit`.
    // The convenience `w1` field above is exactly what these shares reconstruct to (see
    // [`MpcPreprocessedNonce::open_w1_from_shares`]); it is kept for the single-process fast
    // path and the KATs.
    //
    // All `⟨w1⟩` sharing randomness is drawn from a child RNG SEEDED by `com_w1` (itself a function of
    // `w1` and the fresh `w1_opening`), so the main `rng` stream — and thus every existing
    // nonce, signature, and KAT — is byte-identical to before this brick. In a real
    // deployment each party draws its own row opening from its local RNG.
    debug_assert_eq!(
        signing_set,
        &(1..=threshold as u32).collect::<Vec<PartyId>>()[..],
        "⟨w1⟩ VSS assumes the quorum occupies Shamir evaluation points 1..=T",
    );
    let mut w1_aux = ChaCha20Rng::from_seed(com_w1);
    let mut w1_share_seed = [0u8; 32];
    rand::Rng::fill(&mut w1_aux, &mut w1_share_seed);
    let w1_coeffs: Vec<[u32; N]> = (0..P::K).map(|k| w1.poly(k).coeffs).collect();
    let w1_party_shares = crate::dkg::share_coeffs(
        &w1_coeffs,
        threshold,
        threshold,
        ChaCha20Rng::from_seed(w1_share_seed),
    )
    .ok()?;
    let mut w1_shares: HashMap<PartyId, P::S2Vec> = HashMap::new();
    let mut w1_row_openings: HashMap<PartyId, [u8; 32]> = HashMap::new();
    let mut w1_row_coms: Vec<[u8; 32]> = Vec::with_capacity(w1_party_shares.len());
    for ps in &w1_party_shares {
        let mut sv = P::s2_zero();
        let mut row_bytes = Vec::with_capacity(P::K * N * 4);
        for k in 0..P::K {
            sv.poly_mut(k).coeffs = ps.polys[k];
            for c in 0..N {
                row_bytes.extend_from_slice(&ps.polys[k][c].to_le_bytes());
            }
        }
        let mut opening = [0u8; 32];
        rand::Rng::fill(&mut w1_aux, &mut opening);
        w1_row_coms.push(crate::w1_sharing_commit::commit_row(
            ps.party_id,
            &row_bytes,
            &opening,
        ));
        w1_shares.insert(ps.party_id, sv);
        w1_row_openings.insert(ps.party_id, opening);
    }
    let w1_sharing_com = crate::w1_sharing_commit::commit_w1_sharing(&w1_row_coms);

    // A·ŷ_i shares for the quorum (online signing), from the VERIFIED derived shares.
    let ay_shares: HashMap<PartyId, P::S2Vec> = y_shares
        .iter()
        .map(|(&pid, y_i)| (pid, P::mat_vec_mul(&a, y_i)))
        .collect();

    let _ = l_alpha;
    Some(MpcPreprocessedNonce {
        w1,
        com_w1,
        w1_opening,
        w1_shares,
        w1_row_openings,
        w1_sharing_com,
        r0: r0_plain,
        y_shares,
        ay_shares,
        signing_set: signing_set.to_vec(),
    })
}

/// Run `batch_size` attempts of the real preprocess; returns the BCC-passing nonces.
///
/// # Panics
/// If the committee is not supported by the library CEF path ([`check_library_params`]),
/// before any attempt is made.
pub fn batch_preprocess_mpc<P: MlDsaLevel>(
    coord: &MpcCoordinatorState<P>,
    signing_set: &[PartyId],
    batch_size: usize,
    rng: &mut ChaCha20Rng,
) -> Vec<MpcPreprocessedNonce<P>> {
    if let Err(e) = check_library_params::<P>(coord.threshold, coord.num_parties) {
        panic!("{e}");
    }
    (0..batch_size)
        .filter_map(|_| preprocess_one::<P>(coord, signing_set, rng))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keygen::dealer_free_keygen;
    use rand::SeedableRng;
    use talus_core::bcc::bcc_holds;
    use talus_core::level::{MlDsa44, MlDsaLevel};

    #[test]
    #[ignore = "measure the per-nonce distributed cost drivers (runs real preprocess)"]
    fn measure_distributed_comm_cost() {
        // Count the operations that drive the REAL distributed latency for ONE
        // BCC-passing nonce, then project the network cost. n = |C| parties.
        let n = 5u64;
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let st = loop {
            crate::commstats::reset();
            if preprocess_one::<MlDsa44>(&coord, &signing_set, &mut rng).is_some() {
                break crate::commstats::snapshot();
            }
        };
        // Message-size model (GF(2^8) share = 1 B, Z_q share = 4 B, broadcast to n):
        //   auth AND  = 2 one-bit openings × n bytes
        //   GRR band  = one re-sharing broadcast = n×n bytes
        //   VSS coeff = dealer sends n shares × 4 B ; coeff open = n × 4 B
        let bytes = st.auth_ands * 2 * n
            + st.grr_ands * n * n
            + st.vss_coeffs * n * 4
            + st.coeff_opens * n * 4;
        let mb = bytes as f64 / 1_048_576.0;
        println!("=== per-nonce distributed cost (ML-DSA-44, |C|=5) ===");
        println!("{st:?}");
        println!("projected comm/nonce ≈ {bytes} B ({mb:.2} MB)");
        println!(
            "  LAN 10 Gbps: transfer ≈ {:.1} ms",
            mb * 8.0 / 10_000.0 * 1000.0
        );
        println!(
            "  LAN  1 Gbps: transfer ≈ {:.1} ms",
            mb * 8.0 / 1_000.0 * 1000.0
        );
        assert!(st.auth_ands > 0 && st.vss_coeffs > 0);
    }

    // --- Committee binding wired into preprocess (fault injection at the real handoff) ---

    /// Find a pooled nonce whose plaintext BCC (on `Σ contributions`) PASSES, so a later
    /// `None` from `preprocess_one_with_nonce` is attributable to the binding / quorum-share connection
    /// connection and NOT to the BCC early-exit that precedes both. Mirrors the pipeline's
    /// own BCC computation (independent of `pooled.shares`).
    fn bcc_passing_pooled(
        coord: &MpcCoordinatorState<MlDsa44>,
        signing_set: &[PartyId],
        rng: &mut ChaCha20Rng,
    ) -> crate::nonce_gen::PooledNonce<MlDsa44> {
        let a = MlDsa44::expand_a(&coord.pk.rho);
        loop {
            let p = nonce_dkg::<MlDsa44>(coord.num_parties, signing_set, coord.threshold, rng);
            let mut y = MlDsa44::s1_zero();
            for h in 0..coord.num_parties {
                for li in 0..MlDsa44::L {
                    for c in 0..N {
                        let cur = y.poly(li).coeffs[c] as u64;
                        y.poly_mut(li).coeffs[c] = ((cur
                            + p.contributions[h].poly(li).coeffs[c] as u64)
                            % Q as u64) as u32;
                    }
                }
            }
            let w = MlDsa44::mat_vec_mul(&a, &y);
            let mut r0 = MlDsa44::s2_zero();
            for k in 0..MlDsa44::K {
                for c in 0..N {
                    let (_, r0v) = decompose(w.poly(k).coeffs[c], MlDsa44::GAMMA2);
                    r0.poly_mut(k).coeffs[c] = if r0v < 0 {
                        (r0v as i64 + Q as i64) as u32
                    } else {
                        r0v as u32
                    };
                }
            }
            if bcc_holds::<MlDsa44>(&r0) {
                return p;
            }
        }
    }

    #[test]
    fn binding_discards_a_tampered_candidate_before_pooling() {
        // A candidate whose committee sharing represents a DIFFERENT value than its
        // (honest, in-box) contribution. To prove the discard is the committee binding — not
        // the BCC early-exit that precedes it — we (i) select a candidate that PASSES the
        // plaintext BCC, (ii) assert the binding itself REJECTS it (`Ok(false)`), and only
        // then (iii) confirm `preprocess_one_with_nonce` returns `None`. A failing
        // candidate therefore never reaches the signable pool.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let mut pooled = bcc_passing_pooled(&coord, &signing_set, &mut rng);
        // Tamper member 0's committee sharing of coordinate (0,0); `contributions` stay
        // untouched, so the plaintext BCC (on `Σ contributions`) still passes.
        for j in 1..=coord.num_parties as u32 {
            let v = &mut pooled.contrib_shares[0]
                .get_mut(&j)
                .unwrap()
                .poly_mut(0)
                .coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32; // sharing now represents yhat+1
        }
        // (ii) The binding is the direct rejecter (range accepts the in-box raw value; the
        // equality check catches the value mismatch). It short-circuits at member 0, so
        // this call is fast.
        let mut rng_b = ChaCha20Rng::seed_from_u64(9);
        assert!(
            !verify_committee_binding::<MlDsa44>(
                &pooled,
                coord.num_parties,
                coord.threshold,
                &mut rng_b
            )
            .unwrap(),
            "the binding must reject a value-mismatched candidate"
        );
        // (iii) …so the pipeline discards it before decompose/CEF.
        let out = preprocess_one_with_nonce::<MlDsa44>(&coord, pooled, &signing_set, &mut rng);
        assert!(
            out.is_none(),
            "a value-mismatched candidate must be discarded, not pooled"
        );
    }

    #[test]
    fn preprocess_rejects_a_tampered_quorum_share() {
        // Gap 2: the committee sharing the binding CHECKS (`contrib_shares`) and the quorum
        // sharing signing USES (`pooled.shares`) must be tied at the handoff, not merely at
        // honest generation. Keep `contributions` and `contrib_shares` intact — so BCC
        // passes AND the binding passes (the honest-accept path is exercised by the ignored
        // `committee_binding_accepts_honest`) — and tamper ONLY a quorum share. The quorum-share
        // derived-vs-supplied check must then reject the candidate (`None`). The rejection
        // stage itself is observed directly by `p110b_rejects_inconsistent_quorum_share_directly`
        // (this end-to-end test only asserts the pipeline's `None`, not the stage). This is
        // the single-process reference's connection; the distributed C→S delivery protocol
        // remains an open obligation.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let mut pooled = bcc_passing_pooled(&coord, &signing_set, &mut rng);
        // Tamper ONLY a single quorum share; `contributions` + `contrib_shares` untouched.
        {
            let v = &mut pooled.shares.get_mut(&1).unwrap().poly_mut(0).coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32;
        }
        let out = preprocess_one_with_nonce::<MlDsa44>(&coord, pooled, &signing_set, &mut rng);
        assert!(
            out.is_none(),
            "a quorum share inconsistent with the verified committee sharing must be rejected"
        );
    }

    #[test]
    fn p110b_rejects_inconsistent_quorum_share_directly() {
        // Observable rejection STAGE (no crypto, no full preprocess): the quorum-share connection
        // itself returns `Some` on the honest sharing (equal to the dealt quorum shares) and
        // `None` on a tampered quorum share. This is what substantiates the discard — the
        // earlier end-to-end test only sees the pipeline's `None`; here we see the check fire.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let mut pooled =
            nonce_dkg::<MlDsa44>(coord.num_parties, &signing_set, coord.threshold, &mut rng);

        // Honest: derivation succeeds and reproduces the honestly-dealt quorum shares.
        let derived =
            derive_quorum_shares_if_consistent::<MlDsa44>(&pooled, &signing_set, coord.num_parties)
                .expect("honest committee sharings must derive consistent quorum shares");
        for &i in &signing_set {
            for li in 0..MlDsa44::L {
                assert_eq!(
                    derived[&i].poly(li).coeffs,
                    pooled.shares[&i].poly(li).coeffs,
                    "derived quorum share != honestly-dealt share at (i={i}, l={li})"
                );
            }
        }

        // Tamper ONE quorum-share coordinate → the check returns `None` at this stage.
        {
            let v = &mut pooled.shares.get_mut(&1).unwrap().poly_mut(0).coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32;
        }
        assert!(
            derive_quorum_shares_if_consistent::<MlDsa44>(&pooled, &signing_set, coord.num_parties)
                .is_none(),
            "the quorum-share connection must reject a quorum share inconsistent with the committee sharing"
        );
    }

    #[test]
    fn validate_pooled_structure_rejects_bad_shapes() {
        // Structural validation is pure (no crypto) and rejects every deficient/mismatched
        // shape with `Err`, so the preprocess entry can call it before any indexing/BCC.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let (n, t) = (coord.num_parties, coord.threshold);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let mk = || nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut ChaCha20Rng::seed_from_u64(2025));

        // Honest is accepted.
        assert!(validate_pooled_structure::<MlDsa44>(&mk(), &signing_set, n, t).is_ok());

        // Empty / short contributions.
        let mut p = mk();
        p.contributions.clear();
        assert!(validate_pooled_structure::<MlDsa44>(&p, &signing_set, n, t).is_err());

        // Short contrib_shares (one fewer contributor).
        let mut p = mk();
        p.contrib_shares.pop();
        assert!(validate_pooled_structure::<MlDsa44>(&p, &signing_set, n, t).is_err());

        // A member's share map missing a committee id.
        let mut p = mk();
        p.contrib_shares[0].remove(&2);
        assert!(validate_pooled_structure::<MlDsa44>(&p, &signing_set, n, t).is_err());

        // A missing quorum share.
        let mut p = mk();
        p.shares.remove(&1);
        assert!(validate_pooled_structure::<MlDsa44>(&p, &signing_set, n, t).is_err());

        // Quorum point OUTSIDE the committee {1..=|C|} (the documented derivation limit).
        let outside: Vec<PartyId> = vec![1, 2, (n as u32) + 1];
        assert!(validate_pooled_structure::<MlDsa44>(&mk(), &outside, n, t).is_err());

        // |signing_set| != threshold.
        assert!(validate_pooled_structure::<MlDsa44>(&mk(), &[1, 2], n, t).is_err());

        // pooled.quorum != signing_set (as sets).
        assert!(validate_pooled_structure::<MlDsa44>(&mk(), &[1, 2, 4], n, t).is_err());
    }

    #[test]
    fn preprocess_entry_rejects_deficient_container_without_panic() {
        // Point 1: a deficient container entering the REAL preprocess entry must be discarded
        // (`None`) at the structural gate — before the BCC reconstruction indexes
        // `contributions[h]` — NOT panic. (Previously an empty/short container panicked here.)
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];

        // Empty contributions — would panic at `pooled.contributions[0]` without the gate.
        let mut p =
            nonce_dkg::<MlDsa44>(coord.num_parties, &signing_set, coord.threshold, &mut rng);
        p.contributions.clear();
        assert!(
            preprocess_one_with_nonce::<MlDsa44>(&coord, p, &signing_set, &mut rng).is_none(),
            "empty contributions must be discarded at the entry, not panic"
        );

        // A committee sharing missing an id — would panic at `contrib_shares[h][&j]`.
        let mut p =
            nonce_dkg::<MlDsa44>(coord.num_parties, &signing_set, coord.threshold, &mut rng);
        p.contrib_shares[0].remove(&2);
        assert!(
            preprocess_one_with_nonce::<MlDsa44>(&coord, p, &signing_set, &mut rng).is_none(),
            "a missing committee id must be discarded at the entry, not panic"
        );
    }

    #[test]
    fn decomp_binding_rejects_consistent_but_wrong_decomposition() {
        // E-decomp binding: with the NONCE sharing (`contrib_shares`) and range check
        // UNCHANGED, replace a value the CEF USES with a CONSISTENT-BUT-WRONG one and confirm the
        // binding rejects it — before the CEF consumes `what_hi`/`r0_shares`. Direct on
        // `verify_decomp_binding` (fast); the honest full pipeline that runs this binding before
        // the CEF is exercised by `end_to_end_sign_ml_dsa_44`.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let (n, t) = (coord.num_parties, coord.threshold);
        let pooled = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        let a = MlDsa44::expand_a(&coord.pk.rho);
        let alpha = MlDsa44::ALPHA;
        let total = MlDsa44::K * N;
        // The EXACT CEF high input `what_hi[h][j] = ⌊(A·ŷ_h)_j / α⌋`.
        let honest_what_hi: Vec<Vec<u64>> = pooled
            .contributions
            .iter()
            .map(|y| {
                let w = MlDsa44::mat_vec_mul(&a, y);
                (0..total)
                    .map(|j| w.poly(j / N).coeffs[j % N] as u64 / alpha)
                    .collect()
            })
            .collect();
        // Deterministic honest decompose-step dealt shares (fixed seed → identical for each case).
        let honest_dealt = || {
            crate::decompose::decompose_and_deal::<MlDsa44>(
                &pooled.contributions,
                &a,
                n,
                t,
                &mut ChaCha20Rng::seed_from_u64(77),
            )
            .unwrap()
        };
        let mut chal = ChaCha20Rng::seed_from_u64(9);

        // (a) Honest → accept.
        assert!(
            verify_decomp_binding::<MlDsa44>(
                &honest_what_hi,
                &honest_dealt(),
                &pooled.contrib_shares,
                &a,
                n,
                t,
                2,
                &mut chal,
            )
            .unwrap(),
            "honest decomposition must pass the E-decomp binding"
        );

        // (b) Consistent-but-wrong LOW (the CEF-consumed r0): shift member 0's r0 SECRET by a
        // constant on EVERY committee share of coord (0,0) — still a valid degree-(T-1) sharing.
        let mut wrong_low = honest_dealt();
        for j in 1..=n as u32 {
            let v = &mut wrong_low[0]
                .r0_shares
                .get_mut(&j)
                .unwrap()
                .poly_mut(0)
                .coeffs[0];
            *v = ((*v as u64 + 1234) % Q as u64) as u32;
        }
        assert!(
            !verify_decomp_binding::<MlDsa44>(
                &honest_what_hi,
                &wrong_low,
                &pooled.contrib_shares,
                &a,
                n,
                t,
                2,
                &mut chal,
            )
            .unwrap(),
            "a consistent-but-wrong LOW (the CEF-consumed r0) must be rejected"
        );

        // (c) Consistent-but-wrong HIGH — change ONLY the CEF HIGH INPUT `what_hi` (the exact
        // value the CEF shares into the carry combination).
        let mut wrong_high = honest_what_hi.clone();
        wrong_high[0][0] = (wrong_high[0][0] + 1) % Q as u64;
        assert!(
            !verify_decomp_binding::<MlDsa44>(
                &wrong_high,
                &honest_dealt(),
                &pooled.contrib_shares,
                &a,
                n,
                t,
                2,
                &mut chal,
            )
            .unwrap(),
            "changing ONLY the CEF high input (what_hi) must be rejected"
        );

        // (d) INCONSISTENT share: tamper ONE committee point of r0 → the open aborts (Err).
        let mut inconsistent = honest_dealt();
        {
            let v = &mut inconsistent[0]
                .r0_shares
                .get_mut(&1)
                .unwrap()
                .poly_mut(0)
                .coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32;
        }
        assert!(
            verify_decomp_binding::<MlDsa44>(
                &honest_what_hi,
                &inconsistent,
                &pooled.contrib_shares,
                &a,
                n,
                t,
                2,
                &mut chal,
            )
            .is_err(),
            "an inconsistent committee share must abort (Err), not accept"
        );

        // Guard: rounds = 0 must be REJECTED (Err), never vacuously accepted.
        assert!(
            verify_decomp_binding::<MlDsa44>(
                &honest_what_hi,
                &honest_dealt(),
                &pooled.contrib_shares,
                &a,
                n,
                t,
                0,
                &mut chal,
            )
            .is_err(),
            "rounds = 0 must be rejected, not vacuously accepted"
        );
    }

    #[test]
    fn decomp_binding_boundary_equation_holds_but_not_a_legal_decomposition() {
        // BOUNDARY (documents the mod-q limit — NOT a case the linear check should reject):
        // modify BOTH the CEF high and the low so the equation still holds mod q —
        //   what_hi' = what_hi + 1 ,  r0' = r0 − α   ⇒   α·what_hi' + r0' = α·what_hi + r0 .
        // The residual stays 0, so the check PASSES. (what_hi+1, r0−α) is NOT a legal floor
        // decomposition (r0' leaves [0,α)); excluding it needs the integer-range / canonical /
        // mod-q-wraparound check (edaBit), which is NOT yet implemented. This test asserts the
        // check ACCEPTS — marking the current boundary — and MUST NOT be turned into a rejection.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let (n, t) = (coord.num_parties, coord.threshold);
        let pooled = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        let a = MlDsa44::expand_a(&coord.pk.rho);
        let alpha = MlDsa44::ALPHA;
        let total = MlDsa44::K * N;
        let mut what_hi: Vec<Vec<u64>> = pooled
            .contributions
            .iter()
            .map(|y| {
                let w = MlDsa44::mat_vec_mul(&a, y);
                (0..total)
                    .map(|j| w.poly(j / N).coeffs[j % N] as u64 / alpha)
                    .collect()
            })
            .collect();
        let mut dealt = crate::decompose::decompose_and_deal::<MlDsa44>(
            &pooled.contributions,
            &a,
            n,
            t,
            &mut ChaCha20Rng::seed_from_u64(77),
        )
        .unwrap();
        // what_hi' = what_hi + 1 at coord (0,0); r0' = r0 − α (constant shift on every share).
        what_hi[0][0] = (what_hi[0][0] + 1) % Q as u64;
        for j in 1..=n as u32 {
            let v = &mut dealt[0].r0_shares.get_mut(&j).unwrap().poly_mut(0).coeffs[0];
            *v = ((*v as u64 + (Q as u64 - alpha)) % Q as u64) as u32;
        }
        let mut chal = ChaCha20Rng::seed_from_u64(9);
        assert!(
            verify_decomp_binding::<MlDsa44>(
                &what_hi,
                &dealt,
                &pooled.contrib_shares,
                &a,
                n,
                t,
                6,
                &mut chal,
            )
            .unwrap(),
            "mod-q equation still holds (what_hi+1, r0−α) so the check ACCEPTS; the \
             range/canonical check (not yet implemented) is what would exclude it"
        );
    }

    #[test]
    fn decomp_binding_extreme_high_input_does_not_overflow() {
        // `what_hi` is a u64; on a faulty / out-of-range input `α·what_hi` must NOT overflow —
        // the check reduces the high mod q first. An extreme `what_hi` must be handled without
        // panic AND give the mod-q result (u64::MAX and u64::MAX % Q give the SAME verdict), not
        // a wrapped one. (The integer range of what_hi remains a separate open obligation.)
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let (n, t) = (coord.num_parties, coord.threshold);
        let pooled = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        let a = MlDsa44::expand_a(&coord.pk.rho);
        let alpha = MlDsa44::ALPHA;
        let total = MlDsa44::K * N;
        let mut what_hi: Vec<Vec<u64>> = pooled
            .contributions
            .iter()
            .map(|y| {
                let w = MlDsa44::mat_vec_mul(&a, y);
                (0..total)
                    .map(|j| w.poly(j / N).coeffs[j % N] as u64 / alpha)
                    .collect()
            })
            .collect();
        let dealt = crate::decompose::decompose_and_deal::<MlDsa44>(
            &pooled.contributions,
            &a,
            n,
            t,
            &mut ChaCha20Rng::seed_from_u64(77),
        )
        .unwrap();

        // Extreme high at coord (0,0): must not overflow. Feed u64::MAX, then u64::MAX % Q with
        // the SAME challenge stream — both must give the SAME verdict (the mod-q reduction, not a
        // wrapped product), and a wrong high must be rejected.
        what_hi[0][0] = u64::MAX;
        let verdict_max = verify_decomp_binding::<MlDsa44>(
            &what_hi,
            &dealt,
            &pooled.contrib_shares,
            &a,
            n,
            t,
            2,
            &mut ChaCha20Rng::seed_from_u64(9),
        )
        .unwrap();
        what_hi[0][0] = u64::MAX % (Q as u64);
        let verdict_reduced = verify_decomp_binding::<MlDsa44>(
            &what_hi,
            &dealt,
            &pooled.contrib_shares,
            &a,
            n,
            t,
            2,
            &mut ChaCha20Rng::seed_from_u64(9),
        )
        .unwrap();
        assert_eq!(
            verdict_max, verdict_reduced,
            "α·what_hi must reduce mod q: u64::MAX and u64::MAX % Q must give the SAME verdict"
        );
        assert!(
            !verdict_max,
            "an extreme (wrong) high must be rejected, not accepted"
        );
    }

    #[test]
    fn committee_binding_rejects_faults_at_the_handoff() {
        // Committee-level binding on a REAL pooled nonce (not the coordinate fn). Short
        // -circuits at member 0, so fast.
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let (n, t) = (coord.num_parties, coord.threshold);

        // (a) Range-legal contribution, but the committee sharing represents another value.
        let mut p1 = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        for j in 1..=n as u32 {
            let v = &mut p1.contrib_shares[0].get_mut(&j).unwrap().poly_mut(0).coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32;
        }
        assert!(
            !verify_committee_binding::<MlDsa44>(&p1, n, t, &mut rng).unwrap(),
            "a value-mismatched sharing must be rejected"
        );

        // (b) Inconsistent share: tamper ONE committee share → the open aborts (Err).
        let mut p2 = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        {
            let v = &mut p2.contrib_shares[0].get_mut(&1).unwrap().poly_mut(0).coeffs[0];
            *v = ((*v as u64 + 1) % Q as u64) as u32;
        }
        assert!(
            verify_committee_binding::<MlDsa44>(&p2, n, t, &mut rng).is_err(),
            "an inconsistent committee share must abort (Err), not accept"
        );

        // (c) Far-alias: an out-of-box value whose low l bits alias in-box. Range alone
        // would accept; the binding rejects. Set both the contribution and a consistent
        // sharing of it to the far-alias value.
        let mut p3 = nonce_dkg::<MlDsa44>(n, &signing_set, t, &mut rng);
        let bound = (MlDsa44::GAMMA1 / n as u32) as i64;
        let mut l = 0usize;
        while (1u64 << l) <= (2 * bound as u64) {
            l += 1;
        }
        let far = (((1i64 << l) - (bound - 1)).rem_euclid(Q as i64)) as u32; // shift = 2^l → sv aliases 0
        p3.contributions[0].poly_mut(0).coeffs[0] = far;
        let fs = crate::mpc::share_scalar(far, t, n, ChaCha20Rng::seed_from_u64(999)).unwrap();
        for (idx, j) in (1..=n as u32).enumerate() {
            p3.contrib_shares[0].get_mut(&j).unwrap().poly_mut(0).coeffs[0] = fs[idx].value;
        }
        assert!(
            !verify_committee_binding::<MlDsa44>(&p3, n, t, &mut rng).unwrap(),
            "a far-alias value must be rejected by the binding (range alone misses it)"
        );
    }

    #[test]
    #[ignore = "runs the range+binding edaBit/F_BitLTC over all L·N coords — seconds+; on demand"]
    fn committee_binding_accepts_honest() {
        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let pooled =
            nonce_dkg::<MlDsa44>(coord.num_parties, &signing_set, coord.threshold, &mut rng);
        assert!(
            verify_committee_binding::<MlDsa44>(
                &pooled,
                coord.num_parties,
                coord.threshold,
                &mut rng
            )
            .unwrap(),
            "an honest committee must pass the binding"
        );
    }

    #[test]
    #[ignore = "real MPC preprocess is minutes/nonce; run on demand"]
    fn real_preprocess_w1_is_highbits_and_bcc_holds() {
        // Correctness gate: the real pipeline's w1 == plaintext HighBits(A·y) and the
        // returned nonce passes the plaintext BCC.
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let nonce = loop {
            if let Some(nz) = preprocess_one::<MlDsa44>(&coord, &signing_set, &mut rng) {
                break nz;
            }
        };
        assert!(
            bcc_holds::<MlDsa44>(&nonce.r0),
            "returned nonce must pass BCC"
        );
        // w1 == HighBits(A·y): reconstruct the pooled nonce y from the quorum shares
        // and compare byte-for-byte against the plaintext reference.
        let y = crate::nonce_gen::reconstruct_nonce::<MlDsa44>(&crate::nonce_gen::PooledNonce::<
            MlDsa44,
        > {
            quorum: nonce.signing_set.clone(),
            shares: nonce.y_shares.clone(),
            contributions: vec![],
            contrib_shares: vec![],
        });
        let a = MlDsa44::expand_a(&coord.pk.rho);
        let w_true = MlDsa44::mat_vec_mul(&a, &y);
        for k in 0..MlDsa44::K {
            for c in 0..N {
                let hb = talus_core::mldsa::high_bits(w_true.poly(k).coeffs[c], MlDsa44::GAMMA2);
                assert_eq!(
                    nonce.w1.poly(k).coeffs[c],
                    hb,
                    "w1 != HighBits at ({k},{c})"
                );
            }
        }
    }

    /// Determinism under parallelism: the per-coordinate ρ-gen and CEF loops run on
    /// rayon, so this pins that two runs on the SAME seed are byte-identical regardless
    /// of core count / thread scheduling. Seeds are drawn sequentially from the main
    /// stream, so both the value (`w1`) and the stream-dependent commitments (`com_w1`,
    /// `w1_sharing_com`) must match. A regression here means the parallelization leaked
    /// a data race or an order-dependent RNG draw.
    #[test]
    #[ignore = "real MPC preprocess is minutes/nonce; run on demand"]
    fn parallel_preprocess_is_deterministic() {
        fn run() -> MpcPreprocessedNonce<MlDsa44> {
            let mut rng = ChaCha20Rng::seed_from_u64(777);
            let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
            let signing_set: Vec<PartyId> = vec![1, 2, 3];
            loop {
                if let Some(nz) = preprocess_one::<MlDsa44>(&coord, &signing_set, &mut rng) {
                    return nz;
                }
            }
        }
        let a = run();
        let b = run();
        for k in 0..MlDsa44::K {
            for c in 0..N {
                assert_eq!(
                    a.w1.poly(k).coeffs[c],
                    b.w1.poly(k).coeffs[c],
                    "w1 differs at ({k},{c}) — nondeterministic parallelism"
                );
            }
        }
        // com_w1 binds w1 || w1_opening, so an equal com_w1 also proves the main RNG
        // stream advanced deterministically across the parallel loops.
        assert_eq!(
            a.com_w1, b.com_w1,
            "com_w1 differs — main-stream nondeterminism"
        );
        assert_eq!(
            a.w1_sharing_com, b.w1_sharing_com,
            "⟨w1⟩ sharing commitment differs"
        );
    }

    /// The single-core and multi-core paths produce byte-identical output — same closures
    /// over the same sequentially-drawn seeds, only the iterator differs. Run in isolation:
    /// it flips the process-global `set_multicore` switch.
    #[test]
    #[ignore = "real MPC preprocess is minutes/nonce; run on demand, in isolation"]
    fn single_core_matches_multi_core() {
        fn run(multi: bool) -> MpcPreprocessedNonce<MlDsa44> {
            set_multicore(multi);
            let mut rng = ChaCha20Rng::seed_from_u64(777);
            let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
            let signing_set: Vec<PartyId> = vec![1, 2, 3];
            loop {
                if let Some(nz) = preprocess_one::<MlDsa44>(&coord, &signing_set, &mut rng) {
                    return nz;
                }
            }
        }
        let multi = run(true);
        let single = run(false);
        set_multicore(true); // restore the default for any later test in this process
        for k in 0..MlDsa44::K {
            for c in 0..N {
                assert_eq!(
                    multi.w1.poly(k).coeffs[c],
                    single.w1.poly(k).coeffs[c],
                    "w1 differs multi vs single at ({k},{c})"
                );
            }
        }
        assert_eq!(
            multi.com_w1, single.com_w1,
            "com_w1 differs multi vs single"
        );
        assert_eq!(
            multi.w1_sharing_com, single.w1_sharing_com,
            "sharing commitment differs"
        );
    }

    /// The secret-shared `⟨w1⟩` reconstructs to the plaintext `w1` byte-for-byte, and
    /// the commitment-to-shares CATCHES an equivocated row. This proves the MPC-profile
    /// no-plaintext-`w1` path (`open_w1_from_shares`) is faithful to the fast-path `w1`.
    #[test]
    #[ignore = "real MPC preprocess is minutes/nonce; run on demand"]
    fn real_preprocess_w1_sharing_reconstructs_and_binds() {
        let mut rng = ChaCha20Rng::seed_from_u64(2025);
        let (coord, _) = dealer_free_keygen::<MlDsa44>(3, 5, &mut rng);
        let signing_set: Vec<PartyId> = vec![1, 2, 3];
        let nonce = loop {
            if let Some(nz) = preprocess_one::<MlDsa44>(&coord, &signing_set, &mut rng) {
                break nz;
            }
        };

        // (1) `⟨w1⟩` is dealt to the whole quorum.
        assert_eq!(
            nonce.w1_shares.len(),
            3,
            "⟨w1⟩ must be dealt to all T=3 quorum parties"
        );
        assert_eq!(nonce.w1_row_openings.len(), 3, "one opening per quorum row");

        // (2) honest open reconstructs `w1` EXACTLY (byte-for-byte, every coefficient).
        let opened = nonce.open_w1_from_shares().expect("honest ⟨w1⟩ must open");
        for k in 0..MlDsa44::K {
            for c in 0..N {
                assert_eq!(
                    opened.poly(k).coeffs[c],
                    nonce.w1.poly(k).coeffs[c],
                    "⟨w1⟩ reconstruction != w1 at ({k},{c})",
                );
            }
        }

        // (3) an equivocated share-row is caught by the sharing commitment.
        let mut tampered = nonce.clone();
        let pid = *tampered.w1_shares.keys().min().expect("a quorum party");
        tampered.w1_shares.get_mut(&pid).unwrap().poly_mut(0).coeffs[0] ^= 1;
        assert!(
            tampered.open_w1_from_shares().is_err(),
            "equivocated ⟨w1⟩ row must be rejected by the sharing commitment",
        );
    }
}

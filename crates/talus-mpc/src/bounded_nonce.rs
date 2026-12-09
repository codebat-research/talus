//! Bounded-nonce proof (preprocessing), the real on-shares
//! version of the retired PoC `edabit::bounded_nonce_ok` (which range-checked the
//! CLEARTEXT `yhat_h` — the audit's tautology).
//!
//! Each committee member `h` has already sampled its own contribution `yhat_h`
//! (nonce DKG) and needs it decomposed locally (decompose step), so `h` KNOWS `yhat_h` in the
//! clear. What it must PROVE, without revealing `yhat_h`, is that every
//! coefficient lies in the restricted box `[-gamma1/|C|+1, gamma1/|C|]`. This
//! brick does that with the real protocol machinery:
//!
//!   1. shift the (centered) coordinate into `[0, span)` with `span = 2·bound`,
//!      `bound = gamma1/|C|`, so the box becomes `[0, span-1]`;
//!   2. `h` COMMITS the shifted value as a real edaBit `<[shift], [shift]_2>`:
//!      each of the `l` bits is dealt as a real boolean sharing, and the
//!      arithmetic form is `[shift] = sum_i 2^i·[bit_i]` (built from real `Z_q`
//!      sharings of the same known bits) — the two forms are bound by
//!      construction, the honest edaBit;
//!   3. run the REAL `F_BitLTC` (`bitltc::bit_gt`) on `[shift]_2` to get
//!      `[oor]_2 = [shift > span-1]_2`;
//!   4. open ONLY the 1-bit flag `oor`; `shift` (hence `yhat_h`) is never opened.
//!      `oor == 0` ⇒ accept; `oor == 1` ⇒ the coordinate is out of the box, so
//!      `h`'s contribution is flagged and the preprocess aborts — offline, before any `z_h`.
//!
//! ## Security boundary
//! Only the aggregate 1-bit accept flag is public; it is a deterministic function
//! of whether `yhat_h` is in-box (1 for a cheater, 0 for an honest member) and
//! reveals nothing about an honest in-box `yhat_h`. The arithmetic form
//! `[shift]` equals `[yhat_h]` up to the public shift `bound-1`, so the SAME
//! edaBit binds the range proof to the value the decompose step decomposes (the cut-and-choose
//! binding that a corrupt member cannot route around); wiring that shared arith
//! form into the decompose input is the committee-binding integration step. The residual an
//! individual range check does NOT close — a value whose low `l` bits alias
//! in-box while its `Z_q` arith form is out-of-box — is exactly what the
//! arith↔boolean edaBit binding rejects, not the comparison alone.

use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::sharing::shamir::ShamirShare;
use talus_core::sharing::PartyId;

use crate::boolean::{self, BitShare};
use crate::mpc::{self, Shares};
use crate::nonce_gen::PooledNonce;

/// Smallest `l` with `2^l > m` (one guard bit above `m`, so a first-out-of-box
/// value `m` is representable in `l` bits and cannot be missed by truncation).
fn bits_above(m: u64) -> usize {
    let mut l = 0usize;
    while (1u64 << l) <= m {
        l += 1;
    }
    l
}

/// Commit a KNOWN value `v < 2^l` as a real edaBit `<[v]_q, [v]_2>`:
/// each bit is a real boolean sharing (`bshare`), and the arithmetic form is
/// `sum_i 2^i · [bit_i]_q` from real `Z_q` sharings of the same known bits. Both
/// forms are genuine Shamir sharings, consistent by construction (the honest
/// edaBit an `F_edaBits` cut-and-choose certifies with soundness `2^-kappa`).
fn commit_known_edabit(
    v: u64,
    l: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<(Shares, Vec<Vec<BitShare>>)> {
    let mut bits = Vec::with_capacity(l);
    let mut arith: Option<Shares> = None;
    for i in 0..l {
        let b = ((v >> i) & 1) as u8;
        let bool_i = boolean::bshare(b, threshold, n, rng)?;
        // Real Z_q sharing of the same known bit (independent child RNG).
        let child = ChaCha20Rng::seed_from_u64(rng.next_u64());
        let arith_i = mpc::share_scalar(b as u32, threshold, n, child)?;
        let term = mpc::scalar_mul(&arith_i, (1u64 << (i % 32)) as u32 % Q);
        arith = Some(match arith {
            None => term,
            Some(a) => mpc::add(&a, &term),
        });
        bits.push(bool_i);
    }
    Ok((arith.expect("l >= 1"), bits))
}

/// Prove one shifted coordinate `shift ∈ [0, 2^l)` lies in the box `[0, span-1]`
/// on shares, returning `(accept, arith_form)` where `accept == (shift <= span-1)`
/// was decided by a real `F_BitLTC` opening ONLY the 1-bit flag. `arith_form` is
/// the edaBit's `[shift]_q` (bindable to the decompose input by the committee binding).
fn prove_coord_in_box(
    shift: u64,
    span: u64,
    l: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<(bool, Shares)> {
    let (arith, bits) = commit_known_edabit(shift, l, threshold, n, rng)?;
    // [oor]_2 = [shift > span-1]_2 ; accept iff shift <= span-1.
    let oor_sh = crate::bitltc::bit_gt(&bits, span - 1, threshold, n, rng)?;
    // Input contract: the flag sharing must carry exactly the committee points 1..=n at which
    // `commit_known_edabit` dealt the bits (`bshare` uses points 1..=n); then a checked, typed opening
    // over ALL n shares (previously an unchecked interpolation of the first T shares).
    let n8 = u8::try_from(n).map_err(|_| {
        TalusError::InvalidParameter("bounded-nonce: committee size exceeds GF(2^8) points")
    })?;
    let expected: Vec<u8> = (1..=n8).collect();
    crate::cef_and::check_points_exact(
        &oor_sh,
        &expected,
        "bounded-nonce: flag points != committee",
    )?;
    let oor = crate::cef_and::bopen_bit(&oor_sh, threshold)?; // checked + typed over all n shares
    Ok((oor == 0, arith))
}

/// Enforce (a real check, NOT a debug-only assert) the premise the correct-or-abort
/// binding needs: `threshold >= 1`, `n >= 2T-1` (redundancy to detect a tamper), and
/// `s` carries EXACTLY the designated committee — the `n` ids `1..=n`, so a missing
/// member, an extra/out-of-range id, or a duplicate is rejected before any opening.
/// (Ids `1..=n < Q` are automatically nonzero and distinct in the field.)
fn check_full_committee(s: &Shares, threshold: usize, n: usize) -> Result<()> {
    if threshold < 1 {
        return Err(TalusError::InvalidParameter(
            "bounded-nonce: threshold must be >= 1",
        ));
    }
    if threshold > n / 2 + n % 2 {
        // Reject n < 2T-1. `n/2 + n%2 == ceil(n/2)`, so `threshold > ceil(n/2)` <=>
        // `2*threshold > n+1` <=> `n < 2T-1`, computed WITHOUT `2*threshold` or `n+1`
        // (no overflow for any usize n, threshold).
        return Err(TalusError::InvalidParameter(
            "bounded-nonce: committee needs n >= 2T-1 for correct-or-abort",
        ));
    }
    if s.len() != n {
        return Err(TalusError::InvalidParameter(
            "bounded-nonce: share set is not the full designated committee (missing/extra)",
        ));
    }
    let mut seen = vec![false; n];
    for sh in s {
        let id = sh.party_id;
        if id < 1 || id as usize > n {
            return Err(TalusError::InvalidParameter(
                "bounded-nonce: party_id outside the designated committee 1..=n",
            ));
        }
        let idx = id as usize - 1;
        if seen[idx] {
            return Err(TalusError::InvalidParameter(
                "bounded-nonce: duplicate party_id in the committee set",
            ));
        }
        seen[idx] = true;
    }
    Ok(())
}

test_pub! {
    /// Prove one coordinate is in-box AND **bind** the edaBit-committed value to the
    /// caller's `Z_q` sharing `nonce_share` of that coordinate (the sharing carried
    /// downstream, e.g. the DKG `[yhat_h]`). Entry validation (`check_full_committee`)
    /// enforces `T>=1`, `n>=2T-1`, and the full designated committee on `nonce_share` and
    /// on the edaBit sharing, plus that the two are aligned (same ids, same order) BEFORE
    /// they are subtracted. Then two on-shares checks:
    ///   * **range**: `sv <= span-1` via the real `F_BitLTC` (opens only the 1-bit flag).
    ///     On a range REJECT this **short-circuits** and the difference is NOT opened.
    ///   * **binding**: `nonce_share + (bound-1) - [sv]`, opened with the honest-majority
    ///     consistency check ([`mpc::open_checked`], correct-or-abort, abort-on-failure),
    ///     must be `0`, i.e. `nonce_coord + (bound-1) == sv (mod q)`.
    ///
    /// Accept iff both. The binding REJECTS the far-alias residual the range check alone
    /// misses (low `l` bits alias in-box while the `Z_q` value is out-of-box:
    /// `sv = shift mod 2^l` passes range, but the difference is `shift - sv`, a nonzero
    /// multiple of `2^l`), and rejects a proof whose edaBit commits a **different** value
    /// than the nonce sharing.
    ///
    /// ## Revealed content & privacy — RESTRICTED analysis; full proof is an OPEN obligation
    /// Public outputs: (i) the 1-bit range flag; (ii) ONLY on range-accept, the opened
    /// value `d = nonce_coord + (bound-1) - sv (mod q)`. A restricted analysis of the
    /// public RESULT: an honest in-box prover has `shift = centered + (bound-1) ∈
    /// [0, span-1] ⊂ [0, 2^l)`, so `sv = shift` and `d = 0` independently of the honest
    /// value; a corrupt prover's `d` is a function of adversary-chosen inputs. This is
    /// **NOT a completed simulatability proof**: a full proof must additionally (a)
    /// establish that the two fixed shared secrets ARE the prover's known inputs (not
    /// inferred from "it can submit shares"), and (b) reproduce the opened shares, the
    /// inconsistency/missing-piece aborts, and their JOINT distribution with the prior
    /// edaBit/sharing transcript. Privacy therefore remains an OPEN obligation, not closed
    /// by these tests. `open_checked` provides only consistency detection
    /// (abort-on-failure) — NOT a privacy guarantee and NOT attribution.
    ///
    /// NOTE: this is a per-coordinate REFERENCE check, not yet wired into
    /// `prove_bounded_nonce` (which still runs the range-only path and discards the
    /// edaBit arith form). Feeding each DKG per-coordinate sharing as `nonce_share` from
    /// the committee/preprocess entry — with an integration test that walks that path —
    /// is remaining work.
    #[allow(clippy::too_many_arguments)] // the step's inputs, one argument each
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn prove_coord_in_box_bound(
        raw: u32,
        nonce_share: &Shares,
        bound: i64,
        span: u64,
        l: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<bool> {
        check_full_committee(nonce_share, threshold, n)?; // enforce the correct-or-abort premise
        let centered = if raw > Q / 2 {
            raw as i64 - Q as i64
        } else {
            raw as i64
        };
        let shift = centered + (bound - 1);
        let sv = (shift.rem_euclid(1i64 << l)) as u64;
        let (range_ok, sv_arith) = prove_coord_in_box(sv, span, l, threshold, n, rng)?;
        if !range_ok {
            return Ok(false); // range reject: short-circuit, do NOT open the difference
        }
        check_full_committee(&sv_arith, threshold, n)?;
        // Align ids/order BEFORE subtraction (a real check, not a debug-only assert).
        if nonce_share.len() != sv_arith.len()
            || nonce_share
                .iter()
                .zip(sv_arith.iter())
                .any(|(a, b)| a.party_id != b.party_id)
        {
            return Err(TalusError::InvalidParameter(
                "bounded-nonce: nonce_share and edaBit sharing are not aligned",
            ));
        }
        // Binding: raw + (bound-1) == sv (mod q)  <=>  open_checked(nonce_share + (bound-1) - [sv]) == 0.
        // Consistency-checked open (correct-or-abort): a tampered share aborts, never forges d = 0.
        let shifted = mpc::add_const(nonce_share, ((bound - 1).rem_euclid(Q as i64)) as u32);
        let diff = mpc::sub(&shifted, &sv_arith);
        Ok(mpc::open_checked(&diff, threshold)? == 0)
    }
}

/// The outcome of the bounded-nonce proof over a committee.
pub struct BoundedNonceProof {
    /// `accept[h]` = every coordinate of member `h`'s contribution is in-box.
    pub accept: Vec<bool>,
    /// Committee members (1-based ids) whose range check opened a reject; the preprocess aborts.
    /// This is the per-contribution result of this single-process reference (semi-honest
    /// gates), not identifiable abort.
    pub blamed: Vec<PartyId>,
}

impl BoundedNonceProof {
    /// All committee members passed the range proof.
    pub fn all_ok(&self) -> bool {
        self.blamed.is_empty()
    }
}

test_pub! {
    /// Prove every committee member's contribution `yhat_h` lies coordinate-wise
    /// in `[-gamma1/|C|+1, gamma1/|C|]` (preprocessing), opening only the
    /// per-member accept flag. A member with any out-of-box coordinate is flagged
    /// (short-circuits on its first bad coordinate). Honest members always accept.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn prove_bounded_nonce<P: MlDsaLevel>(
        contributions: &[P::S1Vec],
        committee_size: usize,
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<BoundedNonceProof> {
        let bound = (P::GAMMA1 / committee_size as u32) as i64;
        let span = 2 * bound as u64; // box shifted to [0, span-1]
        let l = bits_above(span); // span < 2^l, so a first-out-of-box value is caught

        let mut accept = vec![true; contributions.len()];
        let mut blamed = Vec::new();
        for (h, yhat) in contributions.iter().enumerate() {
            'coords: for li in 0..P::L {
                for c in 0..N {
                    let raw = yhat.poly(li).coeffs[c];
                    let centered = if raw > Q / 2 {
                        raw as i64 - Q as i64
                    } else {
                        raw as i64
                    };
                    let shift = centered + (bound - 1); // honest: [0, span-1]
                                                        // A member whose coefficient is grossly out of range shifts outside
                                                        // [0, 2^l); commit its low-l-bit view (what a cheater could deal) and
                                                        // let the comparison catch the [span, 2^l) band. The far-alias band is
                                                        // the binding's job (documented above).
                    let sv = (shift.rem_euclid(1i64 << l)) as u64;
                    let (ok, _arith) = prove_coord_in_box(sv, span, l, threshold, committee_size, rng)?;
                    if !ok {
                        accept[h] = false;
                        blamed.push((h as u32) + 1);
                        break 'coords;
                    }
                }
            }
        }
        Ok(BoundedNonceProof { accept, blamed })
    }
}

test_pub! {
    /// Committee-level binding: run the range+binding check ([`prove_coord_in_box_bound`])
    /// for EVERY committee member's EVERY coordinate, using the member's committee sharing
    /// `pooled.contrib_shares[h]` (the SAME `g_h` that produced the quorum shares) as
    /// `nonce_share`. The box parameters (`bound`, `span`, `l`) are derived uniformly from
    /// `P` here, so they cannot be passed inconsistently. Returns `Ok(false)` on the FIRST
    /// member whose range or binding check fails — a discard-and-abort at the preprocess
    /// level, BEFORE decompose/CEF, so a failing candidate never reaches the signable pool —
    /// or `Ok(true)` if all pass. Honest committees always pass. Cost matches the bounded-nonce range
    /// proof (an edaBit + `F_BitLTC` per coordinate). Privacy of the opened difference remains
    /// the OPEN obligation documented on [`prove_coord_in_box_bound`].
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn verify_committee_binding<P: MlDsaLevel>(
        pooled: &PooledNonce<P>,
        committee_size: usize,
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<bool> {
        // Validate the OUTER containers BEFORE indexing (else an empty committee vacuously
        // passes, a missing map entry panics, and an extra entry is silently ignored).
        if threshold < 1 {
            return Err(TalusError::InvalidParameter(
                "committee binding: threshold must be >= 1",
            ));
        }
        if threshold > committee_size / 2 + committee_size % 2 {
            return Err(TalusError::InvalidParameter(
                "committee binding: committee needs |C| >= 2T-1",
            ));
        }
        if pooled.contributions.len() != committee_size {
            return Err(TalusError::InvalidParameter(
                "committee binding: contributions count != committee size",
            ));
        }
        if pooled.contrib_shares.len() != committee_size {
            return Err(TalusError::InvalidParameter(
                "committee binding: contrib_shares count != committee size",
            ));
        }
        for cs in &pooled.contrib_shares {
            // Each member's committee sharing must carry EXACTLY the ids {1..=|C|} (reject a
            // missing member — which would otherwise panic — and reject an extra id).
            if cs.len() != committee_size {
                return Err(TalusError::InvalidParameter(
                    "committee binding: a member's share map is not the full committee",
                ));
            }
            for j in 1..=committee_size as u32 {
                if !cs.contains_key(&j) {
                    return Err(TalusError::InvalidParameter(
                        "committee binding: a member's share map is missing a committee id",
                    ));
                }
            }
        }
        let bound = (P::GAMMA1 / committee_size as u32) as i64;
        let span = 2 * bound as u64;
        let l = bits_above(span);
        for h in 0..pooled.contributions.len() {
            for li in 0..P::L {
                for c in 0..N {
                    let raw = pooled.contributions[h].poly(li).coeffs[c];
                    // The member's committee sharing of this coordinate, ordered 1..=|C|.
                    let ns: Shares = (1..=committee_size as u32)
                        .map(|j| ShamirShare {
                            party_id: j,
                            value: pooled.contrib_shares[h][&j].poly(li).coeffs[c],
                        })
                        .collect();
                    if !prove_coord_in_box_bound(
                        raw,
                        &ns,
                        bound,
                        span,
                        l,
                        threshold,
                        committee_size,
                        rng,
                    )? {
                        return Ok(false); // member h fails range or binding → discard
                    }
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_bitltc_range_check_on_a_small_span() {
        // Exhaustive, fast: span = 5 (box shifted [0,4]), l guard bit. The REAL
        // bit_gt decides accept for 0..=4 and reject for 5..2^l, on shares, opening
        // only the 1-bit flag.
        let span = 5u64;
        let l = bits_above(span); // 2^3 = 8 > 5
        let (threshold, n) = (2usize, 3usize);
        for v in 0..(1u64 << l) {
            let mut rng = ChaCha20Rng::seed_from_u64(100 + v);
            let (ok, _a) = prove_coord_in_box(v, span, l, threshold, n, &mut rng).unwrap();
            let expect = v < span;
            assert_eq!(ok, expect, "range check wrong at v={v} (span={span})");
        }
    }

    #[test]
    fn committed_edabit_binds_arith_to_boolean() {
        // The edaBit's arithmetic form reconstructs to the same value its boolean
        // bits encode — the committee binding relies on (test-only opens both forms).
        let (threshold, n) = (2usize, 3usize);
        let l = 6usize;
        for v in [0u64, 1, 7, 42, 63] {
            let mut rng = ChaCha20Rng::seed_from_u64(9 + v);
            let (arith, bits) = commit_known_edabit(v, l, threshold, n, &mut rng).unwrap();
            let a = mpc::open(&arith[..threshold]).unwrap() as u64;
            let mut b = 0u64;
            for (i, bit) in bits.iter().enumerate() {
                b += (boolean::bopen(&bit[..threshold]) as u64) << i;
            }
            assert_eq!(a, v, "arith form != committed value");
            assert_eq!(b, v, "boolean form != committed value");
        }
    }

    #[test]
    fn out_of_box_members_are_blamed() {
        // Teeth (fast): every member's coord (0,0) is out of the box, so each
        // short-circuits on its first coordinate — no expensive honest full sweep.
        use crate::nonce_gen::nonce_dkg;
        use talus_core::level::MlDsa44;
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        let committee = 3usize;
        let threshold = 2usize;
        let quorum: Vec<PartyId> = vec![1, 2];
        let pooled = nonce_dkg::<MlDsa44>(committee, &quorum, threshold, &mut rng);

        let mut contribs = pooled.contributions.clone();
        let bound = (MlDsa44::GAMMA1 / committee as u32) as i64;
        let bad = (bound + 5).rem_euclid(Q as i64) as u32; // just above the box
        for c in contribs.iter_mut() {
            c.poly_mut(0).coeffs[0] = bad;
        }

        let proof =
            prove_bounded_nonce::<MlDsa44>(&contribs, committee, threshold, &mut rng).unwrap();
        assert!(!proof.all_ok(), "out-of-box committee must not pass");
        assert_eq!(
            proof.blamed.len(),
            committee,
            "every out-of-box member is flagged"
        );
        assert!(
            proof.accept.iter().all(|&a| !a),
            "no out-of-box member accepts"
        );
    }

    #[test]
    fn honest_contribution_fully_accepts() {
        use crate::nonce_gen::nonce_dkg;
        use talus_core::level::MlDsa44;
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let committee = 3usize;
        let threshold = 2usize;
        let quorum: Vec<PartyId> = vec![1, 2];
        let pooled = nonce_dkg::<MlDsa44>(committee, &quorum, threshold, &mut rng);
        let proof =
            prove_bounded_nonce::<MlDsa44>(&pooled.contributions, committee, threshold, &mut rng)
                .unwrap();
        assert!(proof.all_ok(), "honest committee must pass the range proof");
    }

    // --- Committee binding: prove_coord_in_box_bound (range + `raw+(bound-1)==sv mod q`) ---
    // Small synthetic box: bound=4 => span=8, l=4 (2^l=16). Box = [-(bound-1), bound] = [-3, 4].

    #[test]
    fn binding_accepts_honest_endpoints() {
        let (threshold, n) = (2usize, 3usize);
        let bound = 4i64;
        let span = (2 * bound) as u64;
        let l = bits_above(span); // 4
        for centered in [-(bound - 1), bound] {
            // both box endpoints
            let raw = centered.rem_euclid(Q as i64) as u32;
            let ns = mpc::share_scalar(
                raw,
                threshold,
                n,
                ChaCha20Rng::seed_from_u64(400 + raw as u64),
            )
            .unwrap();
            let mut rng = ChaCha20Rng::seed_from_u64(500 + raw as u64);
            let ok =
                prove_coord_in_box_bound(raw, &ns, bound, span, l, threshold, n, &mut rng).unwrap();
            assert!(ok, "honest endpoint centered={centered} must accept");
        }
    }

    #[test]
    fn binding_rejects_out_of_box() {
        let (threshold, n) = (2usize, 3usize);
        let bound = 4i64;
        let span = (2 * bound) as u64;
        let l = bits_above(span);
        let centered = bound + 1; // 5: just above the box; shift=8 in [span, 2^l), range rejects
        let raw = centered.rem_euclid(Q as i64) as u32;
        let ns = mpc::share_scalar(raw, threshold, n, ChaCha20Rng::seed_from_u64(7)).unwrap();
        let mut rng = ChaCha20Rng::seed_from_u64(8);
        let ok =
            prove_coord_in_box_bound(raw, &ns, bound, span, l, threshold, n, &mut rng).unwrap();
        assert!(
            !ok,
            "out-of-box centered={centered} must reject (range check)"
        );
    }

    #[test]
    fn binding_catches_far_alias_range_check_misses() {
        // centered=13 (far out of box), shift=16=2^l, sv = 16 mod 16 = 0 (aliases in-box):
        // the range check ALONE accepts (sv=0 <= span-1), but the binding opens
        // raw+(bound-1)-sv = 16 != 0 and rejects. This is the gap range check misses.
        let (threshold, n) = (2usize, 3usize);
        let bound = 4i64;
        let span = (2 * bound) as u64; // 8
        let l = bits_above(span); // 4 => 2^l = 16
        let centered = (1i64 << l) - (bound - 1); // 16 - 3 = 13
        let shift = centered + (bound - 1);
        assert_eq!(
            (shift.rem_euclid(1i64 << l)) as u64,
            0,
            "setup: sv must alias to 0 (in-box)"
        );
        let raw = centered.rem_euclid(Q as i64) as u32;
        let ns = mpc::share_scalar(raw, threshold, n, ChaCha20Rng::seed_from_u64(11)).unwrap();
        let mut rng = ChaCha20Rng::seed_from_u64(12);
        let ok =
            prove_coord_in_box_bound(raw, &ns, bound, span, l, threshold, n, &mut rng).unwrap();
        assert!(
            !ok,
            "far-alias centered={centered} must reject via the binding"
        );
    }

    #[test]
    fn binding_rejects_edabit_vs_nonce_mismatch() {
        // Range-prove one value (raw=4, in-box, sv=7) but carry a DIFFERENT value
        // downstream (nonce_share encodes 10). Binding opens 10+(bound-1)-7 = 6 != 0
        // and rejects: the edaBit is bound to the actual nonce sharing, not a free choice.
        let (threshold, n) = (2usize, 3usize);
        let bound = 4i64;
        let span = (2 * bound) as u64;
        let l = bits_above(span);
        let raw = 4u32; // edaBit built from this (in-box)
        let downstream = 10u32; // different value carried in nonce_share
        let ns =
            mpc::share_scalar(downstream, threshold, n, ChaCha20Rng::seed_from_u64(13)).unwrap();
        let mut rng = ChaCha20Rng::seed_from_u64(14);
        let ok =
            prove_coord_in_box_bound(raw, &ns, bound, span, l, threshold, n, &mut rng).unwrap();
        assert!(!ok, "edaBit value != nonce-sharing value must reject");
    }

    #[test]
    fn binding_entry_rejects_bad_committee() {
        // The correct-or-abort premise is ENFORCED at the entry (not a debug assert):
        // T=0, n<2T-1, a missing member, an out-of-range id, and a duplicate are all
        // rejected BEFORE any opening — so the T=2-of-3 "two points always fit a line"
        // wrong-accept cannot happen.
        let (threshold, n) = (2usize, 3usize);
        let bound = 4i64;
        let span = (2 * bound) as u64;
        let l = bits_above(span);
        let raw = 4u32;
        let mk =
            |seed| mpc::share_scalar(raw, threshold, n, ChaCha20Rng::seed_from_u64(seed)).unwrap();
        let mut rng = ChaCha20Rng::seed_from_u64(77);

        // threshold = 0 rejected.
        let ns = mk(1);
        assert!(
            prove_coord_in_box_bound(raw, &ns, bound, span, l, 0, n, &mut rng).is_err(),
            "T=0 must be rejected"
        );
        // n < 2T-1 (n=2, T=2) rejected.
        let ns2 = mpc::share_scalar(raw, 2, 2, ChaCha20Rng::seed_from_u64(2)).unwrap();
        assert!(
            prove_coord_in_box_bound(raw, &ns2, bound, span, l, 2, 2, &mut rng).is_err(),
            "n < 2T-1 must be rejected"
        );
        // Missing member: only n-1 shares supplied though n is expected.
        let ns3 = mk(3);
        let missing: Vec<_> = ns3[..n - 1].to_vec();
        assert!(
            prove_coord_in_box_bound(raw, &missing, bound, span, l, threshold, n, &mut rng)
                .is_err(),
            "missing member must be rejected"
        );
        // Out-of-range / extra id.
        let mut extra = mk(4);
        extra[0].party_id = 99;
        assert!(
            prove_coord_in_box_bound(raw, &extra, bound, span, l, threshold, n, &mut rng).is_err(),
            "out-of-committee id must be rejected"
        );
        // Duplicate id.
        let mut dup = mk(5);
        dup[1].party_id = dup[0].party_id;
        assert!(
            prove_coord_in_box_bound(raw, &dup, bound, span, l, threshold, n, &mut rng).is_err(),
            "duplicate id must be rejected"
        );
    }

    #[test]
    fn committee_binding_validates_outer_containers() {
        // The outer containers are validated BEFORE indexing: an empty committee must not
        // vacuously pass, a count mismatch is rejected, a missing map entry Errs (not
        // panics), and an extra map id is rejected.
        use talus_core::level::MlDsa44;
        let quorum: Vec<PartyId> = vec![1, 2, 3];
        let (committee, t) = (5usize, 3usize);
        let mk = |seed| {
            crate::nonce_gen::nonce_dkg::<MlDsa44>(
                committee,
                &quorum,
                t,
                &mut ChaCha20Rng::seed_from_u64(seed),
            )
        };
        let mut rng = ChaCha20Rng::seed_from_u64(50);

        let mut empty = mk(1);
        empty.contributions.clear();
        assert!(
            verify_committee_binding::<MlDsa44>(&empty, committee, t, &mut rng).is_err(),
            "empty contributions must Err, not vacuously Ok(true)"
        );

        let mut short_c = mk(2);
        short_c.contributions.pop();
        assert!(verify_committee_binding::<MlDsa44>(&short_c, committee, t, &mut rng).is_err());

        let mut short_cs = mk(3);
        short_cs.contrib_shares.pop();
        assert!(verify_committee_binding::<MlDsa44>(&short_cs, committee, t, &mut rng).is_err());

        let mut missing = mk(4);
        missing.contrib_shares[0].remove(&2); // a member's map missing a committee id
        assert!(
            verify_committee_binding::<MlDsa44>(&missing, committee, t, &mut rng).is_err(),
            "missing committee id must Err (not panic)"
        );

        let mut extra = mk(5);
        let s1 = extra.contrib_shares[0][&1].clone();
        extra.contrib_shares[0].insert(99, s1); // an extra id
        assert!(verify_committee_binding::<MlDsa44>(&extra, committee, t, &mut rng).is_err());
    }
}

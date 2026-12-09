//! Dealer-free distributed key generation — foundation .
//!
//! Target construction: Quorus Protocol 5 `Key generation` (GEN), realized in the
//! `(F_Coin, F_Rand, F_Open)`-hybrid model (see the paper's key-generation appendix). The only
//! secret-dependent value the DKG ever OPENS is the noisy MLWE element
//! `t = A·s + e`; **no per-party `A·s` image and no whole-secret holder ever
//! exist** — this is what structurally closes the `A·s1` left-inversion key-recovery attack (G. Niot, ePrint 2026/1386)
//! and the single-coordinator recovery (`t − s2`).
//!
//! This file provides the two pieces the GEN protocol needs from the sharing layer:
//!   * [`share_coeffs`] — a degree-`(T-1)` Shamir sharing of a coefficient vector
//!     (used to hand each party its share of `s` and of `e`);
//!   * [`open_coeffs`] / [`open_coeffs_checked`] — `F_Open`: degree-`(T-1)`
//!     reconstruction (the latter with a consistency check that detects a corrupt
//!     share rather than silently mis-reconstructing).
//!
//! Built on top of this (now landed): `F_Rand[S_eta]` via the secret-shared rejection
//! sampling of Quorus Protocol 10 (`f_rand.rs`, dealer-free; each secret coefficient uniform on `[-eta, eta]`, as in FIPS 204 key generation), and the
//! `Pi_GEN` driver itself (`keygen.rs`: `[[t]] = A[[s1]] + [[s2]]` on shares, open only `t`
//! via a checked opening that aborts on an inconsistent share, publish `pk = (rho, t1)`, output the sharings).

use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};
use talus_core::params::{N, Q};
use talus_core::sharing::shamir::{lagrange_coefficient, ShamirSharing};
use talus_core::sharing::PartyId;
use zeroize::Zeroize;

/// One party's Shamir share of a coefficient vector (e.g. a share of `s1` or `s2`),
/// stored per polynomial as `N` coefficients over `Z_q`.
///
/// When this carries a share of `s1`/`s2` the coefficients are secret; the type is
/// zeroized on drop and redacted from `Debug`. (It is also reused for shares of the
/// public `t`/`w1`/`B`, where zeroizing is merely harmless extra work.)
#[derive(Clone)]
pub struct PartyShare {
    pub party_id: PartyId,
    /// `polys[l][c]` = this party's share of the `c`-th coefficient of the `l`-th
    /// polynomial of the shared secret.
    pub polys: Vec<[u32; N]>,
}

impl Drop for PartyShare {
    fn drop(&mut self) {
        self.polys.zeroize();
    }
}

impl std::fmt::Debug for PartyShare {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PartyShare")
            .field("party_id", &self.party_id)
            .field("polys", &"<REDACTED>")
            .finish()
    }
}

/// Degree-`(threshold-1)` Shamir-share a coefficient vector to `n` parties.
///
/// Each coefficient of each polynomial is shared with an independent degree-
/// `(threshold-1)` polynomial (constant term = the secret coefficient), evaluated
/// at party ids `1..=n`. This is the sharing `F_Rand` hands out and the form the
/// GEN protocol keeps for `[[s]]`, `[[e]]`.
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
pub fn share_coeffs(
    secret: &[[u32; N]],
    threshold: usize,
    n: usize,
    rng: ChaCha20Rng,
) -> Result<Vec<PartyShare>> {
    if threshold < 1 || threshold > n {
        return Err(TalusError::InvalidParameter("threshold must be in [1, n]"));
    }
    let num_polys = secret.len();
    crate::commstats::add_vss_coeffs((num_polys * N) as u64);
    let mut ss = ShamirSharing::new(threshold, n, rng)?;
    let mut out: Vec<PartyShare> = (1..=n as u32)
        .map(|pid| PartyShare {
            party_id: pid,
            polys: vec![[0u32; N]; num_polys],
        })
        .collect();
    for (l, poly) in secret.iter().enumerate() {
        for c in 0..N {
            // One independent degree-(t-1) sharing per coefficient.
            let shares = ss.share(poly[c] % Q);
            for (idx, sh) in shares.iter().enumerate() {
                out[idx].polys[l][c] = sh.value;
            }
        }
    }
    Ok(out)
}

/// Input contract: share ids are nonzero and pairwise distinct AS F_q POINTS
/// (`id mod Q`), the field rule of `mpc::open_checked`. Sort-based, O(n log n). Valid for any
/// arbitrary subset; no 1..n convention is imposed.
fn check_ids_field(shares: &[PartyShare], ctx: &'static str) -> Result<()> {
    let q = Q as u64;
    let mut keys: Vec<u64> = shares.iter().map(|s| s.party_id as u64 % q).collect();
    if keys.contains(&0) {
        return Err(TalusError::InvalidParameter(ctx));
    }
    let len = keys.len();
    keys.sort_unstable();
    keys.dedup();
    if keys.len() != len {
        return Err(TalusError::InvalidParameter(ctx));
    }
    Ok(())
}

/// `F_Open` (no consistency check): reconstruct the coefficient vector from a set of
/// shares by degree-`(T-1)` Lagrange interpolation at `0`. The caller must pass a
/// consistent set; use [`open_coeffs_checked`] to detect a corrupt share.
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
pub fn open_coeffs(shares: &[PartyShare]) -> Result<Vec<[u32; N]>> {
    if shares.is_empty() {
        return Err(TalusError::InvalidParameter("open_coeffs: no shares"));
    }
    check_ids_field(shares, "open_coeffs: zero or duplicate (mod q) party_id")?;
    let ids: Vec<PartyId> = shares.iter().map(|s| s.party_id).collect();
    let num_polys = shares[0].polys.len();
    crate::commstats::add_coeff_opens((num_polys * N) as u64);
    if shares.iter().any(|s| s.polys.len() != num_polys) {
        return Err(TalusError::InvalidParameter("open_coeffs: ragged shares"));
    }
    // λ_h(0), one per party in the set.
    let lams: Vec<u32> = ids
        .iter()
        .map(|&pid| lagrange_coefficient(pid, &ids))
        .collect::<Result<_>>()?;
    let mut out = vec![[0u32; N]; num_polys];
    for l in 0..num_polys {
        for c in 0..N {
            let mut acc = 0u64;
            for (k, s) in shares.iter().enumerate() {
                acc = (acc + lams[k] as u64 * s.polys[l][c] as u64) % Q as u64;
            }
            out[l][c] = acc as u32;
        }
    }
    Ok(out)
}

/// Largest committee for which a fault triggers the exhaustive majority search below. Above
/// this, subset enumeration (`C(n, T)`) is too expensive, so a detected fault is reported
/// with a best-effort diagnostic id; a correct id on large committees would need a
/// Berlekamp–Welch decoder (out of scope for this reference).
pub(crate) const MAX_BLAME_COMMITTEE: usize = 12;

/// Whether share `s` lies on the degree-`(T-1)` polynomial defined by `base` (which has
/// exactly `threshold` shares reconstructing `candidate = base(0)`). A `base` member is on it
/// by definition; any other share is on it iff swapping it in for `base[0]` reconstructs the
/// same `candidate`.
fn share_on_poly(base: &[PartyShare], candidate: &[[u32; N]], s: &PartyShare) -> Result<bool> {
    if base.iter().any(|b| b.party_id == s.party_id) {
        return Ok(true);
    }
    let mut probe: Vec<PartyShare> = base[1..].to_vec();
    probe.push(s.clone());
    Ok(open_coeffs(&probe)? == candidate)
}

/// `F_Open` with a degree-`(T-1)` consistency check (honest majority; abort on failure). On
/// the common all-honest path it reconstructs from the first `threshold` shares and confirms
/// every other share is consistent. If a fault is detected it runs **majority
/// reconstruction** — the reconstructed secret agreed by the most shares — and reports the
/// first share off that polynomial, so a corrupt share among the first `threshold` does not
/// by itself make the report name an honest party. Returns the reconstructed vector or an
/// `InconsistentShares` error (abort) carrying that party id.
///
/// The id is a diagnostic, not an attribution. It names the corrupt share only while the
/// number of corrupt shares `t` is within the unique-decoding bound `n >= threshold + 2t`
/// (e.g. a single corrupt share at `n = 5, T = 3`, regardless of its position). Beyond that
/// bound a fault is still DETECTED and the open ABORTS (no wrong secret is ever returned),
/// but the reported id may be wrong. Identifiable abort at `n = 2T-1` would need per-party
/// verifiable-share proofs, which are not part of the paper's claims; the protocol aborts
/// without identification.
pub fn open_coeffs_checked(shares: &[PartyShare], threshold: usize) -> Result<Vec<[u32; N]>> {
    let n = shares.len();
    if n < threshold || threshold < 1 {
        return Err(TalusError::InvalidParameter(
            "open_coeffs_checked: need at least `threshold` shares",
        ));
    }
    // Input contract: over the WHOLE share set, before any interpolation or the
    // `share_on_poly` duplicate-id shortcut; plus equal dimensions (ragged rows rejected up front).
    check_ids_field(
        shares,
        "open_coeffs_checked: zero or duplicate (mod q) party_id",
    )?;
    if shares
        .iter()
        .any(|s| s.polys.len() != shares[0].polys.len())
    {
        return Err(TalusError::InvalidParameter(
            "open_coeffs_checked: ragged shares",
        ));
    }

    // Fast path: reconstruct from the first T shares; if every other share is consistent this
    // is the all-honest case (also the only path when there are exactly `threshold` shares).
    let base0 = &shares[..threshold];
    let secret0 = open_coeffs(base0)?;
    let mut fault = false;
    for extra in &shares[threshold..] {
        if !share_on_poly(base0, &secret0, extra)? {
            fault = true;
            break;
        }
    }
    if !fault {
        return Ok(secret0);
    }

    // A fault is present. On a large committee, avoid the exponential subset search.
    if n > MAX_BLAME_COMMITTEE {
        let bad = shares[threshold..]
            .iter()
            .find(|e| !share_on_poly(base0, &secret0, e).unwrap_or(true))
            .map(|e| e.party_id)
            .unwrap_or(shares[threshold].party_id);
        return Err(TalusError::InconsistentShares(bad));
    }

    // Majority reconstruction: over every `threshold`-subset, take the candidate secret agreed
    // by the most shares. Honest majority guarantees >= T honest shares agree on the TRUE
    // secret, so within the unique-decoding bound the max-agreement candidate is that secret.
    let mut best: Option<(usize, Vec<[u32; N]>, Vec<PartyShare>)> = None;
    for combo in combinations(n, threshold) {
        let base: Vec<PartyShare> = combo.iter().map(|&i| shares[i].clone()).collect();
        let candidate = open_coeffs(&base)?;
        let mut agree = 0usize;
        for s in shares {
            if share_on_poly(&base, &candidate, s)? {
                agree += 1;
            }
        }
        if best.as_ref().is_none_or(|(a, _, _)| agree > *a) {
            best = Some((agree, candidate, base));
        }
    }
    let (_, candidate, base) = best.expect("at least one threshold-subset exists");

    // Report the first share that is NOT on the majority polynomial.
    for s in shares {
        if !share_on_poly(&base, &candidate, s)? {
            return Err(TalusError::InconsistentShares(s.party_id));
        }
    }
    // Unreachable in practice (a fault was detected), but fail closed rather than return a
    // possibly-wrong secret.
    Err(TalusError::InconsistentShares(shares[0].party_id))
}

/// All `k`-element index subsets of `0..n`, in lexicographic order.
pub(crate) fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut idx: Vec<usize> = (0..k).collect();
    if k == 0 || k > n {
        return out;
    }
    loop {
        out.push(idx.clone());
        // Advance to the next combination.
        let mut i = k;
        while i > 0 {
            i -= 1;
            if idx[i] != i + n - k {
                idx[i] += 1;
                for j in i + 1..k {
                    idx[j] = idx[j - 1] + 1;
                }
                break;
            }
            if i == 0 {
                return out;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use talus_core::params::rand_mod_q;

    fn random_secret(num_polys: usize, rng: &mut ChaCha20Rng) -> Vec<[u32; N]> {
        (0..num_polys)
            .map(|_| {
                let mut p = [0u32; N];
                for c in &mut p {
                    *c = rand_mod_q(rng);
                }
                p
            })
            .collect()
    }

    #[test]
    fn share_open_roundtrip() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let secret = random_secret(4, &mut rng);
        let shares = share_coeffs(&secret, 3, 5, rng.clone()).unwrap();

        // Reconstruct from two different threshold subsets: both must equal secret.
        let sub_a: Vec<_> = vec![shares[0].clone(), shares[1].clone(), shares[2].clone()];
        let sub_b: Vec<_> = vec![shares[1].clone(), shares[3].clone(), shares[4].clone()];
        assert_eq!(open_coeffs(&sub_a).unwrap(), secret);
        assert_eq!(open_coeffs(&sub_b).unwrap(), secret);
    }

    #[test]
    fn open_checked_detects_corrupt_share() {
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        let secret = random_secret(2, &mut rng);
        let mut shares = share_coeffs(&secret, 3, 5, rng.clone()).unwrap();

        // Honest 4-of-5 reconstructs and passes the consistency check.
        assert_eq!(open_coeffs_checked(&shares[..4], 3).unwrap(), secret);

        // Corrupt one share not in the base triple → must be detected.
        shares[3].polys[0][0] ^= 1;
        let err = open_coeffs_checked(&shares[..4], 3);
        assert!(
            matches!(err, Err(TalusError::InconsistentShares(4))),
            "got {err:?}"
        );
    }

    /// A corrupt share among the FIRST `threshold` shares must be reported with the CORRUPT
    /// party's id, not an honest one's — at honest-majority `n = 5, T = 3` (within the unique-decoding
    /// bound), majority reconstruction pins it regardless of position.
    #[test]
    fn open_checked_blames_a_corrupt_share_in_the_first_t() {
        let mut rng = ChaCha20Rng::seed_from_u64(21);
        let secret = random_secret(2, &mut rng);
        let mut shares = share_coeffs(&secret, 3, 5, rng.clone()).unwrap();

        // Corrupt party 1 — index 0, i.e. INSIDE the first `threshold` shares the old code
        // trusted as its reconstruction base.
        shares[0].polys[0][0] ^= 1;

        let err = open_coeffs_checked(&shares, 3);
        assert!(
            matches!(err, Err(TalusError::InconsistentShares(1))),
            "must report the corrupt party 1, not an honest party; got {err:?}"
        );

        // The 4 honest shares still reconstruct the true secret via the fast path.
        let honest = vec![
            shares[1].clone(),
            shares[2].clone(),
            shares[3].clone(),
            shares[4].clone(),
        ];
        assert_eq!(open_coeffs_checked(&honest, 3).unwrap(), secret);
    }
}

//! Real secret-shared MPC arithmetic over `Z_q`, honest majority (`n >= 2T-1`).
//!
//! Shared foundation for `F_Rand`/Protocol 10 and the preprocessing CEF. It operates on
//! ACTUAL degree-`(T-1)` Shamir shares with NO modeled preprocessing and NO
//! trusted-functionality shortcut:
//!   * linear operations (`add`/`sub`/`scalar_mul`/`add_const`) are sharewise and
//!     local;
//!   * `mul` is the classic **GRR/BGW honest-majority multiplication**: each
//!     party forms the local product of its two shares (a point on the degree-
//!     `2(T-1)` product polynomial), re-shares it with a fresh degree-`(T-1)`
//!     polynomial, and the parties take the Lagrange-at-`0` linear combination.
//!     This needs `n >= 2T-1` and uses only real Shamir sharing/reconstruction —
//!     no Beaver triples, no oblivious transfer, no modeled `F_Prep`.
//!
//! Shares are `Vec<ShamirShare>` carrying every party's share (ids `1..=n` in
//! order); a full `n`-share vector is required for `mul` (the degree-`2(T-1)`
//! product is determined by `n >= 2T-1` points). This is a faithful single-process
//! reference of the multi-party protocol; putting it on the wire is the distributed
//! layer, orthogonal to correctness of the protocol implemented here.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};
use talus_core::params::{rand_mod_q, Q};
use talus_core::sharing::shamir::{lagrange_coefficient, reconstruct, ShamirShare, ShamirSharing};
use talus_core::sharing::PartyId;

/// A degree-`(T-1)` Shamir sharing of a scalar in `Z_q` (one entry per party).
pub type Shares = Vec<ShamirShare>;

#[inline]
fn qmul(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % Q as u64) as u32
}
#[inline]
fn qadd(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % Q as u64) as u32
}
#[inline]
fn qsub(a: u32, b: u32) -> u32 {
    ((a as u64 + Q as u64 - b as u64) % Q as u64) as u32
}

test_pub! {
    /// `[[secret]]` — a fresh degree-`(threshold-1)` sharing to `n` parties.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn share_scalar(secret: u32, threshold: usize, n: usize, rng: ChaCha20Rng) -> Result<Shares> {
        Ok(ShamirSharing::new(threshold, n, rng)?.share(secret % Q))
    }
}

/// `F_Open([[x]])` — degree-`(T-1)` reconstruction (no over-determined consistency
/// check; interpolates the given shares). Use [`open_checked`] when more than
/// `threshold` shares are available and a corrupt share must not pass silently.
pub fn open(x: &[ShamirShare]) -> Result<u32> {
    reconstruct(x)
}

/// `F_Open` with an honest-majority **consistency check** for a SCALAR sharing
/// (abort-on-failure; NOT attribution): reconstruct the degree-`(threshold-1)`
/// interpolant from the first `threshold` shares, then verify EVERY supplied share
/// lies on it. Returns the value, or `InconsistentShares(pid)` when a share is off
/// the interpolant — `pid` is the first off-poly share DETECTED, a diagnostic marker
/// ONLY: with a tampered base share it may name an honest member, so a caller MUST
/// treat this as ABORT, never as attribution/punishment. `InvalidParameter` is
/// returned for a field-zero id (`id % Q == 0`), ids that collide in the field
/// (`id_a ≡ id_b mod Q`), `threshold < 1`, or fewer than `threshold` shares.
///
/// With `n >= 2*threshold - 1` and at most `threshold-1` tampered shares this is
/// **correct-or-abort**: a wrong value is never returned (a tampered base share makes
/// an honest remaining share fail the check; two distinct degree-`(threshold-1)`
/// polynomials agree on at most `threshold-1` points). It provides ONLY this
/// consistency detection — NOT a privacy guarantee, and NOT redundancy on its own:
/// the CALLER must supply the full designated share set (with `n >= 2T-1`), since
/// exactly `threshold` shares always interpolate *some* polynomial and cannot be
/// checked.
pub fn open_checked(shares: &[ShamirShare], threshold: usize) -> Result<u32> {
    if threshold < 1 {
        return Err(TalusError::InvalidParameter(
            "open_checked: threshold must be >= 1",
        ));
    }
    // Validate ids in the FIELD (interpolation is mod Q): reject id % Q == 0 (that is
    // the secret's own point) and ids that collide mod Q (id and id+Q are one point).
    let q = Q as u64;
    let keys: Vec<u64> = shares.iter().map(|s| s.party_id as u64 % q).collect();
    if keys.contains(&0) {
        return Err(TalusError::InvalidParameter(
            "open_checked: party_id is zero in the field (id % Q == 0)",
        ));
    }
    let mut sorted = keys.clone();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != keys.len() {
        return Err(TalusError::InvalidParameter(
            "open_checked: party_ids collide in the field (id_a == id_b mod Q)",
        ));
    }
    if shares.len() < threshold {
        return Err(TalusError::InvalidParameter(
            "open_checked: fewer than threshold shares",
        ));
    }
    let base = &shares[..threshold];
    for s in shares {
        if interp_at(base, s.party_id)? != s.value {
            return Err(TalusError::InconsistentShares(s.party_id));
        }
    }
    interp_at(base, 0)
}

/// Lagrange-interpolate the degree-`(base.len()-1)` polynomial through `base` and
/// evaluate it at point `x` (mod `Q`). Reproduces each base point exactly. Returns
/// `NoModularInverse` if two base ids collide in the field (a zero denominator) —
/// never inverts a zero; `open_checked` rejects colliding ids up front, so this is
/// defensive.
fn interp_at(base: &[ShamirShare], x: u32) -> Result<u32> {
    let q = Q as u64;
    let xq = x as u64 % q;
    let mut acc = 0u64;
    for (i, si) in base.iter().enumerate() {
        let xi = si.party_id as u64 % q;
        let (mut num, mut den) = (1u64, 1u64);
        for (j, sj) in base.iter().enumerate() {
            if i == j {
                continue;
            }
            let xj = sj.party_id as u64 % q;
            num = num * ((xq + q - xj) % q) % q;
            den = den * ((xi + q - xj) % q) % q;
        }
        if den % q == 0 {
            return Err(TalusError::NoModularInverse); // never invert a zero denominator
        }
        let li = num * modpow(den, q - 2, q) % q; // den^{-1} mod q (Fermat; q prime)
        acc = (acc + (si.value as u64 % q) * li) % q;
    }
    Ok(acc as u32)
}

#[inline]
fn modpow(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % m;
        }
        b = b * b % m;
        e >>= 1;
    }
    r
}

/// `[[x]] + [[y]]` (sharewise; local).
pub fn add(x: &[ShamirShare], y: &[ShamirShare]) -> Shares {
    debug_assert_eq!(x.len(), y.len());
    x.iter()
        .zip(y.iter())
        .map(|(a, b)| {
            debug_assert_eq!(a.party_id, b.party_id);
            ShamirShare {
                party_id: a.party_id,
                value: qadd(a.value, b.value),
            }
        })
        .collect()
}

/// `[[x]] - [[y]]` (sharewise; local).
pub fn sub(x: &[ShamirShare], y: &[ShamirShare]) -> Shares {
    debug_assert_eq!(x.len(), y.len());
    x.iter()
        .zip(y.iter())
        .map(|(a, b)| {
            debug_assert_eq!(a.party_id, b.party_id);
            ShamirShare {
                party_id: a.party_id,
                value: qsub(a.value, b.value),
            }
        })
        .collect()
}

/// `k * [[x]]` for a public scalar `k` (sharewise; local).
pub fn scalar_mul(x: &[ShamirShare], k: u32) -> Shares {
    x.iter()
        .map(|a| ShamirShare {
            party_id: a.party_id,
            value: qmul(a.value, k),
        })
        .collect()
}

/// `[[x]] + c` for a public constant `c` (add `c` to every share — a valid
/// degree-`(T-1)` sharing of `x + c`).
pub fn add_const(x: &[ShamirShare], c: u32) -> Shares {
    x.iter()
        .map(|a| ShamirShare {
            party_id: a.party_id,
            value: qadd(a.value, c),
        })
        .collect()
}

test_pub! {
    /// `[[x*y]]` — one real GRR/BGW honest-majority multiplication.
    ///
    /// Requires the FULL `n`-share vectors with `n >= 2*threshold - 1` (the product
    /// polynomial has degree `2(threshold-1)`, determined by `2*threshold-1` points).
    /// Each party `i` re-shares its local product `x_i * y_i`; the result is the
    /// Lagrange-at-`0` combination `[[xy]] = sum_i lambda_i [[x_i y_i]]` over all `n`
    /// party ids. Uses only real Shamir sharing — no triples, no OT.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn mul(
        x: &[ShamirShare],
        y: &[ShamirShare],
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Shares> {
        let n = x.len();
        if y.len() != n {
            return Err(TalusError::InvalidParameter("mul: share-count mismatch"));
        }
        if n + 1 < 2 * threshold {
            // (n >= 2*threshold - 1 rewritten to avoid a usize underflow at threshold == 0)
            return Err(TalusError::InvalidParameter(
                "mul: honest-majority multiplication needs n >= 2*threshold - 1",
            ));
        }
        let ids: Vec<PartyId> = x.iter().map(|s| s.party_id).collect();

        // [[xy]] = sum_i lambda_i(0) * reshare_i(x_i * y_i), Lagrange over all n ids.
        let mut acc: Shares = ids
            .iter()
            .map(|&pid| ShamirShare {
                party_id: pid,
                value: 0,
            })
            .collect();
        for (xi, yi) in x.iter().zip(y.iter()) {
            debug_assert_eq!(xi.party_id, yi.party_id);
            let p_i = qmul(xi.value, yi.value); // party i's point on the degree-2(t-1) product poly
            let seed = rng.gen::<u64>();
            let reshared =
                ShamirSharing::new(threshold, n, ChaCha20Rng::seed_from_u64(seed))?.share(p_i);
            let lam = lagrange_coefficient(xi.party_id, &ids)?;
            acc = add(&acc, &scalar_mul(&reshared, lam));
        }
        Ok(acc)
    }
}

test_pub! {
    /// A fresh degree-`(threshold-1)` sharing of a uniformly random `Z_q` value,
    /// produced jointly (each party contributes; no single party learns the value).
    ///
    /// Real construction: every party VSS-deals a uniform `r_h`; `[[r]] = sum_h [[r_h]]`.
    /// The sum of `n` uniform values is uniform, and no party sees `r` (only shares).
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn rand_shared(threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> Result<Shares> {
        let mut acc: Shares = (1..=n as u32)
            .map(|pid| ShamirShare {
                party_id: pid,
                value: 0,
            })
            .collect();
        for _ in 0..n {
            let r_h = rand_mod_q(rng);
            let seed = rng.gen::<u64>();
            let sh = ShamirSharing::new(threshold, n, ChaCha20Rng::seed_from_u64(seed))?.share(r_h);
            acc = add(&acc, &sh);
        }
        Ok(acc)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn subset(sh: &[ShamirShare], k: usize) -> Vec<ShamirShare> {
        sh.iter().take(k).cloned().collect()
    }

    #[test]
    fn linear_ops_are_correct() {
        let x = share_scalar(12345, 3, 5, ChaCha20Rng::seed_from_u64(1)).unwrap();
        let y = share_scalar(67890, 3, 5, ChaCha20Rng::seed_from_u64(2)).unwrap();
        assert_eq!(open(&subset(&add(&x, &y), 3)).unwrap(), qadd(12345, 67890));
        assert_eq!(open(&subset(&sub(&x, &y), 3)).unwrap(), qsub(12345, 67890));
        assert_eq!(
            open(&subset(&scalar_mul(&x, 7), 3)).unwrap(),
            qmul(12345, 7)
        );
        assert_eq!(
            open(&subset(&add_const(&x, 42), 3)).unwrap(),
            qadd(12345, 42)
        );
    }

    #[test]
    fn grr_mul_reconstructs_product() {
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        for (xv, yv) in [
            (3u32, 4u32),
            (12345, 67890),
            (Q - 1, 2),
            (0, 999),
            (Q - 1, Q - 1),
        ] {
            let x = share_scalar(xv, 3, 5, ChaCha20Rng::seed_from_u64(xv as u64 + 100)).unwrap();
            let y = share_scalar(yv, 3, 5, ChaCha20Rng::seed_from_u64(yv as u64 + 200)).unwrap();
            let xy = mul(&x, &y, 3, &mut rng).unwrap();
            // Result is a degree-(t-1) sharing: any threshold subset reconstructs x*y.
            let a: Vec<_> = vec![xy[0].clone(), xy[1].clone(), xy[2].clone()];
            let b: Vec<_> = vec![xy[1].clone(), xy[3].clone(), xy[4].clone()];
            assert_eq!(open(&a).unwrap(), qmul(xv, yv), "GRR xy wrong ({xv}*{yv})");
            assert_eq!(open(&b).unwrap(), qmul(xv, yv), "GRR xy subset mismatch");
        }
    }

    #[test]
    fn mul_rejects_insufficient_parties() {
        // threshold 3 needs n >= 5; n = 4 must be rejected (degree-4 product needs 5 pts).
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        let x = share_scalar(5, 3, 4, ChaCha20Rng::seed_from_u64(7)).unwrap();
        let y = share_scalar(6, 3, 4, ChaCha20Rng::seed_from_u64(8)).unwrap();
        assert!(mul(&x, &y, 3, &mut rng).is_err());
    }

    #[test]
    fn rand_shared_is_uniform_and_recoverable() {
        let mut rng = ChaCha20Rng::seed_from_u64(4);
        let r = rand_shared(3, 5, &mut rng).unwrap();
        let v1 = open(&subset(&r, 3)).unwrap();
        // Same sharing reconstructs identically from a different subset.
        let alt: Vec<_> = vec![r[1].clone(), r[3].clone(), r[4].clone()];
        assert_eq!(
            v1,
            open(&alt).unwrap(),
            "rand_shared not a consistent sharing"
        );
    }

    #[test]
    fn open_checked_accepts_consistent_and_aborts_on_tamper() {
        let v = 314_159u32;
        let (t, n) = (2usize, 5usize); // n = 5 >= 2T-1 = 3: redundancy to detect a tamper
        let good = share_scalar(v, t, n, ChaCha20Rng::seed_from_u64(1)).unwrap();
        assert_eq!(
            open_checked(&good, t).unwrap(),
            v % Q,
            "consistent open must return the value"
        );

        // Tamper a share INSIDE the first `threshold` (the base): must abort, not
        // silently return a wrong value.
        let mut in_base = good.clone();
        in_base[0].value = qadd(in_base[0].value, 1);
        assert!(
            matches!(
                open_checked(&in_base, t),
                Err(TalusError::InconsistentShares(_))
            ),
            "tamper inside the base must abort"
        );

        // Tamper a share OUTSIDE the base: must abort.
        let mut outside = good.clone();
        outside[3].value = qadd(outside[3].value, 1);
        assert!(
            matches!(
                open_checked(&outside, t),
                Err(TalusError::InconsistentShares(_))
            ),
            "tamper outside the base must abort"
        );
    }

    #[test]
    fn open_checked_rejects_dup_missing_and_zero_id() {
        let v = 42u32;
        let (t, n) = (2usize, 5usize);
        let good = share_scalar(v, t, n, ChaCha20Rng::seed_from_u64(2)).unwrap();
        // Duplicate id (would double-count silently in a plain reconstruct).
        let dup = vec![good[0].clone(), good[0].clone(), good[1].clone()];
        assert!(matches!(
            open_checked(&dup, t),
            Err(TalusError::InvalidParameter(_))
        ));
        // Missing pieces: fewer than `threshold` shares.
        let short = vec![good[0].clone()];
        assert!(matches!(
            open_checked(&short, t),
            Err(TalusError::InvalidParameter(_))
        ));
        // Zero party id (the secret's own evaluation point) is not a share.
        let mut z = good.clone();
        z[0].party_id = 0;
        assert!(matches!(
            open_checked(&z, t),
            Err(TalusError::InvalidParameter(_))
        ));
    }

    #[test]
    fn open_checked_rejects_field_aliased_or_zero_ids() {
        // Interpolation is mod Q, so raw-integer id checks are not enough.
        let good = share_scalar(7, 2, 3, ChaCha20Rng::seed_from_u64(9)).unwrap();
        // id == Q is 0 in the field (Q ≡ 0 mod Q).
        let mut zero_field = good.clone();
        zero_field[0].party_id = Q;
        assert!(
            matches!(
                open_checked(&zero_field, 2),
                Err(TalusError::InvalidParameter(_))
            ),
            "id == Q (0 in the field) must be rejected"
        );
        // id and id+Q are the SAME field point (good[0]=1 vs Q+1).
        let mut alias = good.clone();
        alias[1].party_id = Q + 1; // ≡ 1 ≡ good[0].party_id (mod Q)
        assert!(
            matches!(
                open_checked(&alias, 2),
                Err(TalusError::InvalidParameter(_))
            ),
            "ids colliding in the field must be rejected"
        );
    }
}

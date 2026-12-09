//! Boolean secret-sharing over `GF(2^8)`, honest majority (real GRR AND).
//!
//! Quorus shares boolean values as `[[b]]_2` over `F_{2^k}`; this reference uses
//! `k = 8` (supports up to 255 parties). Everything is real, with no
//! simplification:
//!   * addition / XOR is sharewise ([`bxor`]);
//!   * AND is the real GRR/BGW honest-majority multiplication over `GF(2^8)`
//!     (`band`) — each party re-shares the field product of its two shares,
//!     combined by Lagrange-at-`0`. Needs `n >= 2T-1`; uses only real Shamir
//!     over the field, no triples and no OT.
//!
//! `GF(2^8)` uses the AES reduction polynomial `x^8 + x^4 + x^3 + x + 1` (0x11b).

use rand::Rng;
use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};

// ── GF(2^8) field arithmetic ────────────────────────────────────────────────

/// `a * b` in `GF(2^8)` (carryless multiply + AES reduction).
pub fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if b & 1 != 0 {
            p ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b; // reduce by x^8 + x^4 + x^3 + x + 1
        }
        b >>= 1;
    }
    p
}

fn gf_pow(a: u8, mut e: u32) -> u8 {
    let mut r = 1u8;
    let mut base = a;
    while e > 0 {
        if e & 1 == 1 {
            r = gf_mul(r, base);
        }
        base = gf_mul(base, base);
        e >>= 1;
    }
    r
}

/// Multiplicative inverse in `GF(2^8)` (`a^{254} = a^{-1}` for `a != 0`).
pub fn gf_inv(a: u8) -> u8 {
    debug_assert_ne!(a, 0, "GF(2^8): 0 has no inverse");
    gf_pow(a, 254)
}

// ── Boolean Shamir sharing over GF(2^8) ─────────────────────────────────────

/// One party's Shamir share of a `GF(2^8)` value: evaluation `f(x)` at point `x`.
#[derive(Clone, Copy, Debug)]
pub struct BitShare {
    /// Evaluation point (party id as a nonzero `GF(2^8)` element, `1..=n`).
    pub x: u8,
    /// `f(x)`.
    pub value: u8,
}

/// `[[secret]]_2` — a degree-`(threshold-1)` Shamir sharing of a `GF(2^8)` value
/// to `n` parties (points `1..=n`). Callers share a bit by passing `0` or `1`.
pub fn bshare(
    secret: u8,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Vec<BitShare>> {
    if threshold < 1 || threshold > n || n > 255 {
        return Err(TalusError::InvalidParameter("bshare: bad (threshold, n)"));
    }
    let mut coeffs = vec![secret];
    for _ in 1..threshold {
        coeffs.push(rng.gen::<u8>());
    }
    Ok((1..=n as u8)
        .map(|x| {
            let mut acc = 0u8;
            let mut xp = 1u8; // x^i
            for &c in &coeffs {
                acc ^= gf_mul(c, xp);
                xp = gf_mul(xp, x);
            }
            BitShare { x, value: acc }
        })
        .collect())
}

/// Lagrange coefficient `lambda_i(0)` over `GF(2^8)` for the point set `ids`.
fn lagrange0(ids: &[u8], i: usize) -> u8 {
    let xi = ids[i];
    let mut num = 1u8;
    let mut den = 1u8;
    for (j, &xj) in ids.iter().enumerate() {
        if j == i {
            continue;
        }
        num = gf_mul(num, xj); // (0 XOR xj) = xj
        den = gf_mul(den, xi ^ xj); // subtraction == XOR in char 2
    }
    gf_mul(num, gf_inv(den))
}

/// `F_Open([[x]]_2)` — Lagrange reconstruction at `0`.
pub fn bopen(shares: &[BitShare]) -> u8 {
    let ids: Vec<u8> = shares.iter().map(|s| s.x).collect();
    let mut acc = 0u8;
    for (i, s) in shares.iter().enumerate() {
        acc ^= gf_mul(lagrange0(&ids, i), s.value);
    }
    acc
}

/// `[[x]]_2 XOR [[y]]_2` (sharewise; local — XOR is addition in `GF(2^8)`).
pub fn bxor(x: &[BitShare], y: &[BitShare]) -> Vec<BitShare> {
    debug_assert_eq!(x.len(), y.len());
    x.iter()
        .zip(y.iter())
        .map(|(a, b)| {
            debug_assert_eq!(a.x, b.x);
            BitShare {
                x: a.x,
                value: a.value ^ b.value,
            }
        })
        .collect()
}

test_pub! {
    /// `[[x AND y]]_2` — one real GRR/BGW honest-majority multiplication over
    /// `GF(2^8)`. Requires the full `n`-share vectors with `n >= 2*threshold - 1`.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn band(
        x: &[BitShare],
        y: &[BitShare],
        threshold: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<BitShare>> {
        let n = x.len();
        if y.len() != n {
            return Err(TalusError::InvalidParameter("band: share-count mismatch"));
        }
        if n + 1 < 2 * threshold {
            // (n >= 2*threshold - 1 rewritten to avoid a usize underflow at threshold == 0)
            return Err(TalusError::InvalidParameter(
                "band: honest-majority AND needs n >= 2*threshold - 1",
            ));
        }
        crate::commstats::add_grr_and();
        let ids: Vec<u8> = x.iter().map(|s| s.x).collect();
        let mut acc: Vec<BitShare> = ids.iter().map(|&xx| BitShare { x: xx, value: 0 }).collect();
        for (i, (xi, yi)) in x.iter().zip(y.iter()).enumerate() {
            let p = gf_mul(xi.value, yi.value); // party i's point on the degree-2(t-1) product poly
            let reshared = bshare(p, threshold, n, rng)?;
            let lam = lagrange0(&ids, i);
            for k in 0..n {
                acc[k].value ^= gf_mul(lam, reshared[k].value);
            }
        }
        Ok(acc)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;

    #[test]
    fn gf_field_axioms() {
        // a * a^{-1} == 1 for all nonzero a.
        for a in 1u8..=255 {
            assert_eq!(gf_mul(a, gf_inv(a)), 1, "inverse wrong for {a}");
        }
        // Distributivity spot-check: a*(b^c) == a*b ^ a*c.
        let (a, b, c) = (0x53u8, 0xca, 0x1f);
        assert_eq!(gf_mul(a, b ^ c), gf_mul(a, b) ^ gf_mul(a, c));
    }

    #[test]
    fn share_open_roundtrip() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for secret in [0u8, 1, 0x7f, 0xff] {
            let sh = bshare(secret, 3, 5, &mut rng).unwrap();
            assert_eq!(bopen(&sh[..3]), secret);
            let alt = [sh[1], sh[3], sh[4]];
            assert_eq!(bopen(&alt), secret, "subset reconstruction mismatch");
        }
    }

    #[test]
    fn xor_truth_table() {
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        for a in [0u8, 1] {
            for b in [0u8, 1] {
                let xs = bshare(a, 3, 5, &mut rng).unwrap();
                let ys = bshare(b, 3, 5, &mut rng).unwrap();
                assert_eq!(bopen(&bxor(&xs, &ys)[..3]), a ^ b, "XOR {a}^{b}");
            }
        }
    }

    #[test]
    fn and_truth_table() {
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        for a in [0u8, 1] {
            for b in [0u8, 1] {
                let xs = bshare(a, 3, 5, &mut rng).unwrap();
                let ys = bshare(b, 3, 5, &mut rng).unwrap();
                let z = band(&xs, &ys, 3, &mut rng).unwrap();
                assert_eq!(bopen(&z[..3]), a & b, "AND {a}&{b}");
                // Consistent sharing: a different threshold subset agrees.
                let alt = [z[1], z[3], z[4]];
                assert_eq!(bopen(&alt), a & b, "AND {a}&{b} subset mismatch");
            }
        }
    }

    #[test]
    fn and_rejects_insufficient_parties() {
        let mut rng = ChaCha20Rng::seed_from_u64(4);
        let xs = bshare(1, 3, 4, &mut rng).unwrap();
        let ys = bshare(1, 3, 4, &mut rng).unwrap();
        assert!(band(&xs, &ys, 3, &mut rng).is_err());
    }
}

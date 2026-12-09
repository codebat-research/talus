//! Authenticated Beaver AND over `GF(2^8)` boolean shares, the gate the CEF carry-save tree is built from. This is the ONE place the
//! paper mandates gate-level authentication: the AND runs on a Beaver triple, and both
//! mask-openings use a consistency check (abort) `F_Open`.
//!
//! ## The gate
//! A Beaver triple `([a],[b],[c=a∧b])` (degree-`(T-1)` boolean sharings) lets two
//! shared bits be ANDed with only linear work plus two 1-bit openings:
//!   `d = x⊕a`, `e = y⊕b` are opened; then, since `x=a⊕d`, `y=b⊕e`,
//!   `x∧y = (a⊕d)(b⊕e) = c ⊕ e·[a] ⊕ d·[b] ⊕ d·e`  (over `GF(2)`),
//! which is linear in the shares once `d, e` are public. No further multiplication.
//!
//! ## Authentication (error-detecting)
//! `d` and `e` are opened with [`bopen_checked`]: a wrong opening share from a minority makes
//! the consistency check fail and the gate aborts. The reported party id is a diagnostic, not
//! an attribution. This catches tampered openings only, plus non-bit inputs (the typed opening
//! rejects them). It does not catch wrong bit-valued input sharings, wrong output shares that
//! are never opened with a check, or an incorrect triple. In this single-process reference the
//! triple is dealt in-process by [`gen_and_triple`] (a trusted-dealer stand-in). The networked
//! harness generates and verifies triples between the parties instead.

use rand_chacha::ChaCha20Rng;
use talus_core::error::{Result, TalusError};

use crate::boolean::{self, bshare, BitShare};

/// A Beaver AND triple `([a],[b],[c])` with `c = a∧b`, degree-`(T-1)` boolean
/// sharings. Uniform `a,b`; consumed once per AND.
pub struct BeaverAndTriple {
    pub a: Vec<BitShare>,
    pub b: Vec<BitShare>,
    pub c: Vec<BitShare>,
}

/// Generate one Beaver AND triple by an in-process dealer (a trusted-dealer stand-in).
/// `a, b` uniform bits, `c = a∧b`, each dealt degree-`(T-1)`.
pub fn gen_and_triple(
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<BeaverAndTriple> {
    use rand::Rng;
    let av = rng.gen::<u8>() & 1;
    let bv = rng.gen::<u8>() & 1;
    let cv = av & bv;
    Ok(BeaverAndTriple {
        a: bshare(av, threshold, n, rng)?,
        b: bshare(bv, threshold, n, rng)?,
        c: bshare(cv, threshold, n, rng)?,
    })
}

/// Whether boolean share `s` lies on the degree-`(T-1)` polynomial defined by `base` (which
/// reconstructs `candidate`). A `base` member is on it by definition; otherwise swap `s` in
/// for `base[0]` and re-check the reconstruction.
fn bit_share_on_poly(base: &[BitShare], candidate: u8, s: &BitShare) -> bool {
    if base.iter().any(|b| b.x == s.x) {
        return true;
    }
    let mut probe = Vec::with_capacity(base.len());
    probe.push(*s);
    probe.extend_from_slice(&base[1..]);
    boolean::bopen(&probe) == candidate
}

/// `F_Open` a boolean-shared bit with a degree-`(T-1)` consistency check (abort) (honest
/// majority). Fast-paths the all-honest case; on a detected fault it runs **majority
/// reconstruction** (the bit agreed by the most `threshold`-subsets is the true one) and reports
/// a share off that polynomial as a diagnostic id (not an attribution) — so a corrupt share among the first `threshold` no longer frames an honest
/// party. Same unique-decoding bound (`n >= threshold + 2t`) and abort-on-detection guarantee
/// as `dkg::open_coeffs_checked`. Requires `shares.len() >= threshold`.
pub fn bopen_checked(shares: &[BitShare], threshold: usize) -> Result<u8> {
    let n = shares.len();
    if threshold < 1 || n < threshold {
        return Err(TalusError::InvalidParameter(
            "bopen_checked: need at least `threshold` shares",
        ));
    }
    // Input contract: points must be nonzero and pairwise distinct BEFORE any interpolation.
    // Valid for ANY nonzero subset (no 1..n convention here); rejects duplicate-point records that
    // otherwise make release arithmetic use gf_inv(0) = 0.
    check_points_distinct_nonzero(
        shares.iter().map(|s| s.x),
        "bopen_checked: zero or duplicate evaluation point",
    )?;

    // Fast path: reconstruct from the first T and check the rest agree.
    let base0 = &shares[..threshold];
    let secret0 = boolean::bopen(base0);
    let mut fault = false;
    for extra in &shares[threshold..] {
        if !bit_share_on_poly(base0, secret0, extra) {
            fault = true;
            break;
        }
    }
    if !fault {
        return Ok(secret0);
    }

    // Large committee: skip the exponential subset search, report a best-effort id.
    if n > crate::dkg::MAX_BLAME_COMMITTEE {
        let bad = shares[threshold..]
            .iter()
            .find(|e| !bit_share_on_poly(base0, secret0, e))
            .map(|e| e.x as u32)
            .unwrap_or(shares[threshold].x as u32);
        return Err(TalusError::InconsistentShares(bad));
    }

    // Majority reconstruction over all threshold-subsets.
    let mut best: Option<(usize, u8, Vec<BitShare>)> = None;
    for combo in crate::dkg::combinations(n, threshold) {
        let base: Vec<BitShare> = combo.iter().map(|&i| shares[i]).collect();
        let candidate = boolean::bopen(&base);
        let agree = shares
            .iter()
            .filter(|s| bit_share_on_poly(&base, candidate, s))
            .count();
        if best.as_ref().is_none_or(|(a, _, _)| agree > *a) {
            best = Some((agree, candidate, base));
        }
    }
    let (_, candidate, base) = best.expect("at least one threshold-subset exists");
    for s in shares {
        if !bit_share_on_poly(&base, candidate, s) {
            return Err(TalusError::InconsistentShares(s.x as u32));
        }
    }
    Err(TalusError::InconsistentShares(shares[0].x as u32))
}

/// `F_Open` of a BOOLEAN secret (typed opening). Runs the consistency check and reconstruction
/// of [`bopen_checked`] FIRST; then the reconstructed SECRET must lie in `{0,1}`, otherwise the
/// opening is ill-typed and the caller aborts (`InvalidParameter`). Individual Shamir shares are
/// arbitrary `GF(2^8)` elements and are NOT range-checked. Use only where the protocol opens a
/// boolean secret (Beaver gate masks `d`, `e`; the BCC accept bit); never on arithmetic openings.
/// Zero additional AND gates, openings or communication rounds: it is a local acceptance rule on
/// a value that is opened anyway.
pub fn bopen_bit(shares: &[BitShare], threshold: usize) -> Result<u8> {
    let v = bopen_checked(shares, threshold)?;
    if v > 1 {
        return Err(TalusError::InvalidParameter(
            "bopen_bit: opened boolean value is not in {0,1} (ill-typed opening)",
        ));
    }
    Ok(v)
}

/// Input contract: every point is nonzero and the points are pairwise distinct.
pub fn check_points_distinct_nonzero(
    points: impl IntoIterator<Item = u8>,
    ctx: &'static str,
) -> Result<()> {
    let mut seen = [false; 256];
    for x in points {
        if x == 0 || seen[x as usize] {
            return Err(TalusError::InvalidParameter(ctx));
        }
        seen[x as usize] = true;
    }
    Ok(())
}

/// Input contract: a sharing's evaluation points must be exactly `expected`, position by
/// position. Callers pass the committee point list they actually hold; no convention is imposed here.
pub fn check_points_exact(shares: &[BitShare], expected: &[u8], ctx: &'static str) -> Result<()> {
    if shares.len() != expected.len() || shares.iter().zip(expected.iter()).any(|(s, &e)| s.x != e)
    {
        return Err(TalusError::InvalidParameter(ctx));
    }
    Ok(())
}

/// XOR a public constant bit `p` into a boolean sharing: `[z] -> [z ⊕ p]`. The
/// constant poly `g(x)=p` is the all-`p` sharing, so XORing `p` into every share
/// adds `p` to the secret (`Σ λ_i(0) = 1`).
pub(crate) fn xor_public_bit(shares: &[BitShare], p: u8) -> Vec<BitShare> {
    shares
        .iter()
        .map(|s| BitShare {
            x: s.x,
            value: s.value ^ p,
        })
        .collect()
}

/// Authenticated Beaver AND: `[x∧y]` from `[x]`, `[y]`, and one fresh triple.
/// Opens `d=x⊕a`, `e=y⊕b` with a consistency check (abort), then returns the linear
/// combination `[c] ⊕ e·[a] ⊕ d·[b] ⊕ d·e`. Consumes the triple.
pub fn authenticated_and(
    x: &[BitShare],
    y: &[BitShare],
    triple: &BeaverAndTriple,
    threshold: usize,
) -> Result<Vec<BitShare>> {
    if x.len() != y.len() || x.len() != triple.a.len() {
        return Err(TalusError::InvalidParameter(
            "authenticated_and: share-count mismatch",
        ));
    }
    // Input contract: the gate's committee is the point list of its triple (dealt by
    // `gen_and_triple` -> `bshare` at the committee points). Those points must be nonzero and distinct,
    // and every operand and triple component must carry exactly them, in order, BEFORE the sharewise
    // XOR (`bxor` only debug-asserts point equality).
    let expected: Vec<u8> = triple.a.iter().map(|s| s.x).collect();
    check_points_distinct_nonzero(
        expected.iter().copied(),
        "authenticated_and: triple points zero or duplicate",
    )?;
    check_points_exact(x, &expected, "authenticated_and: x points != triple points")?;
    check_points_exact(y, &expected, "authenticated_and: y points != triple points")?;
    check_points_exact(
        &triple.b,
        &expected,
        "authenticated_and: triple.b points mismatch",
    )?;
    check_points_exact(
        &triple.c,
        &expected,
        "authenticated_and: triple.c points mismatch",
    )?;
    crate::commstats::add_auth_and();
    crate::commstats::add_bit_opens(2);
    // d = x ⊕ a, e = y ⊕ b, opened with a consistency check (abort) (only these 1-bit values
    // leave the gate; a,b uniform ⇒ d,e reveal nothing about x,y). TYPED opening: the
    // reconstructed value must be a bit; with a bit-valued triple, a non-bit secret input
    // always opens to a non-bit value (x ∉ {0,1}, a ∈ {0,1} ⇒ x ⊕ a ∉ {0,1}), so this rule
    // rejects every non-bit boolean input at the first gate that consumes it
    let d = bopen_bit(&boolean::bxor(x, &triple.a), threshold)?;
    let e = bopen_bit(&boolean::bxor(y, &triple.b), threshold)?;

    // [z] = [c] ⊕ e·[a] ⊕ d·[b] ⊕ d·e  (d,e public ⇒ linear on shares).
    let mut z = triple.c.clone();
    if e == 1 {
        z = boolean::bxor(&z, &triple.a);
    }
    if d == 1 {
        z = boolean::bxor(&z, &triple.b);
    }
    if (d & e) == 1 {
        z = xor_public_bit(&z, 1);
    }
    Ok(z)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boolean::bopen;
    use rand::SeedableRng;

    #[test]
    fn authenticated_and_matches_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        for xv in 0u8..=1 {
            for yv in 0u8..=1 {
                let mut rng = ChaCha20Rng::seed_from_u64(1000 + (xv as u64) * 2 + yv as u64);
                let x = bshare(xv, threshold, n, &mut rng).unwrap();
                let y = bshare(yv, threshold, n, &mut rng).unwrap();
                let t = gen_and_triple(threshold, n, &mut rng).unwrap();
                let z = authenticated_and(&x, &y, &t, threshold).unwrap();
                assert_eq!(
                    bopen(&z[..threshold]),
                    xv & yv,
                    "AND wrong at x={xv} y={yv}"
                );
            }
        }
    }

    #[test]
    fn triple_is_correct_and_private() {
        // c = a∧b always; a and b are uniform (so the opened d=x⊕a, e=y⊕b masks
        // reveal nothing about the operands).
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let (mut a0, mut a1, mut b0, mut b1) = (false, false, false, false);
        for _ in 0..100 {
            let t = gen_and_triple(threshold, n, &mut rng).unwrap();
            let a = bopen(&t.a[..threshold]);
            let b = bopen(&t.b[..threshold]);
            let c = bopen(&t.c[..threshold]);
            assert_eq!(c, a & b, "triple c != a&b");
            match a {
                0 => a0 = true,
                _ => a1 = true,
            }
            match b {
                0 => b0 = true,
                _ => b1 = true,
            }
        }
        assert!(a0 && a1 && b0 && b1, "triple masks a,b are not uniform");
    }

    #[test]
    fn corrupt_opening_share_is_detected_and_blamed() {
        // A corrupt party (id 3) sends a wrong opening share: the checked opening must
        // catch it during the d = x⊕a open (party 3 is an "extra" beyond the T base).
        let (threshold, n) = (2usize, 3usize);
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        let mut x = bshare(1, threshold, n, &mut rng).unwrap();
        let y = bshare(0, threshold, n, &mut rng).unwrap();
        let t = gen_and_triple(threshold, n, &mut rng).unwrap();
        // Corrupt party 3's share of x (index 2 => beyond the T=2 base) so d's
        // reconstruction gets an inconsistent extra share.
        x[2].value ^= 0x5a;
        let err = authenticated_and(&x, &y, &t, threshold).unwrap_err();
        match err {
            TalusError::InconsistentShares(p) => assert_eq!(p, 3, "wrong party id reported"),
            other => panic!("expected InconsistentShares, got {other:?}"),
        }
    }

    /// Typed opening: legal bits open unchanged (both values), a CONSISTENT sharing of a non-bit
    /// secret is rejected as ill-typed (not as an inconsistent share), and an inconsistent share of
    /// a legal bit is still reported as `InconsistentShares` (the two failure kinds stay distinct).
    #[test]
    fn bopen_bit_accepts_bits_rejects_non_bit_secret_and_keeps_inconsistency_distinct() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(31);
        for bit in 0u8..=1 {
            let sh = bshare(bit, threshold, n, &mut rng).unwrap();
            assert_eq!(bopen_bit(&sh, threshold).unwrap(), bit);
        }
        for nonbit in [2u8, 3, 0x57, 0xff] {
            let sh = bshare(nonbit, threshold, n, &mut rng).unwrap();
            assert_eq!(
                bopen_checked(&sh, threshold).unwrap(),
                nonbit,
                "consistency check alone accepts a non-bit secret"
            );
            assert!(
                matches!(
                    bopen_bit(&sh, threshold),
                    Err(TalusError::InvalidParameter(_))
                ),
                "non-bit secret must be ill-typed"
            );
        }
        let mut sh = bshare(1, threshold, n, &mut rng).unwrap();
        sh[4].value ^= 0x10; // one corrupt share off the polynomial (legal bit underneath)
        assert!(matches!(
            bopen_bit(&sh, threshold),
            Err(TalusError::InconsistentShares(_))
        ));
    }

    /// Specified corrupt-share cases only (t = 1 of n = 5, T = 3): a share resent ON the honest
    /// polynomial is accepted with the same bit; a share off the polynomial aborts; a non-bit
    /// secret input aborts at the gate; a legal bit through the gate is unchanged. This is NOT a
    /// proof of rushing security; it checks the stated acceptance rule on these inputs.
    #[test]
    fn bopen_bit_on_polynomial_resend_and_gate_level_rejection() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(32);
        let sh = bshare(1, threshold, n, &mut rng).unwrap();
        let mut rushed = sh.clone();
        assert_eq!(boolean::bopen(&sh[..threshold]), 1);
        rushed[4].value = sh[4].value; // t = 1 corrupt party (id 5) resends the on-polynomial value
        assert_eq!(bopen_bit(&rushed, threshold).unwrap(), 1);
        rushed[4].value ^= 1; // off-polynomial
        assert!(matches!(
            bopen_bit(&rushed, threshold),
            Err(TalusError::InconsistentShares(_))
        ));
        let x_nonbit = bshare(2, threshold, n, &mut rng).unwrap();
        let y = bshare(1, threshold, n, &mut rng).unwrap();
        let tri = gen_and_triple(threshold, n, &mut rng).unwrap();
        assert!(matches!(
            authenticated_and(&x_nonbit, &y, &tri, threshold),
            Err(TalusError::InvalidParameter(_))
        ));
        let x_bit = bshare(1, threshold, n, &mut rng).unwrap();
        let tri2 = gen_and_triple(threshold, n, &mut rng).unwrap();
        assert_eq!(
            boolean::bopen(&authenticated_and(&x_bit, &y, &tri2, threshold).unwrap()[..threshold]),
            1
        );
    }

    /// A corrupt share among the FIRST `threshold` boolean shares must be reported with
    /// the CORRUPT party's id, not an honest one's — majority reconstruction at n=5, T=3.
    #[test]
    fn bopen_checked_blames_a_corrupt_share_in_the_first_t() {
        let (threshold, n) = (3usize, 5usize);
        let mut rng = ChaCha20Rng::seed_from_u64(31);
        let mut shares = bshare(1, threshold, n, &mut rng).unwrap();
        // Corrupt party 1 (index 0) — inside the base the old code trusted.
        shares[0].value ^= 1;
        match bopen_checked(&shares, threshold) {
            Err(TalusError::InconsistentShares(p)) => {
                assert_eq!(p, 1, "must report corrupt party 1")
            }
            other => panic!("expected InconsistentShares(1), got {other:?}"),
        }
    }
}

//! Assemble the CEF (carry elimination) and the final combine into a byte-exact
//! `[w_{1,j}]_2` (the paper's carry-reconstruction lemma).
//!
//! Per coordinate, from the boolean-shared masks `{[ρ_{h}]_2}` and floor high parts
//! `{[w_{1,h}]_2}` (each `= ⌊ŵ_h/α⌋`) and the PUBLIC aggregate `B`, this computes the
//! four CEF quantities on shares — none opened — and the final high part:
//! ```text
//!   S_ρ = Σ_h ρ_h                 (sum_tree)
//!   S_r = B − S_ρ                 (B public)
//!   S_H = Σ_h w_{1,h}
//!   W   = S_H·α + S_r             ;  k = ⌊W/q⌋            (mod-q wrap)
//!   κ^ρ = ⌊S_ρ/α⌋
//!   b   = [ (B−k) mod α < S_ρ mod α ]                    (sub-stripe borrow)
//!   x   = (S_r − k) mod α         ;  δ = [ x > γ2 ]        (centering bit)
//!   [w_1] = ( S_H + ⌊(B−k)/α⌋ − κ^ρ − b + δ ) mod m ,  m = (q−1)/α
//! ```
//! reconstructing byte-exactly to `HighBits(A·y)_j` (Lemma reconstruction).
//!
//! ## Security boundary
//! Every intermediate (`S_ρ, S_r, S_H, W, k, κ^ρ, x, b, δ, w_1`) stays boolean-shared
//! and is never opened; the only public input is `B` (a one-time-padded aggregate,
//! see `open_b`). Every non-linear step is a Beaver AND with consistency-checked
//! openings. That is not a guarantee against a corrupt minority: the triples are dealt
//! in-process, and dealt input bits are checked only for being bits, not for matching
//! the decomposition. `preprocess_one_with_nonce` reconstructs `[w_1]` from the first
//! `T` shares and re-shares it from one process, a documented deviation of this reference.
//!
//! The reference-formula subtractions `B−k` and `S_r−k` are SIGNED and CAN be negative on an
//! all-near-zero aggregate (`S_r = Σ r_{0,h}`, or `B`, below `k = ⌊Σŵ_h/q⌋ < |C|` when every
//! `r_{0,h}` is tiny — a LEGAL, rare finite-field event, NOT measure-zero). The combine below
//! computes them on the unsigned bit circuit by adding ONE PUBLIC stripe `α` (0 ≤ k < |C| < α) so
//! both are non-negative, via `⌊(B−k)/α⌋ = ⌊(B+α−k)/α⌋ − 1` and matching mods, absorbing the −1
//! stripe into `mod m` through the public offset `(m−1)`. No secret is opened. Verified against the
//! reference HighBits at the boundary (`cef_boundary_all_near_zero_now_correct`) and for normal
//! inputs (`cef_byte_exact_*`).

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::bshare;
use crate::legacy_cef::cef_adder::{add_bits, sum_tree, SharedInt};
use crate::legacy_cef::cef_compare::{
    floor_div_small, less_than_shared, mod_const_small, mul_const, sub_bits,
};

/// Smallest `w` with `2^w > v` (bits to represent values in `[0, v]`).
fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

/// Share a PUBLIC integer `v` as `width` LSB-first boolean shares (a degree-`(T-1)`
/// sharing of a known value — the public `B` and public constants enter this way).
fn share_public_int(
    v: u64,
    width: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    (0..width)
        .map(|i| bshare(((v >> i) & 1) as u8, threshold, n, rng))
        .collect()
}

/// One coordinate's CEF output on shares: the high part `[w_{1,j}]_2` (byte-exact
/// `HighBits`) and the low residue `[x_j]_2 = [ŵ_j mod α]_2` that the BCC
/// filters on. Both stay boolean-shared; neither is opened here.
pub struct CefCoordOut {
    /// `[w_{1,j}]_2` — reconstructs to `HighBits(A·y)_j`.
    pub w1: SharedInt,
    /// `[x_j]_2 = [ŵ_j mod α]_2` — the low residue for the BCC bound check.
    pub x: SharedInt,
}

/// Compute one coordinate's CEF output from the boolean-shared masks
/// `rho_bits[h]` (`ρ_{h,j} ∈ [0,α)`) and floor high parts `w1h_bits[h]`
/// (`⌊ŵ_{h,j}/α⌋`), plus the public aggregate `b_public = B_j`. `committee = |C|`.
///
/// Returns `[w_{1,j}]_2` (reconstructs to `HighBits(A·y)_j`) and `[x_j]_2`.
#[allow(clippy::too_many_arguments)]
pub fn cef_combine_coord(
    rho_bits: &[SharedInt],
    w1h_bits: &[SharedInt],
    b_public: u64,
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<CefCoordOut> {
    // Validate BASIC parameters BEFORE any division / multiplication: no div-by-zero on α=0, no
    // underflow on q=0 or α−1, no u64 overflow on 2|C|(α−1). α, q > 0 and |C| ≥ 1 are structural.
    if alpha == 0 || q == 0 || committee < 1 {
        return Err(talus_core::error::TalusError::InvalidParameter(
            "cef_combine_coord: require alpha>0, q>0, committee>=1",
        ));
    }
    let m = (q - 1) / alpha; // 16 (levels 3/5) or 44 (level 2)
    let cc = committee as u64;

    // Public-parameter limits the signed-boundary fix (below) and the integer-B assumption rely on:
    // |C| < α (so k < |C| < α), m ≥ |C|+1 (offset non-negativity), and 2|C|(α−1) < q (B does not
    // wrap mod q for legal r0_h, ρ_h ∈ [0,α)). Compute 2|C|(α−1) in u128 so a misconfigured (huge)
    // committee/α cannot overflow. Exceeding any is a config error, not a silent wrong answer.
    // (Secret-input ranges — r0_h,ρ_h∈[0,α), w1_h∈[0,m] — remain a separate proof obligation.)
    let b_max = 2u128 * cc as u128 * (alpha - 1) as u128;
    if cc >= alpha || m < cc + 1 || b_max >= q as u128 {
        return Err(talus_core::error::TalusError::InvalidParameter(
            "cef_combine_coord: public params out of supported range (need |C|<α, m≥|C|+1, 2|C|(α−1)<q)",
        ));
    }

    // Widths: B < 2|C|α; W < |C|·(q); generous public-share width.
    let b_width = wbits(b_public.max(2 * cc * alpha)) + 1;

    // S_ρ = Σ_h ρ_h  (carry-save tree), then S_r = B − S_ρ  (B public).
    let s_rho = sum_tree(rho_bits, threshold, n, rng)?;
    let b_shared = share_public_int(b_public, b_width, threshold, n, rng)?;
    let s_r = sub_bits(&b_shared, &s_rho, threshold, n, rng)?;

    // S_H = Σ_h w_{1,h};  W = S_H·α + S_r;  k = ⌊W/q⌋ ∈ [0,|C|).
    let s_h = sum_tree(w1h_bits, threshold, n, rng)?;
    let s_h_alpha = mul_const(&s_h, alpha, threshold, n, rng)?;
    let w_int = add_bits(&s_h_alpha, &s_r, threshold, n, rng)?;
    let k = floor_div_small(&w_int, q, cc + 1, threshold, n, rng)?;

    // κ^ρ = ⌊S_ρ/α⌋ ∈ [0,|C|).
    let kappa_rho = floor_div_small(&s_rho, alpha, cc + 1, threshold, n, rng)?;

    // SIGNED boundary (a reference model uses
    // SIGNED B−k, S_r−k with mathematical floor/mod). Both can be NEGATIVE on an all-near-zero
    // aggregate (S_r = Σr0_h, or B, below k = ⌊W/q⌋ < |C|); the OLD unsigned `sub_bits` underflowed
    // there and gave a wrong w1 (verified: 8 ≠ 2). Since 0 ≤ k < |C| < α, adding ONE public stripe α
    // makes both non-negative for the unsigned circuit WITHOUT opening any secret (α and m−1 are
    // public; k, S_r, the floors and the borrow stay shared):
    //   ⌊(B−k)/α⌋ = ⌊(B+α−k)/α⌋ − 1 ,  (B−k) mod α = (B+α−k) mod α ,  (S_r−k) mod α = (S_r+α−k) mod α.
    // The −1 stripe is absorbed into `mod m` via the public offset (m−1); every partial stays ≥ 0
    // for m ≥ |C|+1, which holds for all supported |C| (≤ 22 at level 2, ≤ 8 at levels 3/5; B<q there).
    let alpha_pub = share_public_int(alpha, b_width, threshold, n, rng)?;

    // B + α − k  (≥ α − |C| > 0);  ⌊(B+α−k)/α⌋ = ⌊(B−k)/α⌋ + 1 ∈ [0,2|C|+1);  mod α = (B−k) mod α.
    let b_plus = add_bits(&b_shared, &alpha_pub, threshold, n, rng)?;
    let b_minus_k = sub_bits(&b_plus, &k, threshold, n, rng)?;
    let floor_bmk = floor_div_small(&b_minus_k, alpha, 2 * cc + 3, threshold, n, rng)?;
    // Shared quotient: `v mod α` is
    // `v − ⌊v/α⌋·α` exactly as in `mod_const_small`, but reusing the quotient sharings already
    // computed above (`floor_bmk`, `kappa_rho`) instead of recomputing `floor_div_small` twice.
    // Same secret values and widths; 1,282 fewer authenticated ANDs per ML-65 coordinate (|C|=5).
    let bmk_mod = sub_bits(
        &b_minus_k,
        &mul_const(&floor_bmk, alpha, threshold, n, rng)?,
        threshold,
        n,
        rng,
    )?;
    let s_rho_mod = sub_bits(
        &s_rho,
        &mul_const(&kappa_rho, alpha, threshold, n, rng)?,
        threshold,
        n,
        rng,
    )?;

    // b = [ (B−k) mod α < S_ρ mod α ]  (on shares; the borrow is never opened).
    let borrow_b = less_than_shared(&bmk_mod, &s_rho_mod, threshold, n, rng)?;

    // x = (S_r − k) mod α = (S_r + α − k) mod α;  δ = [ x > γ2 ].
    let s_r_plus = add_bits(&s_r, &alpha_pub, threshold, n, rng)?;
    let s_r_star = sub_bits(&s_r_plus, &k, threshold, n, rng)?;
    let x = mod_const_small(&s_r_star, alpha, cc + 2, threshold, n, rng)?;
    let delta = crate::bitltc::bit_gt(&x, gamma2, threshold, n, rng)?;

    // w1 = ( S_H + ⌊(B−k)/α⌋ + δ − κ^ρ − b ) mod m
    //    = ( S_H + ⌊(B+α−k)/α⌋ + δ + (m−1) − κ^ρ − b ) mod m.  Add the public offset (m−1) BEFORE
    // subtracting so every partial ≥ 0 (S_H + ⌊·⌋ + δ + (m−1) ≥ m−1 ≥ |C| ≥ κ^ρ + b for m ≥ |C|+1).
    let m_minus_1 = share_public_int(m - 1, wbits(m), threshold, n, rng)?;
    let mut acc = add_bits(&s_h, &floor_bmk, threshold, n, rng)?;
    acc = add_bits(&acc, &vec![delta], threshold, n, rng)?;
    acc = add_bits(&acc, &m_minus_1, threshold, n, rng)?;
    acc = sub_bits(&acc, &kappa_rho, threshold, n, rng)?;
    acc = sub_bits(&acc, &vec![borrow_b], threshold, n, rng)?;
    let w1 = mod_const_small(&acc, m, 2 * cc + 4, threshold, n, rng)?;
    Ok(CefCoordOut { w1, x })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boolean::bopen;
    use crate::nonce_gen::nonce_dkg;
    use rand::SeedableRng;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps};
    use talus_core::mldsa::decompose;
    use talus_core::params::Q;
    use talus_core::sharing::PartyId;

    fn share_int(
        v: u64,
        width: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> SharedInt {
        (0..width)
            .map(|i| bshare(((v >> i) & 1) as u8, threshold, n, rng).unwrap())
            .collect()
    }
    fn open_int(bits: &SharedInt, threshold: usize) -> u64 {
        bits.iter()
            .enumerate()
            .map(|(i, b)| (bopen(&b[..threshold]) as u64) << i)
            .sum()
    }

    /// End-to-end per-coordinate CEF sweep for level `P` and committee size: pooled
    /// nonce → per-h `A·ŷ_h` → floor Decompose → full-stripe ρ → public `B` → CEF
    /// combine → reconstructed `w1` must equal plaintext `HighBits(A·y)` byte-for-byte.
    /// Returns how many `k>0` (mod-q wraps) the sweep exercised.
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn sweep<P: MlDsaLevel>(
        committee: usize,
        threshold: usize,
        ncoords: usize,
        seed: u64,
    ) -> usize {
        let n = committee;
        let alpha = P::ALPHA;
        let gamma2 = P::GAMMA2 as u64;
        let q = Q as u64;
        let l_alpha = wbits(alpha - 1);
        let m = (q - 1) / alpha;
        let m_width = wbits(m);

        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let quorum: Vec<PartyId> = (1..=threshold as u32).collect();
        let pooled = nonce_dkg::<P>(committee, &quorum, threshold, &mut rng);
        let a = P::expand_a(&[seed as u8; 32]);
        let what: Vec<_> = pooled
            .contributions
            .iter()
            .map(|y| P::mat_vec_mul(&a, y))
            .collect();

        let mut wraps = 0usize;
        for idx in 0..ncoords {
            let poly = (idx / talus_core::params::N) % P::K;
            let c = idx % talus_core::params::N;
            let mut b_public = 0u64;
            let mut rho_bits: Vec<SharedInt> = Vec::new();
            let mut w1h_bits: Vec<SharedInt> = Vec::new();
            let mut w_sum = 0u128;
            for h in 0..committee {
                let wv = what[h].poly(poly).coeffs[c] as u64;
                w_sum += wv as u128;
                let rho =
                    (wv.wrapping_mul(2654435761) ^ (h as u64).wrapping_mul(0x9e3779b9)) % alpha;
                b_public += (wv % alpha) + rho;
                rho_bits.push(share_int(rho, l_alpha, threshold, n, &mut rng));
                w1h_bits.push(share_int(wv / alpha, m_width, threshold, n, &mut rng));
            }
            if w_sum >= q as u128 {
                wraps += 1;
            }
            let w1_expected = decompose((w_sum % q as u128) as u32, P::GAMMA2).0 as u64;
            let out = cef_combine_coord(
                &rho_bits, &w1h_bits, b_public, alpha, q, gamma2, committee, threshold, n, &mut rng,
            )
            .unwrap();
            assert_eq!(
                open_int(&out.w1, threshold),
                w1_expected,
                "CEF w1 mismatch at (poly={poly},c={c}) level m={m}: B={b_public}"
            );
            // x = ŵ mod α cross-check (feeds the BCC).
            assert_eq!(
                open_int(&out.x, threshold),
                ((w_sum % q as u128) as u64) % alpha,
                "CEF x mismatch at (poly={poly},c={c})"
            );
        }
        wraps
    }

    #[test]
    fn cef_byte_exact_ml44_full_poly() {
        // Full 256-coord sweep at ML-DSA-44 (m=44), committee 3 — exercises k>0
        // mod-q wraps and the δ / b boundaries across a whole polynomial.
        let wraps = sweep::<MlDsa44>(3, 2, 256, 2024);
        assert!(
            wraps > 0,
            "sweep never hit a mod-q wrap (k>0) — coverage too weak"
        );
    }

    #[test]
    fn cef_byte_exact_ml65() {
        // ML-DSA-65 (m=16, larger α) — the other reduction modulus.
        sweep::<MlDsa65>(3, 2, 128, 65);
    }

    #[test]
    fn cef_byte_exact_committee5() {
        // Larger committee |C|=5 (deeper carry-save tree, wider κ^ρ/k).
        sweep::<MlDsa44>(5, 3, 64, 55);
    }

    /// Signed-boundary REGRESSION: after the SIGNED-boundary fix, the
    /// all-near-zero aggregate that used to underflow `S_r−k` / `B−k` (giving w1=8≠2) now
    /// reconstructs the reference HighBits AND the low residue `x` EXACTLY. `whs` are per-committee
    /// `ŵ_h`; each a multiple of α ⇒ r0_h=0, and ρ_h=0 ⇒ B=0=S_r, with Σŵ≥q ⇒ k≥1 (the boundary).
    /// These are LEGAL CEF-input-domain boundaries, NOT claimed reachable by the TALUS nonce flow.
    fn check_boundary<P: MlDsaLevel>(committee: usize, threshold: usize, n: usize, whs: &[u64]) {
        assert_eq!(whs.len(), committee);
        let alpha = P::ALPHA;
        let gamma2 = P::GAMMA2 as u64;
        let q = Q as u64;
        let m = (q - 1) / alpha;
        let (m_width, l_alpha) = (wbits(m), wbits(alpha - 1));
        let mut rng = ChaCha20Rng::seed_from_u64(4242);
        let (mut rho_bits, mut w1h_bits) = (Vec::<SharedInt>::new(), Vec::<SharedInt>::new());
        let (mut b_public, mut w_sum) = (0u64, 0u128);
        for &wh in whs {
            assert!(wh < q, "each ŵ must be < q");
            w_sum += wh as u128;
            b_public += wh % alpha; // r0_h = ŵ mod α (=0 for multiples of α); ρ_h = 0
            rho_bits.push(share_int(0, l_alpha, threshold, n, &mut rng));
            w1h_bits.push(share_int(wh / alpha, m_width, threshold, n, &mut rng));
        }
        assert!(w_sum >= q as u128, "need Σŵ ≥ q so k ≥ 1 (the boundary)");
        let w1_expected = decompose((w_sum % q as u128) as u32, P::GAMMA2).0 as u64;
        let x_expected = ((w_sum % q as u128) as u64) % alpha;
        let out = cef_combine_coord(
            &rho_bits, &w1h_bits, b_public, alpha, q, gamma2, committee, threshold, n, &mut rng,
        )
        .expect("cef_combine_coord");
        assert_eq!(
            open_int(&out.w1, threshold),
            w1_expected,
            "w1 boundary mismatch (|C|={committee})"
        );
        assert_eq!(
            open_int(&out.x, threshold),
            x_expected,
            "x boundary mismatch (|C|={committee})"
        );
    }

    #[test]
    fn cef_boundary_all_near_zero_now_correct() {
        let a44 = MlDsa44::ALPHA;
        // The three sign cases of S_r − k (S_r = Σr0_h, k = ⌊Σŵ/q⌋ = 1 here), DETERMINISTIC:
        //   NEGATIVE  S_r < k : ŵ=[23α, 23α]        ⇒ Σr0 = 0, k = 1 ⇒ S_r − k = −1  (the fixed bug)
        //   ZERO      S_r = k : ŵ=[23α, 23α+1]      ⇒ Σr0 = 1, k = 1 ⇒ S_r − k =  0
        //   POSITIVE  S_r > k : ŵ=[23α+1, 23α+1]    ⇒ Σr0 = 2, k = 1 ⇒ S_r − k = +1
        check_boundary::<MlDsa44>(2, 2, 3, &[23 * a44, 23 * a44]); // negative (orig counterexample)
        check_boundary::<MlDsa44>(2, 2, 3, &[23 * a44, 23 * a44 + 1]); // zero (S_r = k)
        check_boundary::<MlDsa44>(2, 2, 3, &[23 * a44 + 1, 23 * a44 + 1]); // positive (S_r = k+1)
                                                                           // deployment-shaped |C|=n=5, T=3: first two = 23α (Σŵ=46α ≥ q ⇒ k=1), rest 0.
        check_boundary::<MlDsa44>(5, 3, 5, &[23 * a44, 23 * a44, 0, 0, 0]);
        // ML-DSA-65 (m=16, larger α): 3×6α = 18α ≥ q ⇒ k=1, Σr0=0.
        let a65 = MlDsa65::ALPHA;
        check_boundary::<MlDsa65>(5, 3, 5, &[6 * a65, 6 * a65, 6 * a65, 0, 0]);
        // ML-DSA-87 shares α = 2γ2 = 523776 and m = 16 with -65 (same CEF integer path), so the same
        // boundary applies; run it at level 87 too (do NOT claim a level tested without running it).
        let a87 = MlDsa87::ALPHA;
        check_boundary::<MlDsa87>(5, 3, 5, &[6 * a87, 6 * a87, 6 * a87, 0, 0]);
    }

    /// Shared-quotient regression: LEGAL negative-intermediate boundaries (B − k < 0 with canonical per-dealer
    /// decompositions: ŵ = q−1 ⇒ w = m, r0 = 0; ρ = 0 ⇒ B = 0 while k = |C|−1) must still reconstruct
    /// the reference HighBits / low residue after the shared-quotient change, at ML-DSA-65 |C|=5,T=3
    /// and |C|=3,T=2, and at ML-DSA-44.
    #[test]
    fn cef_o1_shared_quotient_legal_negative_intermediate() {
        let q = Q as u64;
        let a65 = MlDsa65::ALPHA;
        check_boundary::<MlDsa65>(5, 3, 5, &[q - 1, q - 1, q - 1, q - 1, q - 1]); // B=0, k=4
        check_boundary::<MlDsa65>(5, 3, 5, &[q - 1, q - 1, q - 1, q - 1, 0]); // B=0, k=3
        check_boundary::<MlDsa65>(5, 3, 5, &[q - 1, q - 1, q - 1, q - 1, 15 * a65]); // mixed highs
        check_boundary::<MlDsa65>(3, 2, 3, &[q - 1, q - 1, q - 1]);
        check_boundary::<MlDsa44>(5, 3, 5, &[q - 1, q - 1, q - 1, q - 1, q - 1]);
    }

    /// Shared-quotient regression guard: the authenticated-AND count of ONE ML-DSA-65 coordinate at |C|=5, T=3
    /// is 4,428 after sharing the two quotients (5,710 before; measured 2026-10-02). A change in
    /// this number means the
    /// gate structure changed and the equivalence argument must be re-checked.
    #[test]
    fn cef_o1_and_count_ml65_committee5() {
        let (committee, threshold, n) = (5usize, 3usize, 5usize);
        let alpha = MlDsa65::ALPHA;
        let q = Q as u64;
        let m = (q - 1) / alpha;
        let (m_width, l_alpha) = (wbits(m), wbits(alpha - 1));
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let rho_bits: Vec<SharedInt> = (0..committee)
            .map(|h| {
                share_int(
                    12345 * (h as u64 + 1) % alpha,
                    l_alpha,
                    threshold,
                    n,
                    &mut rng,
                )
            })
            .collect();
        let w1h_bits: Vec<SharedInt> = (0..committee)
            .map(|h| share_int((3 + h as u64) % (m + 1), m_width, threshold, n, &mut rng))
            .collect();
        crate::commstats::reset();
        let _ = cef_combine_coord(
            &rho_bits,
            &w1h_bits,
            2_000_003 % (2 * committee as u64 * alpha),
            alpha,
            q,
            MlDsa65::GAMMA2 as u64,
            committee,
            threshold,
            n,
            &mut rng,
        )
        .expect("cef");
        let st = crate::commstats::snapshot();
        assert_eq!(
            st.auth_ands, 4_428,
            "ML-65 |C|=5 per-coordinate AND count changed"
        );
        assert_eq!(
            st.bit_opens,
            2 * 4_428,
            "typed opening must add no openings (2 per gate)"
        );
    }

    #[test]
    fn cef_rejects_out_of_range_public_params() {
        // Exercise the REJECT branch (a passing valid case does not test rejection). Each call Errs
        // at the entry validation BEFORE any bit op, so empty bit-slices are fine.
        let (threshold, n) = (2usize, 3usize);
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let q = Q as u64;
        let g2 = MlDsa44::GAMMA2 as u64;
        let a = MlDsa44::ALPHA;
        let bad = |r: Result<CefCoordOut>| {
            matches!(r, Err(talus_core::error::TalusError::InvalidParameter(_)))
        };
        // committee = 0.
        assert!(bad(cef_combine_coord(
            &[],
            &[],
            0,
            a,
            q,
            g2,
            0,
            threshold,
            n,
            &mut rng
        )));
        // alpha = 0 (would div-by-zero without the basic check).
        assert!(bad(cef_combine_coord(
            &[],
            &[],
            0,
            0,
            q,
            g2,
            1,
            threshold,
            n,
            &mut rng
        )));
        // q = 0 (would underflow q-1 without the basic check).
        assert!(bad(cef_combine_coord(
            &[],
            &[],
            0,
            a,
            0,
            g2,
            1,
            threshold,
            n,
            &mut rng
        )));
        // |C| ≥ α (tiny α = 2).
        assert!(bad(cef_combine_coord(
            &[],
            &[],
            0,
            2,
            q,
            g2,
            5,
            threshold,
            n,
            &mut rng
        )));
        // 2|C|(α−1) ≥ q (misconfigured huge committee; u128 avoids overflow).
        assert!(bad(cef_combine_coord(
            &[],
            &[],
            0,
            a,
            q,
            g2,
            100,
            threshold,
            n,
            &mut rng
        )));
    }
}

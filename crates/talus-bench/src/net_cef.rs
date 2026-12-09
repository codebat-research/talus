//! The networked CEF combine for ONE coordinate
//! (`cef_combine_coord`), assembled over the mesh from the networked
//! atoms. This is the capstone: it wires the networked authenticated AND, `bit_gt`,
//! adder/`sum_tree`, subtractor, `mul_const`, `floor_div_small`, `mod_const_small`,
//! and `less_than_shared` in the EXACT sequence of the single-process
//! `talus_mpc::legacy_cef::cef::cef_combine_coord`, so the reconstructed `[w_{1,j}]` and `[x_j]`
//! are byte-identical to the reference — now computed by parties exchanging only
//! the gate openings over real mTLS.
//!
//! Per the paper, `b_public = B_j` is opened (open-B, see [`crate::net_openb`]) and
//! feeds in as a public constant; every other value stays boolean-shared and is
//! never opened here. The full per-nonce preprocess loops this over all `n_ℓ·k`
//! coordinates — pure repetition, its cost characterized by the cost harness.
//!
//! ported the two ADOPTED monolithic repairs so the networked combine is again
//! gate-for-gate `talus_mpc::legacy_cef::cef::cef_combine_coord`: the public-parameter guards, the
//! SIGNED-boundary correction (`B−k` and `S_r−k` can be negative on legal inputs; computed as
//! `B+α−k`, `S_r+α−k` with the −1 stripe absorbed by the public offset `m−1`), and the shared-quotient
//! shared-quotient reuse (`v mod α = v − ⌊v/α⌋·α` with the quotients already computed).

use anyhow::{bail, Result};

use talus_mpc::boolean::BitShare;

use crate::net_add::{add_bits, sum_tree, ShareInt, Tape};
use crate::net_and::{bit_gt, TripleShare};
use crate::net_compare::{floor_div_small, less_than_shared, mod_const_small, mul_const, sub_bits};
use crate::net_mesh::Party;

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

/// This party's share of a PUBLIC integer `v`: the public bits themselves (the
/// constant sharing, reconstructs to `v`). Local — no rounds, no triples.
fn share_public_int(party: &Party, v: u64, width: usize) -> ShareInt {
    let me = party.my_id() as u8;
    (0..width)
        .map(|i| BitShare {
            x: me,
            value: ((v >> i) & 1) as u8,
        })
        .collect()
}

/// One coordinate's networked CEF combine. `rho_bits[h]` / `w1h_bits[h]` are THIS
/// party's shares of committee member `h`'s `ρ_{h,j}` and `⌊ŵ_{h,j}/α⌋`;
/// `b_public = B_j`. Returns this party's shares of `[w_{1,j}]` and `[x_j]`, whose
/// reconstructions equal the single-process reference. Mirrors
/// `cef::cef_combine_coord` gate-for-gate.
#[allow(clippy::too_many_arguments)]
pub async fn cef_combine_coord(
    party: &Party,
    tape: &mut Tape,
    rho_bits: &[ShareInt],
    w1h_bits: &[ShareInt],
    b_public: u64,
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<(ShareInt, ShareInt)> {
    // Basic parameters BEFORE any division / multiplication (as the monolithic combine).
    if alpha == 0 || q == 0 || committee < 1 {
        bail!("cef_combine_coord: require alpha>0, q>0, committee>=1");
    }
    let m = (q - 1) / alpha;
    let cc = committee as u64;
    // Public-parameter limits the signed-boundary correction and the integer-B assumption rely
    // on: |C| < α, m ≥ |C|+1, 2|C|(α−1) < q (computed in u128). Exceeding any is a config error.
    let b_max = 2u128 * cc as u128 * (alpha - 1) as u128;
    if cc >= alpha || m < cc + 1 || b_max >= q as u128 {
        bail!("cef_combine_coord: public params out of supported range (need |C|<α, m≥|C|+1, 2|C|(α−1)<q)");
    }
    let b_width = wbits(b_public.max(2 * cc * alpha)) + 1;

    // S_ρ = Σ_h ρ_h;  S_r = B − S_ρ.
    let s_rho = sum_tree(party, tape, rho_bits, triples, threshold).await?;
    let b_shared = share_public_int(party, b_public, b_width);
    let s_r = sub_bits(party, tape, &b_shared, &s_rho, triples, threshold).await?;

    // S_H = Σ_h w_{1,h};  W = S_H·α + S_r;  k = ⌊W/q⌋ ∈ [0,|C|).
    let s_h = sum_tree(party, tape, w1h_bits, triples, threshold).await?;
    let s_h_alpha = mul_const(party, tape, &s_h, alpha, triples, threshold).await?;
    let w_int = add_bits(party, tape, &s_h_alpha, &s_r, triples, threshold).await?;
    let k = floor_div_small(party, tape, &w_int, q, cc + 1, triples, threshold).await?;

    // κ^ρ = ⌊S_ρ/α⌋ ∈ [0,|C|).
    let kappa_rho = floor_div_small(party, tape, &s_rho, alpha, cc + 1, triples, threshold).await?;

    // SIGNED boundary (as in the single-process `talus_mpc::legacy_cef::cef`): B−k and S_r−k can
    // be NEGATIVE on legal inputs (aggregate below k = ⌊W/q⌋ < |C|). Since 0 ≤ k < |C| < α, one
    // public stripe α makes both non-negative WITHOUT opening any secret:
    //   ⌊(B−k)/α⌋ = ⌊(B+α−k)/α⌋ − 1 ,  (B−k) mod α = (B+α−k) mod α ,  (S_r−k) mod α = (S_r+α−k) mod α,
    // and the −1 stripe is absorbed into `mod m` by the public offset (m−1).
    let alpha_pub = share_public_int(party, alpha, b_width);
    let b_plus = add_bits(party, tape, &b_shared, &alpha_pub, triples, threshold).await?;
    let b_minus_k = sub_bits(party, tape, &b_plus, &k, triples, threshold).await?;
    let floor_bmk = floor_div_small(
        party,
        tape,
        &b_minus_k,
        alpha,
        2 * cc + 3,
        triples,
        threshold,
    )
    .await?;
    // Shared quotient: v mod α = v − ⌊v/α⌋·α, reusing the quotient sharings
    // already computed (`floor_bmk`, `kappa_rho`) instead of recomputing `floor_div_small`.
    let fa = mul_const(party, tape, &floor_bmk, alpha, triples, threshold).await?;
    let bmk_mod = sub_bits(party, tape, &b_minus_k, &fa, triples, threshold).await?;
    let ka = mul_const(party, tape, &kappa_rho, alpha, triples, threshold).await?;
    let s_rho_mod = sub_bits(party, tape, &s_rho, &ka, triples, threshold).await?;

    // b = [ (B−k) mod α < S_ρ mod α ].
    let borrow_b = less_than_shared(party, tape, &bmk_mod, &s_rho_mod, triples, threshold).await?;

    // x = (S_r − k) mod α = (S_r + α − k) mod α;  δ = [ x > γ2 ].
    let s_r_plus = add_bits(party, tape, &s_r, &alpha_pub, triples, threshold).await?;
    let s_r_star = sub_bits(party, tape, &s_r_plus, &k, triples, threshold).await?;
    let x = mod_const_small(party, tape, &s_r_star, alpha, cc + 2, triples, threshold).await?;
    let x_len = x.len();
    let delta = bit_gt(
        party,
        tape.round(),
        &x,
        gamma2,
        &triples[tape.triple()..],
        threshold,
    )
    .await?;
    tape.advance(6 * x_len as u64, 3 * x_len);

    // w1 = ( S_H + ⌊(B+α−k)/α⌋ + δ + (m−1) − κ^ρ − b ) mod m; the public offset (m−1) is added
    // BEFORE subtracting so every partial is ≥ 0 (m ≥ |C|+1).
    let m_minus_1 = share_public_int(party, m - 1, wbits(m));
    let mut acc = add_bits(party, tape, &s_h, &floor_bmk, triples, threshold).await?;
    acc = add_bits(party, tape, &acc, &vec![delta], triples, threshold).await?;
    acc = add_bits(party, tape, &acc, &m_minus_1, triples, threshold).await?;
    acc = sub_bits(party, tape, &acc, &kappa_rho, triples, threshold).await?;
    acc = sub_bits(party, tape, &acc, &vec![borrow_b], triples, threshold).await?;
    let w1 = mod_const_small(party, tape, &acc, m, 2 * cc + 4, triples, threshold).await?;
    Ok((w1, x))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_add::{open_int, share_ints_for_test};
    use crate::net_and::deal_triples;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;
    use talus_core::mldsa::decompose;

    /// End-to-end networked CEF for one coordinate with ML-DSA-44-like params: a
    /// committee of `|C|` contributions ŵ_h, floor-decomposed + ρ-masked, public
    /// aggregate B, run through the networked combine — the reconstructed w1 must
    /// equal plaintext HighBits(Σ_h ŵ_h), byte-for-byte, over a real TLS mesh.
    #[tokio::test]
    async fn networked_cef_coordinate_matches_highbits() {
        let (n, t) = (5usize, 3usize);
        let committee = n;
        // ML-DSA-44 low-part params (α = 2·γ2, q).
        let gamma2 = 95_232u64;
        let alpha = 2 * gamma2;
        let q = 8_380_417u64;
        let l_alpha = wbits(alpha - 1);
        let m = (q - 1) / alpha;
        let m_width = wbits(m);

        // Deterministic per-h products ŵ_h chosen to force a mod-q wrap (k>0).
        let what: Vec<u64> = (0..committee)
            .map(|h| (q / 2) + (h as u64) * 700_003)
            .collect();
        let w_sum: u128 = what.iter().map(|&v| v as u128).sum();
        let w1_expected = decompose((w_sum % q as u128) as u32, gamma2 as u32).0 as u64;

        // Plaintext rho_h + w1h_h + public B for the coordinate.
        let mut rho = vec![0u64; committee];
        let mut w1h = vec![0u64; committee];
        let mut b_public = 0u64;
        for h in 0..committee {
            let wv = what[h];
            rho[h] =
                (wv.wrapping_mul(2_654_435_761) ^ (h as u64).wrapping_mul(0x9e37_79b9)) % alpha;
            w1h[h] = wv / alpha;
            b_public += (wv % alpha) + rho[h];
        }

        // Bit-share each h's rho (width l_alpha) and w1h (width m_width) to parties.
        let mut srng = ChaCha20Rng::seed_from_u64(0xCEF0);
        let rho_sh = share_ints_for_test(&rho, l_alpha, t, n, &mut srng);
        let w1h_sh = share_ints_for_test(&w1h, m_width, t, n, &mut srng);
        // Generous triple pool for one coordinate.
        let triples = deal_triples(20_000, t, n, &mut srng).expect("triples");

        let certs = std::env::temp_dir().join(format!("talus_cef_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let rho_sh = std::sync::Arc::new(rho_sh);
        let w1h_sh = std::sync::Arc::new(w1h_sh);
        let triples = std::sync::Arc::new(triples);

        let mut tasks = Vec::new();
        for p in parties {
            let idx = (p.my_id() - 1) as usize;
            let rho_sh = rho_sh.clone();
            let w1h_sh = w1h_sh.clone();
            let triples = triples.clone();
            tasks.push(tokio::spawn(async move {
                let my_rho: Vec<ShareInt> = rho_sh[idx].clone();
                let my_w1h: Vec<ShareInt> = w1h_sh[idx].clone();
                let my_tri = triples[idx].clone();
                let mut tape = Tape::new(0);
                let (w1, _x) = cef_combine_coord(
                    &p, &mut tape, &my_rho, &my_w1h, b_public, alpha, q, gamma2, committee,
                    &my_tri, t,
                )
                .await
                .expect("cef combine");
                open_int(&p, 900_000, &w1, t).await.expect("open w1")
            }));
        }
        let mut got = Vec::new();
        for task in tasks {
            got.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);
        assert!(
            got.iter().all(|&v| v == w1_expected),
            "networked CEF w1 = {got:?}, want HighBits = {w1_expected}",
        );
    }
}

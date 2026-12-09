//! KEY-RECOVERY experiment (negative control): key recovery from a leaked `r0` against a
//! range-restricted mask variant that is NOT the shipped construction.
//!
//! The paper's carry-privacy argument: revealing the aggregate low part `r0 = LowBits(A·ŷ)` yields "a
//! noise-free lattice sample, from which s1 is recovered by linear algebra." A
//! range-restricted mask leaks `r0`; the paper's full-stripe one-time pad does not. This
//! test proves that link ON THE REAL keygen key and REAL ring arithmetic, all 3 levels:
//!
//!   Key relation (keygen.rs): `t = A·s1 + s2`.  Signature: `z = ŷ + c·s1`,
//!   `w = A·ŷ`, `w1 = HighBits(w)`, `r0 = LowBits(w)`.  Then
//!     `A·z = A·ŷ + c·A·s1 = w + c·(t − s2)`  ⇒  `s2 = t + c⁻¹·(w − A·z)`,
//!   noise-free once `w` is known — and `w = w1·2γ2 + r0` needs the LEAKED `r0`.
//!
//! - LEAK (range-restricted gives exact `r0` ⇒ exact `w`): the recovery returns the REAL
//!   `s2` exactly. If it did not, the algebra/conventions are wrong and the test FAILS.
//! - NO LEAK (full-stripe leaves `r0` uniform over its range): the SAME computation with a
//!   random low part yields the WRONG key. If it matched, "no leak" would be false.
//!
//! Two self-checks keep it honest: a sanity assert that the reconstructed `A·s1+s2`
//! equals the public `t`, and the control that MUST differ.

// Parallel-array indexing over heterogeneous poly types (`s2[k][cc]` vs
// `t.poly(k).coeffs[cc]`) reads clearest with explicit indices here.
#![allow(clippy::needless_range_loop)]

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::{decompose, sample_challenge_poly};
use talus_core::params::{N, Q};
use talus_core::ring::{Poly, PolyNtt};
use talus_core::sharing::shamir::ShamirShare;
use talus_core::sharing::PartyId;
use talus_mpc::keygen::dealer_free_keygen;
use talus_mpc::mpc;

fn qadd(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) % Q as u64) as u32
}
fn qsub(a: u32, b: u32) -> u32 {
    ((a as u64 + Q as u64 - b as u64) % Q as u64) as u32
}
fn to_q(v: i32) -> u32 {
    v.rem_euclid(Q as i32) as u32
}

fn inv_mod_q(a: u32) -> u32 {
    let mut r = 1u64;
    let mut b = a as u64 % Q as u64;
    let mut e = (Q - 2) as u64; // q prime ⇒ a^{q-2} = a^{-1}
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q as u64;
        }
        b = b * b % Q as u64;
        e >>= 1;
    }
    r as u32
}

/// `num · c⁻¹` in `R_q` via the NTT; `None` if `c` is not invertible (an NTT coeff is 0).
fn poly_div(num: &Poly, c: &Poly) -> Option<Poly> {
    let (cn, nn) = (c.ntt(), num.ntt());
    let mut out = [0u32; N];
    for k in 0..N {
        if cn.coeffs[k] == 0 {
            return None;
        }
        out[k] = (nn.coeffs[k] as u64 * inv_mod_q(cn.coeffs[k]) as u64 % Q as u64) as u32;
    }
    Some(PolyNtt { coeffs: out }.intt())
}

fn run<P: MlDsaLevel>(seed: u64) {
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let (t3, n3) = (3usize, 5usize);
    let (coord, signers) = dealer_free_keygen::<P>(t3, n3, &mut rng);
    let a = P::expand_a(&coord.pk.rho);
    let t = &coord.pk.t; // public: t = A·s1 + s2

    // Reconstruct the aggregate secret (s1, s2) from the first T signers' Shamir shares.
    let recon = |get: &dyn Fn(usize, usize, usize) -> u32, npoly: usize| {
        let mut v = vec![[0u32; N]; npoly];
        for (poly, row) in v.iter_mut().enumerate() {
            for (cc, slot) in row.iter_mut().enumerate() {
                let shares: Vec<ShamirShare> = (0..t3)
                    .map(|i| ShamirShare {
                        party_id: (i + 1) as PartyId,
                        value: get(i, poly, cc),
                    })
                    .collect();
                *slot = mpc::open(&shares).unwrap();
            }
        }
        v
    };
    let s1 = recon(&|i, l, cc| signers[i].s1_share.poly(l).coeffs[cc], P::L);
    let s2 = recon(&|i, k, cc| signers[i].s2_share.poly(k).coeffs[cc], P::K);

    // SANITY: the reconstructed aggregate satisfies the public key relation t = A·s1 + s2.
    // (If this fails, the reconstruction or the ring conventions are wrong — not the claim.)
    let mut s1v = P::s1_zero();
    for l in 0..P::L {
        s1v.poly_mut(l).coeffs = s1[l];
    }
    let as1 = P::mat_vec_mul(&a, &s1v);
    for k in 0..P::K {
        for cc in 0..N {
            assert_eq!(
                qadd(as1.poly(k).coeffs[cc], s2[k][cc]),
                t.poly(k).coeffs[cc],
                "sanity: A·s1 + s2 must equal the public t"
            );
        }
    }

    // A real signature on a random nonce ŷ, with an invertible challenge c.
    let mut y = P::s1_zero();
    for l in 0..P::L {
        for cc in 0..N {
            y.poly_mut(l).coeffs[cc] = rng.gen_range(0..Q);
        }
    }
    let w = P::mat_vec_mul(&a, &y); // w = A·ŷ  (w1=HighBits, r0=LowBits)
    let c = loop {
        let mut cs = [0u8; 32];
        rng.fill(&mut cs);
        let cand = sample_challenge_poly(&cs, P::TAU);
        if poly_div(&cand, &cand).is_some() {
            break cand; // invertible
        }
    };
    // z = ŷ + c·s1  (aggregate response; c·s1 is the real R_q product mul_ntt)
    let mut z = P::s1_zero();
    for l in 0..P::L {
        let cs1 = s1v.poly(l).mul_ntt(&c);
        for cc in 0..N {
            z.poly_mut(l).coeffs[cc] = qadd(y.poly(l).coeffs[cc], cs1.coeffs[cc]);
        }
    }
    let az = P::mat_vec_mul(&a, &z);

    // The recovery, per output poly k:  s2_hat_k = t_k + c⁻¹·(w_k − A·z_k).
    let recover = |w_used: &[[u32; N]]| -> Vec<[u32; N]> {
        (0..P::K)
            .map(|k| {
                let mut diff = Poly { coeffs: [0u32; N] };
                for cc in 0..N {
                    diff.coeffs[cc] = qsub(w_used[k][cc], az.poly(k).coeffs[cc]);
                }
                let q = poly_div(&diff, &c).expect("c invertible");
                let mut out = [0u32; N];
                for cc in 0..N {
                    out[cc] = qadd(t.poly(k).coeffs[cc], q.coeffs[cc]);
                }
                out
            })
            .collect()
    };

    // (1) LEAK: attacker knows r0 exactly ⇒ knows w exactly ⇒ recovers the REAL s2.
    let w_true: Vec<[u32; N]> = (0..P::K).map(|k| w.poly(k).coeffs).collect();
    let s2_leak = recover(&w_true);
    for k in 0..P::K {
        assert_eq!(
            s2_leak[k], s2[k],
            "LEAK: exact r0 must recover the real s2 (level check)"
        );
    }

    // (2) NO LEAK: full-stripe leaves r0 uniform over (−γ2, γ2]. Same high part w1, a
    // RANDOM low part ⇒ the recovery yields the WRONG key.
    let g2 = P::GAMMA2 as i32;
    let mut w_ctrl = w_true.clone();
    for row in w_ctrl.iter_mut().take(P::K) {
        for cc in 0..N {
            let (_, r0) = decompose(row[cc], P::GAMMA2); // r0 = LowBits (what leaks)
            let high = qsub(row[cc], to_q(r0)); // = w1·2γ2 (public)
            let r0_rand = rng.gen_range(-g2 + 1..=g2); // an r0 the attacker cannot pin
            row[cc] = qadd(high, to_q(r0_rand));
        }
    }
    let s2_ctrl = recover(&w_ctrl);
    let differs = (0..P::K).any(|k| s2_ctrl[k] != s2[k]);
    assert!(
        differs,
        "NO LEAK: a random low part must NOT recover the real key (else full-stripe would leak)"
    );

    println!(
        "{}: leak ⇒ EXACT key recovery; full-stripe (random r0) ⇒ recovery WRONG — carry-privacy link confirmed",
        std::any::type_name::<P>().rsplit("::").next().unwrap()
    );
}

#[test]
fn r0_leak_recovers_key_ml44() {
    run::<MlDsa44>(0xA11CE);
}

#[test]
fn r0_leak_recovers_key_ml65() {
    run::<MlDsa65>(0xB0B);
}

#[test]
fn r0_leak_recovers_key_ml87() {
    run::<MlDsa87>(0xC0FFEE);
}

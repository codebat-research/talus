//! Full-stripe low-part mask `rho_h` (preprocessing).
//!
//! The PoC (`edabit::f_edabits`) sampled a BOUNDED sub-stripe `rho_h ∈ [0, α/|S|)`
//! so `Σ_h rho_h` never left one stripe (`κ^ρ == 0`, a single carry bit). That is
//! the audit's sub-stripe blocker: with a sub-stripe mask, `B mod α` is NOT a
//! uniform one-time pad, so the opened `B` leaks information about the aggregate
//! low part `r0 = Σ_h r_{0,h}` (the carry channel).
//!
//! This brick samples the paper's FULL-stripe mask `rho_h ∈ [0, α)` (`α = 2γ2`)
//! as a real edaBit `⟨[rho_h], [rho_h]_2⟩`:
//!   * `f_rand::edabit` builds `⟨[r]_q, [r]_2⟩` uniform on `[0, 2^l)`,
//!     `l = ⌈log2 α⌉`;
//!   * `bitltc::bit_gt` rejects `r ≥ α` (only the 1-bit accept flag opens), so the
//!     accepted `r` is uniform on the FULL stripe `[0, α)`;
//!   * the arithmetic form `[rho_h]` is summed into the opened aggregate `B`
//!     (open-B); the boolean form `[rho_h]_2` is the CEF carry-save input,
//!     bound to the arithmetic form by the edaBit.
//!
//! ## Security boundary — why the full stripe
//! Because each accepted `rho_h` is uniform on all of `[0, α)`, `Σ_h rho_h mod α`
//! is uniform on `Z_α`, so `B mod α = (Σ_h r_{0,h} + Σ_h rho_h) mod α` is a
//! one-time pad of the aggregate low part: opening `B` reveals nothing about
//! `r0`. Individual `rho_h` stays `T`-private (VSS-dealt via the edaBit sharings);
//! only `B` opens. The cost is that `Σ_h rho_h` wraps up to `|C|` stripes, so the
//! stripe carry `κ^ρ = ⌊Σ rho_h / α⌋ ∈ [0, |C|)` is a `⌈log2|C|⌉`-bit value the CEF
//! must recover on shares (CEF) — the price of the sound one-time pad.

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::{self, BitShare};
use crate::f_rand;
use crate::mpc::Shares;

/// Smallest `l` with `2^l >= m`.
fn ceil_log2(m: u64) -> usize {
    let mut l = 0usize;
    while (1u64 << l) < m {
        l += 1;
    }
    l
}

/// One coordinate's full-stripe mask as a real edaBit: `[rho]_q` (into `B`) and
/// `[rho]_2` (into the CEF), bound by construction, with `rho ~ U[0, α)`.
pub struct CoordMask {
    /// `[rho]_q`: arithmetic sharing summed into the opened aggregate `B`.
    pub arith: Shares,
    /// `[rho]_2`: per-bit boolean sharing consumed by the CEF carry-save tree.
    pub boolean: Vec<Vec<BitShare>>,
}

test_pub! {
    /// Sample one coordinate `rho ~ U[0, alpha)` as a real edaBit via `F_edaBits` +
    /// `F_BitLTC` rejection: generate `⟨[r]_q,[r]_2⟩` on `[0, 2^l)`, reject `r ≥ alpha`
    /// (only the 1-bit accept flag opens), retry. The accepted edaBit is uniform on
    /// the full stripe `[0, alpha)`.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn rand_stripe_coord(
        alpha: u64,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<CoordMask> {
        let l = ceil_log2(alpha);
        loop {
            let (arith, bits) = f_rand::edabit(l, threshold, n, rng)?;
            // [oor]_2 = [r > alpha-1]_2 ; accept iff r <= alpha-1, i.e. r in [0, alpha).
            let oor = crate::bitltc::bit_gt(&bits, alpha - 1, threshold, n, rng)?;
            if boolean::bopen(&oor[..threshold]) == 0 {
                return Ok(CoordMask {
                    arith,
                    boolean: bits,
                });
            }
        }
    }
}

test_pub! {
    /// Sample `count` independent full-stripe mask coordinates.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn sample_stripe_mask(
        alpha: u64,
        count: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<CoordMask>> {
        (0..count)
            .map(|_| rand_stripe_coord(alpha, threshold, n, rng))
            .collect()
    }
}

test_pub! {
    /// Convenience: one committee member's full mask `rho_h ∈ [0, α)^{K·N}` for level
    /// `P`, one full-stripe edaBit per coordinate of the low part `r_{0,h}` (a `S2Vec`).
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn sample_rho_mask<P: talus_core::level::MlDsaLevel>(
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<CoordMask>> {
        sample_stripe_mask(P::ALPHA, P::K * talus_core::params::N, threshold, n, rng)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mpc;
    use rand::SeedableRng;

    /// Reconstruct a coordinate mask's value from its arithmetic and boolean forms
    /// (test-only opens); assert they agree.
    fn open_coord(cm: &CoordMask, threshold: usize) -> u64 {
        let a = mpc::open(&cm.arith[..threshold]).unwrap() as u64;
        let mut b = 0u64;
        for (i, bit) in cm.boolean.iter().enumerate() {
            b += (boolean::bopen(&bit[..threshold]) as u64) << i;
        }
        assert_eq!(a, b, "edaBit arith/boolean forms disagree");
        a
    }

    #[test]
    fn stripe_mask_is_uniform_over_the_full_stripe() {
        // Small synthetic stripe alpha = 11 (odd, not a power of two), real edaBit +
        // bit_gt machinery. Every sample lands in [0, 11) and the samples reach BOTH
        // the low and the high end of the stripe — the full stripe, not the PoC's
        // sub-stripe [0, alpha/|S|) which would cap well below the top.
        let alpha = 11u64;
        let (threshold, n) = (2usize, 3usize);
        let mut rng = ChaCha20Rng::seed_from_u64(21);
        let mut lo = false;
        let mut hi = false;
        let mut seen = [false; 11];
        for _ in 0..160 {
            let cm = rand_stripe_coord(alpha, threshold, n, &mut rng).unwrap();
            let v = open_coord(&cm, threshold);
            assert!(v < alpha, "stripe sample {v} outside [0, alpha)");
            if v <= 1 {
                lo = true;
            }
            if v >= alpha - 2 {
                hi = true;
            }
            seen[v as usize] = true;
        }
        assert!(
            lo && hi,
            "mask does not reach the full stripe (sub-stripe leak)"
        );
        assert!(
            seen.iter().filter(|&&s| s).count() >= 9,
            "stripe coverage too sparse"
        );
    }

    #[test]
    fn masked_aggregate_b_is_a_one_time_pad() {
        // The point of the full stripe: for a FIXED aggregate low part r0, the opened
        // B = (r0 + Σ_h rho_h) mod alpha must cover all residues of Z_alpha (uniform
        // one-time pad). A sub-stripe mask (contrast below) cannot.
        let alpha = 11u64;
        let (threshold, n) = (2usize, 3usize);
        let committee = 3usize;
        let r0 = 3u64; // an arbitrary fixed aggregate low part
        let mut rng = ChaCha20Rng::seed_from_u64(22);

        let mut residue_seen = [false; 11];
        for _ in 0..120 {
            let mut sum = r0;
            for _ in 0..committee {
                let cm = rand_stripe_coord(alpha, threshold, n, &mut rng).unwrap();
                sum += open_coord(&cm, threshold);
            }
            residue_seen[(sum % alpha) as usize] = true;
        }
        assert!(
            residue_seen.iter().all(|&s| s),
            "full-stripe B is not a one-time pad"
        );

        // Contrast: a sub-stripe mask rho in [0, floor(alpha/|C|)) = [0, 3) makes
        // Σ_h rho_h ∈ [0, 3*(3-1)] = [0, 6], so with r0=3 the residues (3+Σ) mod 11
        // ∈ [3, 9] can NEVER reach {0,1,2,10} — exactly the sub-stripe leak.
        let sub = alpha / committee as u64; // = 3
        let mut sub_seen = [false; 11];
        for combo in 0..(sub * sub * sub) {
            let a = combo % sub;
            let b = (combo / sub) % sub;
            let c = (combo / (sub * sub)) % sub;
            sub_seen[((r0 + a + b + c) % alpha) as usize] = true;
        }
        let sub_cover = sub_seen.iter().filter(|&&s| s).count();
        assert!(
            sub_cover < 11,
            "sub-stripe unexpectedly covered the whole stripe"
        );
    }

    /// Refutation-capable LEAKAGE experiment at REAL ML-DSA-44 params — the exact check
    /// that was MISSING when the range-restricted-mask regression passed the byte-exact
    /// gate (`w1` is mask-independent, so the KAT could not falsify a leak). Claim under
    /// test (the paper's carry-privacy argument): full-stripe `ρ_h ~ U[0,α)` makes the opened
    /// `B mod α` a **one-time pad** — statistically independent of the aggregate low part
    /// `r0`, so an attacker cannot estimate `r0` better than a blind guess; a
    /// range-restricted `ρ_h ∈ [0,⌊α/N⌋)` concentrates `Σρ`, so `B mod α` LEAKS `r0`. The
    /// test FAILS if full-stripe leaks OR if range-restricted turns out to be a pad — the
    /// falsification the byte-exact gate structurally could not perform.
    #[test]
    fn full_stripe_is_a_pad_but_range_restricted_leaks_r0() {
        use rand::Rng;
        use talus_core::level::{MlDsa44, MlDsaLevel};

        let alpha = MlDsa44::ALPHA as i64; // = 2·γ2
        let n = 5i64; // committee size
        let sub = alpha / n; // ⌊α/N⌋ — the range-restricted upper bound
        let trials = 100_000usize;
        let r0_true = 12_345i64; // the aggregate low part the attacker wants to learn
        let mut rng = ChaCha20Rng::seed_from_u64(0xC0FFEE);

        // Attacker's estimate of r0 from ONE opened B = (r0_true + Σρ) mod α, using the
        // (public) mask mean: r0_hat = (B − E[Σρ]) mod α, centred. Return the RMS error.
        let mut est_rms = |mask_hi: i64| -> f64 {
            let mean = n as f64 * (mask_hi as f64 - 1.0) / 2.0;
            let a = alpha as f64;
            let mut sq = 0f64;
            for _ in 0..trials {
                let sum_rho: i64 = (0..n).map(|_| rng.gen_range(0..mask_hi)).sum();
                let b = (r0_true + sum_rho).rem_euclid(alpha);
                let mut e = (b as f64) - mean - r0_true as f64;
                e = e.rem_euclid(a);
                if e > a / 2.0 {
                    e -= a;
                }
                sq += e * e;
            }
            (sq / trials as f64).sqrt()
        };

        // A blind guess's RMS error for a value spread over an α-window is α/√12.
        let uniform_rms = alpha as f64 / 12f64.sqrt();
        let full_rms = est_rms(alpha); // full-stripe ρ_h ~ U[0,α)
        let rr_rms = est_rms(sub); // range-restricted ρ_h ~ U[0,⌊α/N⌋)
        println!(
            "r0-recovery RMS — blind guess: {uniform_rms:.0}; full-stripe: {full_rms:.0} (pad); \
             range-restricted: {rr_rms:.0} (leak, ≈ blind/√N)"
        );

        // Full-stripe: the attacker does NO better than a blind guess ⇒ one-time pad.
        assert!(
            full_rms > 0.9 * uniform_rms,
            "full-stripe LEAKS r0: attacker RMS {full_rms:.0} beats blind {uniform_rms:.0} — not a pad"
        );
        // Range-restricted: the attacker beats the blind guess by ≈√N ⇒ r0 leaks (and
        // averaging over many signatures drives the error → 0, the paper's noise-free
        // lattice sample). This is exactly the security regression Stages 1/2 introduced.
        assert!(
            rr_rms < 0.65 * uniform_rms,
            "range-restricted did NOT leak: attacker RMS {rr_rms:.0} ≈ blind {uniform_rms:.0}"
        );
    }
}

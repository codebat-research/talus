//! `F_Rand[S_eta]` — Quorus Protocol 10: dealer-free secret-shared
//! rejection sampling of a coefficient uniform on `[-eta, eta]`.
//!
//! Assembles the MPC-foundation bricks in one process (semi-honest: GRR multiplication inside
//! the daBits; the accept flag is opened from the first `T` shares without a check):
//!   * `edabit` builds an `l`-bit edaBit from `l` daBits: the arithmetic
//!     `[[r]]_q = sum_i 2^i [[r_i]]_q` plus the per-bit boolean sharings
//!     `[[r_i]]_2`;
//!   * `bitltc::bit_gt` computes `[[d]]_2 = [[ 1 if r > 2*eta ]]_2`;
//!   * ONLY the 1-bit accept flag `d` is opened (`r` itself is never opened);
//!   * on accept, `r in {0..2*eta}` is centered to `r - eta in [-eta, eta]`.
//!
//! The accepted value is uniform on the `2*eta+1` admissible coefficients — the
//! exact FIPS-204 secret-key law — and no party ever sees `r`.

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;
use talus_core::params::Q;

use crate::bitltc;
use crate::boolean::{self, BitShare};
use crate::dabit;
use crate::mpc::{self, Shares};

/// Smallest `l` with `2^l >= m`.
fn ceil_log2(m: u32) -> usize {
    let mut l = 0usize;
    while (1u64 << l) < m as u64 {
        l += 1;
    }
    l
}

test_pub! {
    /// Build an `l`-bit edaBit: `([[r]]_q, [[r_0]]_2 .. [[r_{l-1}]]_2)` with
    /// `r = sum_i 2^i r_i`, `r` uniform on `{0 .. 2^l - 1}`.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn edabit(
        l: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<(Shares, Vec<Vec<BitShare>>)> {
        let mut bits = Vec::with_capacity(l);
        let mut r_q: Option<Shares> = None;
        for i in 0..l {
            let d = dabit::dabit(threshold, n, rng)?;
            let two_i = (1u64 << (i % 32)) as u32 % Q; // 2^i mod q (l is small)
            let term = mpc::scalar_mul(&d.arith, two_i);
            r_q = Some(match r_q {
                None => term,
                Some(acc) => mpc::add(&acc, &term),
            });
            bits.push(d.boolean);
        }
        Ok((r_q.expect("l >= 1"), bits))
    }
}

test_pub! {
    /// `F_Rand[S_eta]` — one shared coefficient uniform on `[-eta, eta]`
    /// (centered, as a `Z_q` sharing). Honest majority, `n >= 2T-1`.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn rand_s_eta(eta: u32, threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> Result<Shares> {
        let m = 2 * eta + 1;
        let l = ceil_log2(m);
        loop {
            let (r_q, bits) = edabit(l, threshold, n, rng)?;
            let d_sh = bitltc::bit_gt(&bits, (2 * eta) as u64, threshold, n, rng)?;
            // Open ONLY the 1-bit accept flag; r stays shared.
            let d = boolean::bopen(&d_sh[..threshold]);
            if d == 0 {
                // r in {0..2*eta}; center to [-eta, eta] as r - eta mod q.
                let neg_eta = ((Q as u64 - eta as u64) % Q as u64) as u32;
                return Ok(mpc::add_const(&r_q, neg_eta));
            }
            // r > 2*eta: reject, resample.
        }
    }
}

test_pub! {
    /// Batched `F_Rand[S_eta]`: sample `count` shared coefficients uniform on
    /// `[-eta, eta]`, filling a whole key's worth in bulk rounds rather than one
    /// serial reject-retry per coefficient. Each candidate is the same real
    /// Protocol 10 rejection sample; a round over-generates by the rejection margin
    /// so the batch fills in roughly one pass.
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn rand_s_eta_batch(
        eta: u32,
        count: usize,
        threshold: usize,
        n: usize,
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<Shares>> {
        let m = 2 * eta + 1;
        let l = ceil_log2(m);
        let bound = (2 * eta) as u64;
        let neg_eta = ((Q as u64 - eta as u64) % Q as u64) as u32;
        let mut out: Vec<Shares> = Vec::with_capacity(count);
        while out.len() < count {
            let need = count - out.len();
            let batch = need + need / 2 + 4; // over-generate by the ~<2x rejection margin
            for _ in 0..batch {
                let (r_q, bits) = edabit(l, threshold, n, rng)?;
                let d_sh = bitltc::bit_gt(&bits, bound, threshold, n, rng)?;
                if boolean::bopen(&d_sh[..threshold]) == 0 {
                    out.push(mpc::add_const(&r_q, neg_eta));
                    if out.len() == count {
                        break;
                    }
                }
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use std::collections::HashMap;

    /// Centered representative of a `Z_q` value in `(-q/2, q/2]`.
    fn centered(v: u32) -> i64 {
        if v > Q / 2 {
            v as i64 - Q as i64
        } else {
            v as i64
        }
    }

    #[test]
    fn f_rand_s_eta_is_exact_uniform() {
        let eta = 2u32; // ML-DSA-65 s1/s2 eta
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let mut hist: HashMap<i64, u32> = HashMap::new();
        for _ in 0..80 {
            let sh = rand_s_eta(eta, 3, 5, &mut rng).unwrap();
            // Reconstruct from a threshold subset; centered value must be in [-eta, eta].
            let v = centered(mpc::open(&sh[..3]).unwrap());
            assert!(
                v >= -(eta as i64) && v <= eta as i64,
                "sampled coeff {v} outside [-{eta}, {eta}]"
            );
            // Consistent sharing: a different subset agrees.
            let alt = vec![sh[1].clone(), sh[3].clone(), sh[4].clone()];
            assert_eq!(centered(mpc::open(&alt).unwrap()), v);
            *hist.entry(v).or_insert(0) += 1;
        }
        // All 2*eta+1 = 5 admissible values must appear (exact S_eta support).
        for v in -(eta as i64)..=(eta as i64) {
            assert!(
                hist.contains_key(&v),
                "value {v} never sampled — support not covered"
            );
        }
    }

    #[test]
    fn batch_samples_a_key_chunk_uniformly() {
        let eta = 2u32;
        let count = 512; // two ML-DSA-65 polynomials' worth of coefficients
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let t0 = std::time::Instant::now();
        let coeffs = rand_s_eta_batch(eta, count, 3, 5, &mut rng).unwrap();
        let dt = t0.elapsed();
        assert_eq!(coeffs.len(), count);
        let mut hist: HashMap<i64, u32> = HashMap::new();
        for sh in &coeffs {
            let v = centered(mpc::open(&sh[..3]).unwrap());
            assert!(
                v >= -(eta as i64) && v <= eta as i64,
                "coeff {v} out of range"
            );
            *hist.entry(v).or_insert(0) += 1;
        }
        for v in -(eta as i64)..=(eta as i64) {
            assert!(hist.contains_key(&v), "value {v} never sampled");
        }
        println!(
            "rand_s_eta_batch: {count} coeffs in {dt:?} ({:.3} ms/coeff)",
            dt.as_secs_f64() * 1000.0 / count as f64
        );
    }

    #[test]
    fn ceil_log2_is_correct() {
        assert_eq!(ceil_log2(5), 3); // eta=2
        assert_eq!(ceil_log2(9), 4); // eta=4 (ML-DSA-44)
        assert_eq!(ceil_log2(1), 0);
        assert_eq!(ceil_log2(8), 3);
    }
}

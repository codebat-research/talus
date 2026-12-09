//! daBits — a random bit shared consistently in BOTH `GF(2^8)` (boolean) and
//! `Z_q` (arithmetic). The building block of `F_edabits` (an `l`-bit edaBit is
//! `l` daBits) used by `F_Rand`/Protocol 10 and the CEF.
//!
//! Real construction (honest-majority, semi-honest core): every party samples a
//! random bit `b_h` and shares it both ways; the combined bit is
//! `b = XOR_h b_h`. The boolean form folds with a free XOR; the arithmetic form
//! folds with the arithmetic XOR identity `a XOR b = a + b - 2ab`, whose product
//! is a REAL GRR multiplication over `Z_q` (no triples). Because each honest
//! party shares the same sampled bit in both forms, the two outputs encode the
//! same value by construction.
//!
//! The library does not implement the cut-and-choose check of `F_edabits`; these daBits are
//! semi-honest. The networked harness has its own checked daBit generator.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::{self, BitShare};
use crate::mpc::{self, Shares};

/// A daBit: the same random bit as `([[b]]_2, [[b]]_q)`.
pub struct DaBit {
    /// Boolean sharing over `GF(2^8)`.
    pub boolean: Vec<BitShare>,
    /// Arithmetic sharing over `Z_q`.
    pub arith: Shares,
}

test_pub! {
    /// Generate one daBit (honest-majority, `n >= 2T-1`).
    /// TEST-ONLY outside this crate: it takes the caller's random generator, so it is public only in a
    /// test build (`test_pub!`, feature `test-deterministic`) and crate-private otherwise.
    pub fn dabit(threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> Result<DaBit> {
        let mut bool_acc: Option<Vec<BitShare>> = None;
        let mut arith_acc: Option<Shares> = None;

        for _ in 0..n {
            let b_h = (rng.gen::<u8>() & 1) as u32; // this party's random bit
            let bs = boolean::bshare(b_h as u8, threshold, n, rng)?;
            let seed = rng.gen::<u64>();
            let ars = mpc::share_scalar(b_h, threshold, n, ChaCha20Rng::seed_from_u64(seed))?;

            bool_acc = Some(match bool_acc {
                None => bs,
                Some(acc) => boolean::bxor(&acc, &bs), // XOR = add in char 2
            });
            arith_acc = Some(match arith_acc {
                None => ars,
                Some(acc) => {
                    // acc XOR ars, arithmetically: acc + ars - 2*(acc*ars).
                    let prod = mpc::mul(&acc, &ars, threshold, rng)?;
                    let sum = mpc::add(&acc, &ars);
                    mpc::sub(&sum, &mpc::scalar_mul(&prod, 2))
                }
            });
        }

        Ok(DaBit {
            boolean: bool_acc.expect("n >= 1"),
            arith: arith_acc.expect("n >= 1"),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dabit_forms_agree_on_the_same_bit() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let mut saw0 = false;
        let mut saw1 = false;
        for _ in 0..40 {
            let d = dabit(3, 5, &mut rng).unwrap();
            let b_bool = boolean::bopen(&d.boolean[..3]) as u32;
            let b_arith = mpc::open(&d.arith[..3]).unwrap();
            assert!(b_bool <= 1, "boolean form is not a bit: {b_bool}");
            assert_eq!(
                b_bool, b_arith,
                "daBit forms disagree ({b_bool} != {b_arith})"
            );
            // Consistent sharings: a different subset agrees too.
            let alt_b = [d.boolean[1], d.boolean[3], d.boolean[4]];
            let alt_a = vec![d.arith[1].clone(), d.arith[3].clone(), d.arith[4].clone()];
            assert_eq!(boolean::bopen(&alt_b) as u32, b_bool);
            assert_eq!(mpc::open(&alt_a).unwrap(), b_arith);
            if b_bool == 0 {
                saw0 = true;
            } else {
                saw1 = true;
            }
        }
        assert!(saw0 && saw1, "daBit bit never varied over 40 samples");
    }
}

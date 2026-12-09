//! Boolean adder + `Σ_h ρ_h` tree on the authenticated Beaver AND
//! (the CEF's carry-save-adder tree).
//!
//! The CEF needs the boolean-shared sum `Σ_h ρ_h` of the `|C|` full-stripe masks.
//! The paper computes it with a `4:2` carry-save-adder tree so carries defer across
//! `⌈log2|C|⌉` rounds; this module builds the same value with authenticated ripple
//! adders. Both compute the identical `Σ_h ρ_h` with the identical authenticated
//! ANDs — the carry-save form is a round-latency optimization that changes neither
//! the value nor the security (which is what this reference certifies). The resolved
//! sum `[Σ_h ρ_h]_2` is exactly the `(S,C)` output's value `S+C`.
//!
//! Every carry bit comes from a Beaver AND with consistency-checked openings (a wrong opening
//! share aborts; no attribution). Wrong inputs and wrong unopened output shares are not
//! detected here. The operand bits and all intermediate carries stay boolean-shared and are
//! never opened.

use rand_chacha::ChaCha20Rng;
use talus_core::error::Result;

use crate::boolean::{self, bshare, BitShare};
use crate::cef_and::{authenticated_and, gen_and_triple};

/// One boolean-shared bit (degree-`(T-1)`), as the `n` party shares.
pub type SharedBit = Vec<BitShare>;
/// A boolean-shared non-negative integer, least-significant bit first.
pub type SharedInt = Vec<SharedBit>;

/// Authenticated AND with a fresh Beaver triple (pairwise-seed PRSS per gate).
pub(crate) fn and_gate(
    x: &SharedBit,
    y: &SharedBit,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedBit> {
    let t = gen_and_triple(threshold, n, rng)?;
    authenticated_and(x, y, &t, threshold)
}

/// A degree-`(T-1)` sharing of the public constant bit `0`.
pub(crate) fn zero_bit(threshold: usize, n: usize, rng: &mut ChaCha20Rng) -> Result<SharedBit> {
    bshare(0, threshold, n, rng)
}

/// Full adder on shares: returns `(sum, cout)` with `sum = a⊕b⊕cin` (free) and
/// `cout = (a∧b) ⊕ (cin∧(a⊕b))` (two authenticated ANDs). The two carry terms are
/// disjoint, so their XOR is the majority carry.
fn full_adder(
    a: &SharedBit,
    b: &SharedBit,
    cin: &SharedBit,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<(SharedBit, SharedBit)> {
    let axb = boolean::bxor(a, b);
    let sum = boolean::bxor(&axb, cin);
    let ab = and_gate(a, b, threshold, n, rng)?;
    let cin_axb = and_gate(cin, &axb, threshold, n, rng)?;
    let cout = boolean::bxor(&ab, &cin_axb);
    Ok((sum, cout))
}

/// Add two LSB-first boolean-shared integers by ripple carry. Output length is
/// `max(|x|,|y|) + 1` (the final carry-out is the top bit). Shorter operands are
/// zero-padded with a shared public `0`.
pub fn add_bits(
    x: &SharedInt,
    y: &SharedInt,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    let len = x.len().max(y.len());
    let zero = zero_bit(threshold, n, rng)?;
    let mut carry = zero_bit(threshold, n, rng)?;
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..len {
        let xi = if i < x.len() { &x[i] } else { &zero };
        let yi = if i < y.len() { &y[i] } else { &zero };
        let (s, c) = full_adder(xi, yi, &carry, threshold, n, rng)?;
        out.push(s);
        carry = c;
    }
    out.push(carry);
    Ok(out)
}

/// Sum a list of LSB-first boolean-shared integers by a balanced tree of
/// [`add_bits`]. Returns `[Σ values]_2`. For the CEF this is `[Σ_h ρ_h]_2` from the
/// `|C|` mask bit-vectors (`⌈log2|C|⌉` adder rounds, every carry authenticated).
pub fn sum_tree(
    values: &[SharedInt],
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<SharedInt> {
    assert!(!values.is_empty(), "sum_tree: empty input");
    let mut layer: Vec<SharedInt> = values.to_vec();
    while layer.len() > 1 {
        let mut next: Vec<SharedInt> = Vec::with_capacity(layer.len().div_ceil(2));
        let mut i = 0;
        while i < layer.len() {
            if i + 1 < layer.len() {
                next.push(add_bits(&layer[i], &layer[i + 1], threshold, n, rng)?);
                i += 2;
            } else {
                next.push(layer[i].clone());
                i += 1;
            }
        }
        layer = next;
    }
    Ok(layer.into_iter().next().unwrap())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boolean::bopen;
    use rand::SeedableRng;

    /// Share a known integer `v` as `width` LSB-first boolean-shared bits.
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

    /// Reconstruct a boolean-shared integer (test-only open).
    fn open_int(bits: &SharedInt, threshold: usize) -> u64 {
        bits.iter()
            .enumerate()
            .map(|(i, b)| (bopen(&b[..threshold]) as u64) << i)
            .sum()
    }

    #[test]
    fn full_adder_matches_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        for a in 0u8..=1 {
            for b in 0u8..=1 {
                for cin in 0u8..=1 {
                    let mut rng = ChaCha20Rng::seed_from_u64(1);
                    let sa = bshare(a, threshold, n, &mut rng).unwrap();
                    let sb = bshare(b, threshold, n, &mut rng).unwrap();
                    let sc = bshare(cin, threshold, n, &mut rng).unwrap();
                    let (s, co) = full_adder(&sa, &sb, &sc, threshold, n, &mut rng).unwrap();
                    let got =
                        bopen(&s[..threshold]) as u64 + ((bopen(&co[..threshold]) as u64) << 1);
                    assert_eq!(
                        got,
                        (a + b + cin) as u64,
                        "full adder wrong a={a} b={b} cin={cin}"
                    );
                }
            }
        }
    }

    #[test]
    fn add_bits_matches_plaintext() {
        let (threshold, n) = (2usize, 3usize);
        let width = 6usize;
        let cases = [(0u64, 0u64), (1, 1), (13, 27), (63, 63), (40, 5), (31, 32)];
        for (idx, &(x, y)) in cases.iter().enumerate() {
            let mut rng = ChaCha20Rng::seed_from_u64(50 + idx as u64);
            let xs = share_int(x, width, threshold, n, &mut rng);
            let ys = share_int(y, width, threshold, n, &mut rng);
            let s = add_bits(&xs, &ys, threshold, n, &mut rng).unwrap();
            assert_eq!(open_int(&s, threshold), x + y, "add wrong {x}+{y}");
        }
    }

    #[test]
    fn sum_tree_equals_sum_of_rho() {
        // The adder-tree output: [Σ_h ρ_h]_2 reconstructs to Σ_h ρ_h, for |C| masks.
        let (threshold, n) = (3usize, 5usize);
        let width = 5usize; // ρ_h in [0, 32)
        let rho = [21u64, 7, 30, 14, 25]; // |C| = 5
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        let shares: Vec<SharedInt> = rho
            .iter()
            .map(|&v| share_int(v, width, threshold, n, &mut rng))
            .collect();
        let s = sum_tree(&shares, threshold, n, &mut rng).unwrap();
        assert_eq!(
            open_int(&s, threshold),
            rho.iter().sum::<u64>(),
            "Σρ_h wrong"
        );
    }

    #[test]
    fn a_corrupt_carry_and_is_detected() {
        // Authentication propagates through the tree: a corrupt opening share in one
        // operand is caught by the authenticated AND inside the adder.
        let (threshold, n) = (2usize, 3usize);
        let width = 4usize;
        let mut rng = ChaCha20Rng::seed_from_u64(88);
        let mut x = share_int(9, width, threshold, n, &mut rng);
        let y = share_int(6, width, threshold, n, &mut rng);
        // Corrupt party 3's share of bit 0 of x (index 2 => "extra" beyond T=2 base).
        x[0][2].value ^= 0x33;
        let err = add_bits(&x, &y, threshold, n, &mut rng).unwrap_err();
        assert!(
            matches!(err, talus_core::error::TalusError::InconsistentShares(3)),
            "expected InconsistentShares(3), got {err:?}"
        );
    }
}

//! Bit arithmetic on a [`LaneCircuit`]: adders, subtractors, comparisons with a public bound.
//!
//! **What.** Gadgets on [`Word`]s, that is little-endian vectors of bit wires (each lane holds
//! 0 or 1): addition, subtraction with borrow, multiplication by a public constant, the
//! comparison `[v > bound]` with a public bound, and the AND of many bits.
//!
//! **How to use.** Call them on a circuit whose input words carry bits. The gadgets do not
//! check that inputs are bits; on non-bit inputs the outputs are meaningless.
//!
//! **How it works.** Bits live in F_q, so `a XOR b = a + b - 2ab` and `NOT a = 1 - a`, and a
//! sum of mutually exclusive events is their OR. Every product of two shared wires is one Beaver
//! product per lane; the comments of each gadget count them, since the product count fixes the
//! triples a caller allocates and the round count fixes the message flow.

use super::checked_open::Q;
use super::lanes::{LaneCircuit, Multiplier, Wire, Word};
use super::ProtocolError;

/// The widest word [`LaneCircuit::bit_gt`] accepts: the bound is a `u64` and the gadget shifts
/// it by the word width.
const MAX_COMPARISON_BITS: usize = 63;

impl<M: Multiplier> LaneCircuit<M> {
    /// The sum and carry of the bits `a + b + cin`, with two products: `ab` and
    /// `cin (a XOR b)`. The carry `ab + cin (a XOR b)` is an OR of exclusive events.
    pub async fn full_adder(
        &mut self,
        a: &Wire,
        b: &Wire,
        cin: &Wire,
    ) -> Result<(Wire, Wire), ProtocolError> {
        let ab = self.mul(a, b).await?;
        let a_xor_b = self.combine(&[(1, a), (1, b), (Q - 2, &ab)], 0);
        let carry_in_and = self.mul(cin, &a_xor_b).await?;
        let sum = self.combine(&[(1, &a_xor_b), (1, cin), (Q - 2, &carry_in_and)], 0);
        let carry = self.combine(&[(1, &ab), (1, &carry_in_and)], 0);
        Ok((sum, carry))
    }

    /// `x + y` as a word one bit wider than the longer input (ripple-carry; missing high bits
    /// are 0).
    pub async fn add_bits(&mut self, x: &Word, y: &Word) -> Result<Word, ProtocolError> {
        let zero = self.constant(0);
        let len = x.len().max(y.len());
        let mut carry = zero.clone();
        let mut out = Vec::with_capacity(len + 1);
        for i in 0..len {
            let xi = x.get(i).unwrap_or(&zero).clone();
            let yi = y.get(i).unwrap_or(&zero).clone();
            let (sum, next_carry) = self.full_adder(&xi, &yi, &carry).await?;
            out.push(sum);
            carry = next_carry;
        }
        out.push(carry);
        Ok(out)
    }

    /// The sum of all `values`, added pairwise in a balanced tree (an odd word moves up a
    /// level unchanged). Fails with [`ProtocolError::Shape`] on an empty input.
    pub async fn sum_tree(&mut self, values: &[Word]) -> Result<Word, ProtocolError> {
        if values.is_empty() {
            return Err(ProtocolError::Shape("sum_tree: empty input".into()));
        }
        let mut layer: Vec<Word> = values.to_vec();
        while layer.len() > 1 {
            let mut next = Vec::with_capacity(layer.len().div_ceil(2));
            for pair in layer.chunks(2) {
                match pair {
                    [a, b] => next.push(self.add_bits(a, b).await?),
                    [odd] => next.push(odd.clone()),
                    _ => unreachable!("chunks(2) yields one or two words"),
                }
            }
            layer = next;
        }
        Ok(layer.remove(0))
    }

    /// The difference and borrow of the bits `x - y - bin`, with two products: `y bin` and
    /// `x (y XOR bin)`. The borrow `(NOT x)(y XOR bin) + y bin` is an OR of exclusive events.
    pub async fn full_subtractor(
        &mut self,
        x: &Wire,
        y: &Wire,
        bin: &Wire,
    ) -> Result<(Wire, Wire), ProtocolError> {
        let y_and_bin = self.mul(y, bin).await?;
        let y_xor_bin = self.combine(&[(1, y), (1, bin), (Q - 2, &y_and_bin)], 0);
        let x_and = self.mul(x, &y_xor_bin).await?;
        let diff = self.combine(&[(1, x), (1, &y_xor_bin), (Q - 2, &x_and)], 0);
        let borrow = self.combine(&[(1, &y_xor_bin), (Q - 1, &x_and), (1, &y_and_bin)], 0);
        Ok((diff, borrow))
    }

    /// `x - y` modulo `2^len` (`len` the longer input's width) and the final borrow, which is
    /// 1 exactly when `x < y`.
    pub async fn sub_borrow(&mut self, x: &Word, y: &Word) -> Result<(Word, Wire), ProtocolError> {
        let zero = self.constant(0);
        let len = x.len().max(y.len());
        let mut borrow = zero.clone();
        let mut diff = Vec::with_capacity(len);
        for i in 0..len {
            let xi = x.get(i).unwrap_or(&zero).clone();
            let yi = y.get(i).unwrap_or(&zero).clone();
            let (d, next_borrow) = self.full_subtractor(&xi, &yi, &borrow).await?;
            diff.push(d);
            borrow = next_borrow;
        }
        Ok((diff, borrow))
    }

    /// `x - y` modulo `2^len`, without the borrow.
    pub async fn sub_bits(&mut self, x: &Word, y: &Word) -> Result<Word, ProtocolError> {
        Ok(self.sub_borrow(x, y).await?.0)
    }

    /// `v * k` for a public constant `k`: one shifted copy of `k` per bit of `v` (bit i of the
    /// copy is `v_i` where `k << i` has a one), summed with [`LaneCircuit::sum_tree`].
    pub async fn mul_const(&mut self, v: &Word, k: u64) -> Result<Word, ProtocolError> {
        let zero = self.constant(0);
        let mut terms: Vec<Word> = Vec::new();
        for (i, bit) in v.iter().enumerate() {
            let shifted = (k as u128) << i;
            if shifted == 0 {
                continue;
            }
            let width = (u128::BITS - shifted.leading_zeros()) as usize;
            let term = (0..width)
                .map(|j| {
                    if (shifted >> j) & 1 == 1 {
                        bit.clone()
                    } else {
                        zero.clone()
                    }
                })
                .collect();
            terms.push(term);
        }
        if terms.is_empty() {
            return Ok(vec![zero]);
        }
        self.sum_tree(&terms).await
    }

    /// The bit `[v > bound]` for a public `bound` that fits the width of `v`.
    ///
    /// Let `eq_j = [v_j = bound_j]` (that is `v_j` where bound bit `j` is 1 and `NOT v_j`
    /// where it is 0) and `E_i = prod_{j >= i} eq_j`. Then `v > bound` exactly when, for some
    /// `i` where the bound has a 0, `v_i = 1` and every higher bit agrees with the bound. That
    /// event is `E_{i+1} - E_i`, and the events for different `i` are exclusive, so the result
    /// is their sum. The products `E_j` are formed from the top bit down to the lowest zero of
    /// the bound, one product (and one round) each.
    ///
    /// Fails with [`ProtocolError::Shape`] if the width is 0 or above 63 or the bound does not
    /// fit the width.
    pub async fn bit_gt(&mut self, v: &Word, bound: u64) -> Result<Wire, ProtocolError> {
        let width = v.len();
        if !(1..=MAX_COMPARISON_BITS).contains(&width) || (bound >> width) != 0 {
            return Err(ProtocolError::Shape(format!(
                "bit_gt: bound {bound} does not fit {width} bits"
            )));
        }
        let bound_bit = |i: usize| (bound >> i) & 1;
        let zeros: Vec<usize> = (0..width).filter(|&i| bound_bit(i) == 0).collect();
        let Some(&lowest_zero) = zeros.first() else {
            return Ok(self.constant(0));
        };
        // prefix[j] = E_j = prod_{i >= j} eq_i, for j from `width` (the empty product) down to
        // the lowest zero of the bound.
        let mut prefix: Vec<Option<Wire>> = vec![None; width + 1];
        prefix[width] = Some(self.constant(1));
        for j in (lowest_zero..width).rev() {
            let eq = if bound_bit(j) == 1 {
                v[j].clone()
            } else {
                self.not(&v[j])
            };
            let above = prefix[j + 1].clone().expect("set in the previous step");
            prefix[j] = Some(self.mul(&above, &eq).await?);
        }
        let mut terms: Vec<(u64, Wire)> = Vec::with_capacity(2 * zeros.len());
        for &i in &zeros {
            terms.push((1, prefix[i + 1].clone().expect("set above")));
            terms.push((Q - 1, prefix[i].clone().expect("set above")));
        }
        let term_refs: Vec<(u64, &Wire)> = terms.iter().map(|(c, w)| (*c, w)).collect();
        Ok(self.combine(&term_refs, 0))
    }

    /// The bit `[v >= c]` for a public `c`: constant 1 for `c = 0`, else `[v > c - 1]`.
    pub async fn geq_const(&mut self, v: &Word, c: u64) -> Result<Wire, ProtocolError> {
        if c == 0 {
            return Ok(self.constant(1));
        }
        self.bit_gt(v, c - 1).await
    }

    /// The AND of all `bits`, in a balanced tree: one round per level, all products of a level
    /// together (an odd bit moves up a level unchanged).
    pub async fn and_tree(&mut self, bits: &[Wire]) -> Result<Wire, ProtocolError> {
        let mut layer = bits.to_vec();
        while layer.len() > 1 {
            let (pair_slots, rest) = layer.as_chunks::<2>();
            let pairs: Vec<(&Wire, &Wire)> = pair_slots.iter().map(|[a, b]| (a, b)).collect();
            let odd = rest.first().cloned();
            let mut next = self.mul_many(&pairs).await?;
            next.extend(odd);
            layer = next;
        }
        Ok(layer.remove(0))
    }
}

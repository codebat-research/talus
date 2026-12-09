//! The clearance bit of each coefficient and the aggregate accept bit (paper: preprocessing,
//! clearance filter).
//!
//! **What.** A nonce entry is used only if every coefficient of `W = A y` lies far enough from
//! a rounding boundary of `HighBits` that the signature's `HighBits(A z - c t)` equals `w1`:
//! FIPS 204's low-bits check `|r0| < gamma2 - beta`. [`lane_pass`] computes a shared bit per
//! coefficient that is 1 exactly when that holds; [`accept_bit`] ANDs the bits of all
//! coefficients and opens only that one bit.
//!
//! **How to use.** After [`super::decompose::convert`], call [`lane_pass`] on the same circuit
//! with its output, check with
//! [`LaneCircuit::check_all_triples_used`](super::lanes::LaneCircuit::check_all_triples_used)
//! that the circuit used exactly the triples allocated for it
//! ([`products_per_lane`] per lane), then call [`accept_bit`] with [`tree_triples`] fresh
//! triples. The rounds come from a [`RoundPlan`].
//!
//! **How it works.** The decomposition returns `x = W mod alpha` instead of the centred
//! `r0`. For `x <= gamma2`, `r0 = x`; above, `r0 = x - alpha`. So `|r0| < gamma2 - beta`
//! becomes `x < gamma2 - beta` or `x > gamma2 + beta`, two comparisons with public bounds whose
//! results are exclusive and are combined by XOR. In FIPS 204's special case
//! `W - r0 = q - 1` the low part is `r0 - 1` and `w1 = 0`; then `x = gamma2 + beta + 1` passes
//! the comparison although `|r0 - 1| = gamma2 - beta` does not pass the check. A correction
//! term removes exactly that case: the AND of `[x = gamma2 + beta + 1]` and `[w1 = 0]`. The
//! code is the same for both `gamma2` of FIPS 204: `x` has 19 bits at `(q - 1) / 32` and 18 at
//! `(q - 1) / 88`, and `gamma2 + beta + 1` fits that width at every level (262 085 at
//! ML-DSA-65, 262 009 at ML-DSA-87, 95 311 at ML-DSA-44), so the correction runs at every level.

use super::checked_open::{open_checked, Triple};
use super::decompose::Decomposition;
use super::lanes::{run_ready, BeaverMultiplier, ClearMultiplier, LaneCircuit, Multiplier, Wire};
use super::{Ctx, ProtocolError};
use crate::transport::{Round, Transport};

/// Where the rounds of decomposition, clearance and the accept bit start. Each part uses
/// consecutive rounds from its start, so the parts must not overlap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundPlan {
    /// First round of the decomposition and clearance circuit.
    pub circuit: Round,
    /// First round of the AND tree over the lanes.
    pub tree: Round,
    /// The round that opens the accept bit.
    pub accept: Round,
}

impl RoundPlan {
    /// The round layout of the networked signing run (conversion and clearance in step 6 of
    /// the run, `docs/ARCHITECTURE.md`); the golden transcript of that run pins these numbers.
    pub const NETWORKED_RUN: RoundPlan = RoundPlan {
        circuit: 1_400_000_000,
        tree: 1_450_000_000,
        accept: 1_460_000_000,
    };
}

/// The accept bit and the rounds its AND tree used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Accept {
    /// 1 if every coefficient passed the clearance test, else 0.
    pub value: u64,
    /// Rounds of the AND tree (the opening is one more).
    pub tree_rounds: u64,
}

/// The shared clearance bit of every lane: 1 exactly when FIPS 204's `|r0| < gamma2 - beta`
/// holds for the decomposed coefficient. See the module documentation.
pub async fn lane_pass<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    decomposition: &Decomposition,
    gamma2: u64,
    beta: u64,
) -> Result<Wire, ProtocolError> {
    let x = &decomposition.low;
    let at_least_lower = circuit.geq_const(x, gamma2 - beta).await?;
    let below_lower = circuit.not(&at_least_lower);
    let above_upper = circuit.geq_const(x, gamma2 + beta + 1).await?;
    let passes_comparison = circuit.xor(&below_lower, &above_upper).await?;
    let corner = gamma2 + beta + 1;
    if x.len() < u64::BITS as usize && (corner >> x.len()) != 0 {
        return Ok(passes_comparison);
    }
    let corner_case = corner_case(circuit, decomposition, corner).await?;
    let wrongly_passed = circuit.mul(&passes_comparison, &corner_case).await?;
    circuit.xor(&passes_comparison, &wrongly_passed).await
}

/// The bit `[x = corner] AND [w1 = 0]`, as the AND of every bit of `x` matched against
/// `corner` and every negated bit of `w1`.
async fn corner_case<M: Multiplier>(
    circuit: &mut LaneCircuit<M>,
    decomposition: &Decomposition,
    corner: u64,
) -> Result<Wire, ProtocolError> {
    let mut bits: Vec<Wire> = Vec::new();
    for (i, b) in decomposition.low.iter().enumerate() {
        let matches = if (corner >> i) & 1 == 1 {
            b.clone()
        } else {
            circuit.not(b)
        };
        bits.push(matches);
    }
    for b in &decomposition.high {
        bits.push(circuit.not(b));
    }
    circuit.and_tree(&bits).await
}

/// The AND of the lane bits `pass` across all lanes, opened: one AND tree over the lanes with
/// `triples` (exactly [`tree_triples`] of them, consumed in order), then one checked opening.
///
/// Fails with [`ProtocolError::NotABit`] if the opened value is not 0 or 1, and otherwise as
/// [`open_checked`] and the Beaver products.
pub async fn accept_bit<T: Transport>(
    ctx: Ctx<'_, T>,
    pass: &Wire,
    triples: Vec<Triple>,
    rounds: RoundPlan,
) -> Result<Accept, ProtocolError> {
    let mut multiplier = BeaverMultiplier::new(ctx, triples);
    let (share, tree_rounds) =
        and_across_lanes(&mut multiplier, pass.values().to_vec(), rounds.tree).await?;
    let opened = open_checked(ctx, rounds.accept, &[share as u32]).await?;
    let value = opened[0];
    if value > 1 {
        return Err(ProtocolError::NotABit {
            round: rounds.accept,
        });
    }
    Ok(Accept { value, tree_rounds })
}

/// Triples [`accept_bit`] needs for `lanes` lanes: one per AND of the tree, at least one.
pub fn tree_triples(lanes: usize) -> usize {
    lanes.max(2) - 1
}

/// Beaver triples per lane that [`super::decompose::convert`] followed by [`lane_pass`]
/// consumes, for the given parameters. Computed by evaluating the same circuit in the clear
/// on one lane, so it always matches the circuit.
pub fn products_per_lane(gamma2: u64, beta: u64) -> Result<usize, ProtocolError> {
    let mut circuit = LaneCircuit::new(ClearMultiplier, 1, 0);
    let zero_word = super::decompose::public_word(&[0]);
    let zero_mask: Vec<Vec<u64>> = vec![vec![0; super::decompose::WORD_BITS]];
    let mask = super::decompose::shared_word(&zero_mask)?;
    run_ready(async {
        let decomposition =
            super::decompose::convert(&mut circuit, &zero_word, &mask, gamma2).await?;
        lane_pass(&mut circuit, &decomposition, gamma2, beta).await?;
        Ok(circuit.products())
    })
}

/// The AND of all `values` (this party's shares, one per lane) by a balanced tree of
/// products, one round per level starting at `first_round`; an odd value moves up a level
/// unchanged. Returns this party's share of the AND and the rounds used.
async fn and_across_lanes<M: Multiplier>(
    multiplier: &mut M,
    values: Vec<u64>,
    first_round: Round,
) -> Result<(u64, u64), ProtocolError> {
    let mut layer = values;
    let mut round = first_round;
    let mut triples_used = 0;
    while layer.len() > 1 {
        let pairs = layer.len() / 2;
        let xs: Vec<u64> = (0..pairs).map(|g| layer[2 * g]).collect();
        let ys: Vec<u64> = (0..pairs).map(|g| layer[2 * g + 1]).collect();
        let mut next = multiplier.multiply(round, triples_used, &xs, &ys).await?;
        triples_used += pairs;
        round += 1;
        if layer.len() % 2 == 1 {
            next.push(layer[layer.len() - 1]);
        }
        layer = next;
    }
    Ok((layer[0], round - first_round))
}

#[cfg(test)]
mod tests;

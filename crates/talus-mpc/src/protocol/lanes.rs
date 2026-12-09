//! A lane-wise arithmetic circuit over F_q shares.
//!
//! **What.** A [`LaneCircuit`] evaluates the same circuit on `lanes` independent inputs at
//! once (one lane per coefficient). A [`Wire`] holds one value per lane and is either public
//! (the same value at every party) or this party's share. Linear operations are local; a
//! product of two shared wires is one Beaver product per lane, and all products requested
//! together form one round.
//!
//! **How to use.** Build the circuit with a [`Multiplier`]: [`BeaverMultiplier`] for a run
//! between parties (it consumes one allocated triple per lane and product, in order, each
//! exactly once), or [`ClearMultiplier`] to evaluate the same circuit on plain values (sizing,
//! self-tests). Then combine wires with [`LaneCircuit::combine`], [`LaneCircuit::mul_many`] and
//! the bit gadgets of [`super::bits`]. Every party must request the same products in the same
//! order, since the round numbers and triple indices follow the request order.
//!
//! **How it works.** The circuit keeps the next round number, the number of triples used and
//! counters of rounds and products. Each batch of shared-by-shared products uses the triples
//! `[used, used + lanes * pairs)` and the round `next_round`, then advances both. Products
//! with a public operand are local multiplications and use neither.

use std::future::Future;

use super::checked_open::{beaver_products, Triple, Q};
use super::{Ctx, ProtocolError};
use crate::transport::{Round, Transport};

/// One value per lane: public (known to every party) or this party's share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Wire {
    /// The same value at every party (a constant polynomial).
    Public(Vec<u64>),
    /// This party's share of a secret value.
    Shared(Vec<u64>),
}

impl Wire {
    /// The values of all lanes.
    pub fn values(&self) -> &[u64] {
        match self {
            Wire::Public(v) | Wire::Shared(v) => v,
        }
    }

    /// The value of lane `j`.
    pub fn lane(&self, j: usize) -> u64 {
        self.values()[j]
    }

    /// Whether every party holds the same value.
    pub fn is_public(&self) -> bool {
        matches!(self, Wire::Public(_))
    }
}

/// A word of bit wires, least significant bit first.
pub type Word = Vec<Wire>;

/// Computes lane-wise products of shared values for a [`LaneCircuit`].
pub trait Multiplier {
    /// This party's shares of `x_i y_i` for every `i`, as round `round`, using the triples
    /// starting at index `first_triple` (one per product).
    fn multiply(
        &mut self,
        round: Round,
        first_triple: usize,
        xs: &[u64],
        ys: &[u64],
    ) -> impl Future<Output = Result<Vec<u64>, ProtocolError>>;
}

/// Multiplies plain values: evaluates a circuit in the clear, without parties or triples.
#[derive(Clone, Copy, Debug, Default)]
pub struct ClearMultiplier;

impl Multiplier for ClearMultiplier {
    fn multiply(
        &mut self,
        _round: Round,
        _first_triple: usize,
        xs: &[u64],
        ys: &[u64],
    ) -> impl Future<Output = Result<Vec<u64>, ProtocolError>> {
        let products = xs
            .iter()
            .zip(ys)
            .map(|(&x, &y)| x % Q * (y % Q) % Q)
            .collect();
        std::future::ready(Ok(products))
    }
}

/// Multiplies shares between the parties with Beaver triples allocated to this circuit.
pub struct BeaverMultiplier<'a, T> {
    ctx: Ctx<'a, T>,
    triples: Vec<Triple>,
}

impl<'a, T: Transport> BeaverMultiplier<'a, T> {
    /// A multiplier for `ctx` that consumes `triples` in order.
    pub fn new(ctx: Ctx<'a, T>, triples: Vec<Triple>) -> Self {
        Self { ctx, triples }
    }

    /// The number of triples allocated to this multiplier.
    pub fn triple_count(&self) -> usize {
        self.triples.len()
    }
}

impl<T: Transport> Multiplier for BeaverMultiplier<'_, T> {
    async fn multiply(
        &mut self,
        round: Round,
        first_triple: usize,
        xs: &[u64],
        ys: &[u64],
    ) -> Result<Vec<u64>, ProtocolError> {
        let needed = first_triple + xs.len();
        if needed > self.triples.len() {
            return Err(ProtocolError::TriplesExhausted {
                needed,
                available: self.triples.len(),
            });
        }
        let triples = &self.triples[first_triple..needed];
        beaver_products(self.ctx, round, xs, ys, triples).await
    }
}

/// A circuit evaluated on `lanes` lanes at once. See the module documentation.
pub struct LaneCircuit<M> {
    multiplier: M,
    lanes: usize,
    next_round: Round,
    triples_used: usize,
    rounds: u64,
    products: usize,
}

impl<M: Multiplier> LaneCircuit<M> {
    /// A circuit on `lanes` lanes whose first product round is `first_round`. Panics if
    /// `lanes` is 0.
    pub fn new(multiplier: M, lanes: usize, first_round: Round) -> Self {
        assert!(lanes > 0, "a lane circuit needs at least one lane");
        Self {
            multiplier,
            lanes,
            next_round: first_round,
            triples_used: 0,
            rounds: 0,
            products: 0,
        }
    }

    /// The number of lanes.
    pub fn lanes(&self) -> usize {
        self.lanes
    }

    /// Rounds used so far (one per batch of shared products).
    pub fn rounds(&self) -> u64 {
        self.rounds
    }

    /// Shared-by-shared products evaluated so far, counted per wire (not per lane).
    pub fn products(&self) -> usize {
        self.products
    }

    /// Triples used so far (one per lane and product).
    pub fn triples_used(&self) -> usize {
        self.triples_used
    }

    /// The round number the next product batch will use.
    pub fn next_round(&self) -> Round {
        self.next_round
    }

    /// The public constant `value` (reduced mod q) in every lane.
    pub fn constant(&self, value: u64) -> Wire {
        Wire::Public(vec![value % Q; self.lanes])
    }

    /// `c0 + sum c_i w_i` (mod q) lane by lane. The result is public if every term is public;
    /// a public term enters a shared result as a constant polynomial.
    pub fn combine(&self, terms: &[(u64, &Wire)], c0: u64) -> Wire {
        let all_public = terms.iter().all(|(_, w)| w.is_public());
        let values: Vec<u64> = (0..self.lanes)
            .map(|j| {
                let mut acc = c0 % Q;
                for (c, w) in terms {
                    acc = (acc + (c % Q) * (w.lane(j) % Q)) % Q;
                }
                acc
            })
            .collect();
        if all_public {
            Wire::Public(values)
        } else {
            Wire::Shared(values)
        }
    }

    /// `1 - a`, the negation of a bit.
    pub fn not(&self, a: &Wire) -> Wire {
        self.combine(&[(Q - 1, a)], 1)
    }

    /// The products `a b` of all `pairs`, in order. Pairs with a public operand are computed
    /// locally; all shared-by-shared pairs together take one round.
    ///
    /// Fails with [`ProtocolError::Shape`] if a wire does not have `lanes` values, and
    /// otherwise as the multiplier.
    pub async fn mul_many(&mut self, pairs: &[(&Wire, &Wire)]) -> Result<Vec<Wire>, ProtocolError> {
        let mut out: Vec<Option<Wire>> = vec![None; pairs.len()];
        let mut shared_pairs = Vec::new();
        for (g, &(a, b)) in pairs.iter().enumerate() {
            self.check_lanes(a)?;
            self.check_lanes(b)?;
            match (a, b) {
                (Wire::Public(x), Wire::Public(y)) => {
                    out[g] = Some(Wire::Public(lane_products(x, y)))
                }
                (Wire::Public(p), Wire::Shared(s)) | (Wire::Shared(s), Wire::Public(p)) => {
                    out[g] = Some(Wire::Shared(lane_products(p, s)))
                }
                (Wire::Shared(_), Wire::Shared(_)) => shared_pairs.push(g),
            }
        }
        if !shared_pairs.is_empty() {
            let products = self.multiply_shared(pairs, &shared_pairs).await?;
            for (wire, g) in products.into_iter().zip(shared_pairs) {
                out[g] = Some(wire);
            }
        }
        Ok(out
            .into_iter()
            .map(|w| w.expect("every pair computed"))
            .collect())
    }

    /// The product `a b`.
    pub async fn mul(&mut self, a: &Wire, b: &Wire) -> Result<Wire, ProtocolError> {
        let mut products = self.mul_many(&[(a, b)]).await?;
        Ok(products.remove(0))
    }

    /// `a XOR b = a + b - 2 a b` for bits.
    pub async fn xor(&mut self, a: &Wire, b: &Wire) -> Result<Wire, ProtocolError> {
        let ab = self.mul(a, b).await?;
        Ok(self.combine(&[(1, a), (1, b), (Q - 2, &ab)], 0))
    }

    /// One round of Beaver products for the shared pairs `pairs[g]`, `g` in `which`; the lanes
    /// of all pairs are concatenated in order.
    async fn multiply_shared(
        &mut self,
        pairs: &[(&Wire, &Wire)],
        which: &[usize],
    ) -> Result<Vec<Wire>, ProtocolError> {
        let mut xs = Vec::with_capacity(which.len() * self.lanes);
        let mut ys = Vec::with_capacity(which.len() * self.lanes);
        for &g in which {
            xs.extend_from_slice(pairs[g].0.values());
            ys.extend_from_slice(pairs[g].1.values());
        }
        let z = self
            .multiplier
            .multiply(self.next_round, self.triples_used, &xs, &ys)
            .await?;
        self.triples_used += xs.len();
        self.next_round += 1;
        self.rounds += 1;
        self.products += which.len();
        let wires = z
            .chunks(self.lanes)
            .map(|lane_values| Wire::Shared(lane_values.to_vec()))
            .collect();
        Ok(wires)
    }

    fn check_lanes(&self, w: &Wire) -> Result<(), ProtocolError> {
        if w.values().len() == self.lanes {
            Ok(())
        } else {
            Err(ProtocolError::Shape(format!(
                "wire with {} lanes in a circuit of {}",
                w.values().len(),
                self.lanes
            )))
        }
    }
}

impl<T: Transport> LaneCircuit<BeaverMultiplier<'_, T>> {
    /// Fails with [`ProtocolError::TriplesLeft`] unless every allocated triple was used. A
    /// party checks this after its circuit, since a mismatch means the allocation was sized
    /// for a different circuit.
    pub fn check_all_triples_used(&self) -> Result<(), ProtocolError> {
        let allocated = self.multiplier.triple_count();
        if self.triples_used == allocated {
            Ok(())
        } else {
            Err(ProtocolError::TriplesLeft {
                used: self.triples_used,
                allocated,
            })
        }
    }
}

/// `x_j y_j mod q` for every lane, where at least one operand is public.
fn lane_products(x: &[u64], y: &[u64]) -> Vec<u64> {
    x.iter()
        .zip(y)
        .map(|(&a, &b)| a % Q * (b % Q) % Q)
        .collect()
}

/// Run a future that is ready on its first poll, such as any circuit on a
/// [`ClearMultiplier`]. Panics if it is not ready, which would be a bug in the caller.
pub fn run_ready<F: Future>(future: F) -> F::Output {
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    let mut future = std::pin::pin!(future);
    match future.as_mut().poll(&mut cx) {
        std::task::Poll::Ready(v) => v,
        std::task::Poll::Pending => panic!("run_ready: the future is not ready"),
    }
}

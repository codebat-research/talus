//! Full-field masks (paper: protocol, masked opening of `W`; preprocessing, the mask `R`).
//!
//! **What.** [`full_field_masks`] gives this party's shares of one uniformly random mask
//! `R_j` in `[0, q)` per coordinate `j`, in two forms: the [`params::MASK_BITS`] bits of `R_j`,
//! each shared over F_q, and the value `R_j` itself, shared over F_q. The masked opening adds
//! the value to `W_j` and opens `B'_j = W_j + R_j`; the decomposition uses the bits
//! (`super::decompose`).
//!
//! **How to use.** Every member calls it with the same number of coordinates, the same rounds
//! ([`MaskRounds::NETWORKED_RUN`]) and a [`MaskTripleSource`] that hands out verified F_q
//! Beaver triples. The source decides where the triples come from: selection round 0 asks for
//! planned slices of the main bank, later rounds and retries ask for the reserve
//! ([`TripleRequest::from_reserve`]), which the source may refill by generating a fresh bank.
//! `stages` is called with a stage name at the end of each stage, so the caller can measure
//! time and bytes. Fails with a [`ProtocolError`] (the run aborts): an inconsistent opening,
//! a non-square, a flag that is not a bit, a refused triple request, or a transport failure.
//!
//! **How it works.** Rejection sampling on shares. Per pending coordinate, draw
//! [`params::CANDIDATES_PER_COORDINATE`] candidates of `MASK_BITS` random bits each
//! (`random_bits.rs`), compute the flag `[R > q - 1]` of every candidate with the comparator of
//! `super::bits` on the lane circuit, open only the flags, and keep the first candidate whose
//! flag is 0. A coordinate whose candidates all fail takes fresh candidates in the next
//! selection round. Rejected and unused candidates are discarded; only kept ones reach `B'`.
//! The flags reveal nothing about a kept mask beyond `R <= q - 1`, so a kept mask is uniform on
//! `[0, q)`. Faults are injected only through the context's `FaultInjector`: the shares of
//! each opened square (`FaultPoint::BitGeneration`), the opened squares
//! (`FaultPoint::OpenedSquares`), and the refill branch fixture
//! (`FaultPoint::MaskRefill`, `force_branch`).

pub mod params;
mod random_bits;

use std::future::Future;

pub use params::{
    range_products_per_word, MaskRounds, CANDIDATES_PER_COORDINATE, MASK_BITS, SELECTION_ROUND_STOP,
};

use super::checked_open::{open_checked, staged, Triple, Q};
use super::lanes::{BeaverMultiplier, LaneCircuit, Wire, Word};
use super::{branch_forced, require_checked_openings, Ctx, ProtocolError};
use crate::transport::{Round, Transport};
use random_bits::random_bits;

pub use random_bits::smallest_non_square;

/// A request for verified F_q Beaver triples.
#[derive(Clone, Copy, Debug)]
pub struct TripleRequest<'a> {
    /// The allocator phase (for example `mbit_src_r0`, `qmask_range_r0`); each phase is asked
    /// once per run.
    pub phase: &'a str,
    /// The number of triples (this party's shares), at least 1.
    pub count: usize,
    /// `false` for a planned slice of the main bank (selection round 0), `true` for the
    /// reserve (later rounds and retries).
    pub from_reserve: bool,
}

/// The triples handed out for one request.
#[derive(Clone, Debug, Default)]
pub struct TakenTriples {
    /// This party's shares of the triples.
    pub triples: Vec<Triple>,
    /// A line for the run's report, if the source did something worth reporting (for example
    /// generating a fresh bank for the reserve).
    pub note: Option<String>,
}

/// Hands out verified F_q Beaver triples to the masks.
pub trait MaskTripleSource {
    /// The triples for `request`. An error (the source's own text) ends the masks with
    /// [`ProtocolError::TriplesUnavailable`].
    fn take(
        &mut self,
        request: TripleRequest<'_>,
    ) -> impl Future<Output = Result<TakenTriples, String>>;
}

/// This party's shares of the masks, and what the run reports about them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Masks {
    /// Per coordinate, the [`MASK_BITS`] bits of `R_j` (least significant first), shared over
    /// F_q.
    pub bits: Vec<Vec<u64>>,
    /// Per coordinate, `R_j = sum_i 2^i bit_i mod q`, shared over F_q.
    pub values: Vec<u64>,
    /// The report.
    pub report: MaskReport,
}

/// What the run reports about the masks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MaskReport {
    /// Candidates drawn over all selection rounds.
    pub raw_candidates: usize,
    /// Candidates whose flag was 1.
    pub rejected: usize,
    /// Selection rounds run.
    pub rounds: u64,
    /// Report lines of the random bits and of the triple source, in order.
    pub notes: Vec<String>,
}

impl std::fmt::Display for MaskReport {
    /// The networked run's report line.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "qmask_raw_candidates={} qmask_rejected={} qmask_rounds={} {}",
            self.raw_candidates,
            self.rejected,
            self.rounds,
            self.notes.join(" ")
        )
    }
}

/// The masks of `coordinates` coordinates (see the module documentation).
///
/// Fails with [`ProtocolError::Unsupported`] for a committee without checkable openings
/// ([`super::require_checked_openings`]), and otherwise as described in the module
/// documentation.
pub async fn full_field_masks<T: Transport, S: MaskTripleSource>(
    ctx: Ctx<'_, T>,
    coordinates: usize,
    rounds: &MaskRounds,
    source: &mut S,
    stages: &mut dyn FnMut(&str),
) -> Result<Masks, ProtocolError> {
    require_checked_openings(ctx)?;
    let products = range_products_per_word()?;
    let mut selected: Vec<Option<Vec<u64>>> = vec![None; coordinates];
    let mut pending: Vec<usize> = (0..coordinates).collect();
    let mut report = MaskReport::default();
    let mut next_square_round = rounds.squares;
    while !pending.is_empty() {
        if report.rounds >= SELECTION_ROUND_STOP {
            return Err(ProtocolError::CheckFailed(format!(
                "qmask: {SELECTION_ROUND_STOP} selection rounds did not find every mask"
            )));
        }
        let round = report.rounds;
        let candidates = CANDIDATES_PER_COORDINATE * pending.len();
        let tag = format!("r{round}");
        let bits = random_bits(
            ctx,
            source,
            candidates * MASK_BITS,
            &tag,
            &mut next_square_round,
            &mut report.notes,
        )
        .await?;
        report.notes.push(bits.note);
        stages(&format!("qmask_bits_{tag}"));
        let range = RangeStage {
            round,
            candidates,
            products,
            rounds,
        };
        let flags = range
            .flags(ctx, source, &bits.shares, &mut report.notes)
            .await?;
        stages(&format!("qmask_range_{tag}[products_per_word={products}]"));
        report.raw_candidates += candidates;
        let refill_first = round == 0 && branch_forced!(ctx, MaskRefill);
        pending = select(
            &pending,
            &flags,
            &bits.shares,
            refill_first,
            &mut selected,
            &mut report,
        );
        report.rounds += 1;
    }
    Ok(masks_from(selected, report))
}

/// The range check of one selection round.
struct RangeStage<'r> {
    round: u64,
    candidates: usize,
    products: usize,
    rounds: &'r MaskRounds,
}

impl RangeStage<'_> {
    /// The opened flags `[R_c > q - 1]` of the candidates, each 0 or 1.
    async fn flags<T: Transport, S: MaskTripleSource>(
        &self,
        ctx: Ctx<'_, T>,
        source: &mut S,
        bits: &[u64],
        notes: &mut Vec<String>,
    ) -> Result<Vec<u64>, ProtocolError> {
        let phase = format!("qmask_range_r{}", self.round);
        let count = self.candidates * self.products;
        let request = TripleRequest {
            phase: &phase,
            count,
            from_reserve: self.round > 0,
        };
        let taken = source
            .take(request)
            .await
            .map_err(ProtocolError::TriplesUnavailable)?;
        if let Some(note) = taken.note {
            notes.push(note);
        }
        let multiplier = BeaverMultiplier::new(ctx, taken.triples);
        let first = self.rounds.range_round(self.round);
        let mut circuit = LaneCircuit::new(multiplier, self.candidates, first);
        let word = candidate_word(bits, self.candidates);
        let flag = circuit.bit_gt(&word, Q - 1).await?;
        circuit.check_all_triples_used()?;
        let shares: Vec<u32> = flag.values().iter().map(|&v| v as u32).collect();
        let flag_round: Round = self.rounds.flag_round(self.round);
        let opened = open_checked(ctx, flag_round, &shares)
            .await
            .map_err(|e| staged("qmask_flag_open", e))?;
        if opened.iter().any(|&f| f > 1) {
            return Err(ProtocolError::CheckFailed("mask flag not a bit".into()));
        }
        Ok(opened)
    }
}

/// The candidates as one word of the lane circuit: wire `i` holds bit `i` of every candidate.
fn candidate_word(bits: &[u64], candidates: usize) -> Word {
    (0..MASK_BITS)
        .map(|i| {
            let lanes = (0..candidates).map(|c| bits[c * MASK_BITS + i]).collect();
            Wire::Shared(lanes)
        })
        .collect()
}

/// Keeps, for each pending coordinate, its first candidate whose flag is 0, and returns the
/// coordinates still pending. With `refill_first`, the first pending coordinate is sent to the
/// refill path whatever its flags (a branch fixture).
fn select(
    pending: &[usize],
    flags: &[u64],
    bits: &[u64],
    refill_first: bool,
    selected: &mut [Option<Vec<u64>>],
    report: &mut MaskReport,
) -> Vec<usize> {
    let mut still_pending = Vec::new();
    for (p, &coordinate) in pending.iter().enumerate() {
        let first = CANDIDATES_PER_COORDINATE * p;
        let candidates = first..first + CANDIDATES_PER_COORDINATE;
        report.rejected += candidates.clone().filter(|&c| flags[c] == 1).count();
        let forced = refill_first && p == 0;
        let kept = candidates
            .clone()
            .find(|&c| flags[c] == 0)
            .filter(|_| !forced);
        match kept {
            Some(c) => {
                selected[coordinate] = Some(bits[c * MASK_BITS..(c + 1) * MASK_BITS].to_vec())
            }
            None => still_pending.push(coordinate),
        }
    }
    still_pending
}

/// The masks from the kept candidates: the bits and `R_j = sum_i 2^i bit_i mod q`.
fn masks_from(selected: Vec<Option<Vec<u64>>>, report: MaskReport) -> Masks {
    let bits: Vec<Vec<u64>> = selected
        .into_iter()
        .map(|w| w.expect("every coordinate was selected"))
        .collect();
    let values = bits.iter().map(|w| recompose(w)).collect();
    Masks {
        bits,
        values,
        report,
    }
}

/// `sum_i 2^i w_i mod q`, accumulated as the networked run does.
fn recompose(word: &[u64]) -> u64 {
    word.iter()
        .enumerate()
        .fold(0, |acc, (i, &bit)| (acc + (bit << i) % Q) % Q)
}

#[cfg(test)]
mod tests;

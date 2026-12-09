//! The refill rule: how more verified material is generated while a signing attempt runs.
//!
//! **What.** Two rules. `refill_bank`: a mask round of the daBit-direct masks that still has
//! pending coordinates gets a fresh bank, one independent batch per pending coordinate, bound to
//! the round (bank id = round). `take_fq_triples`: a step that asks for F_q triples from the
//! reserve gets them from the reserve bank (or the latest fresh bank); on a shortage a fresh bank
//! of verified F_q triples is generated and added to the allocator (lazy fallback, no cap).
//!
//! **How to use.** `refill_bank` with the context of the batch runs, the request and a
//! generator for each batch's first round; add the result with
//! [`super::Allocator::add_refill_bank`]. `take_fq_triples` with the allocator, the context
//! for a fresh bank, the request and a generator for the fresh bank's first round; it reports a
//! fresh bank it generated ([`FreshBank`]). Both fail as `bank::generate`; the
//! second also with the allocator's refusals ([`AllocError`]).
//!
//! **How it works.** Every batch and every fresh bank is a complete run of
//! [`super::super::bank`] (factory instances, coins and the VALID check), in rounds of its own
//! (the constants below), with a context string naming entry, attempt, bank and role, so no
//! material is shared between attempts or reused within one. Earlier spares are never handed
//! out again: a refill bank is a new bank id, and a fresh F_q bank becomes the reserve for the
//! following requests.

use std::sync::Mutex;

use rand::{CryptoRng, RngCore};

use super::super::bank::params::{BucketParams, REFILL_DABITS};
use super::super::bank::{
    self, BankReport, BankRequest, BitCheck, DaBit, Encoding, FqTriple, FreshTriples, GfTriple,
};
use super::super::masks::CANDIDATES_PER_COORDINATE;
use super::super::{Ctx, ProtocolError};
use super::sizing::GF_RANGE_TRIPLES_PER_MASK_WORD;
use super::{AllocError, Allocator, Caller};
use crate::transport::{Round, Transport};

/// The round before the first refill batch. Source: the networked run's round layout.
pub const REFILL_FIRST_ROUND: Round = 8_100_000_000_000;
/// Rounds between the refill banks of consecutive mask rounds. Source: as above.
pub const REFILL_ROUND_STRIDE: Round = 1_000_000_000;
/// Rounds between the batches of consecutive pending coordinates. Source: as above.
pub const REFILL_SLOT_STRIDE: Round = 10_000_000;
/// The round before the first fresh F_q bank. Source: as above.
pub const FRESH_FIRST_ROUND: Round = 8_300_000_000_000;
/// Rounds between consecutive fresh F_q banks. Source: as above.
pub const FRESH_ROUND_STRIDE: Round = 1_000_000_000;
/// F_q triples a fresh bank holds beyond the request that caused it. Source: the networked
/// run's fallback (`count + 1024`).
pub const FRESH_SLACK: usize = 1024;

/// The most pending coordinates one mask round's refill bank holds: the batches of a round lie
/// [`REFILL_SLOT_STRIDE`] apart inside [`REFILL_ROUND_STRIDE`], so batch 100 would reuse the
/// rounds of the next mask round's batch 0. Source: the round layout above (100). An honest
/// run exceeds it with probability at most `2^-1444` (a tail bound on the number of
/// coordinates that need a refill in one mask round), so the bound
/// changes no transcript.
pub const REFILL_MAX_PENDING: usize = (REFILL_ROUND_STRIDE / REFILL_SLOT_STRIDE) as usize;

/// The most mask rounds with a refill bank: from mask round 200 on, the refill rounds would
/// reach the rounds of the fresh F_q banks ([`FRESH_FIRST_ROUND`]). Source: the round layout
/// above (200). The networked run stops after 8 mask rounds.
pub const REFILL_MAX_ROUNDS: u64 = (FRESH_FIRST_ROUND - REFILL_FIRST_ROUND) / REFILL_ROUND_STRIDE;

/// GF(2^8) triples of one refill batch: the range checks of the candidates of one coordinate.
pub const REFILL_GF_TRIPLES: usize = CANDIDATES_PER_COORDINATE * GF_RANGE_TRIPLES_PER_MASK_WORD;

/// A refill of one mask round.
#[derive(Clone, Copy, Debug)]
pub struct RefillRequest {
    /// The entry and attempt.
    pub caller: Caller,
    /// The mask round (the new bank's id).
    pub round: u64,
    /// Coordinates still pending (one batch each).
    pub pending: usize,
    /// The bit-check mode of the daBit check.
    pub check: BitCheck,
    /// The hash encoding of the bank.
    pub encoding: Encoding,
    /// The chunk size of the bank's large messages.
    pub chunk_bytes: usize,
}

/// The first round of the batch of pending coordinate `slot` in mask round `round`.
pub fn refill_first_round(round: u64, slot: usize) -> Round {
    REFILL_FIRST_ROUND + round * REFILL_ROUND_STRIDE + slot as Round * REFILL_SLOT_STRIDE
}

/// The context string of the batch of pending coordinate `slot` in mask round `round`.
pub fn refill_context(caller: Caller, round: u64, slot: usize) -> String {
    format!(
        "entry={}|attempt={}|bank=b{round}|role=refill|coord_slot={slot}",
        caller.entry, caller.attempt
    )
}

/// The first round of fresh F_q bank `index`.
pub fn fresh_first_round(index: usize) -> Round {
    FRESH_FIRST_ROUND + index as Round * FRESH_ROUND_STRIDE
}

/// The context string of fresh F_q bank `index`.
pub fn fresh_context(caller: Caller, index: usize) -> String {
    format!(
        "entry={}|attempt={}|bank=qfresh{index}|role=fallback",
        caller.entry, caller.attempt
    )
}

test_pub! {
    /// The bank of a mask round: one batch per pending coordinate ([`REFILL_GF_TRIPLES`] GF(2^8)
    /// triples and `REFILL_DABITS` daBits each, bucket parameters `BucketParams::refill(T)` for the
    /// context's threshold `T`). Refuses, before anything is sent, a round with more than
    /// [`REFILL_MAX_PENDING`] pending coordinates or a mask round from [`REFILL_MAX_ROUNDS`] on,
    /// and fails a batch that used [`REFILL_SLOT_STRIDE`] flights or more: in each case the rounds
    /// of two batches would overlap.
    /// `rng_for(first_round)` gives each batch's private generator; `on_batch` sees each batch's
    /// report and request (for the run's result line).
    pub async fn refill_bank<T, R, F, G>(
        ctx: Ctx<'_, T>,
        request: &RefillRequest,
        mut rng_for: F,
        mut on_batch: G,
    ) -> Result<(Vec<GfTriple>, Vec<DaBit>), ProtocolError>
    where
        T: Transport,
        R: RngCore + CryptoRng,
        F: FnMut(Round) -> R,
        G: FnMut(&BankReport, &BankRequest<'_>),
    {
        check_layout(request)?;
        let buckets = BucketParams::refill(ctx.threshold())?;
        let mut gf = Vec::new();
        let mut dabits = Vec::new();
        for slot in 0..request.pending {
            let first_round = refill_first_round(request.round, slot);
            let context = refill_context(request.caller, request.round, slot);
            let bank_request = BankRequest {
                gf_triples: REFILL_GF_TRIPLES,
                dabits: REFILL_DABITS,
                fq_triples: 0,
                buckets,
                check: request.check,
                encoding: request.encoding,
                context: &context,
                first_round,
                chunk_bytes: request.chunk_bytes,
            };
            let mut rng = rng_for(first_round);
            let batch = bank::generate(ctx, &mut rng, &bank_request).await?;
            on_batch(&batch.report, &bank_request);
            if batch.gf_triples.len() != REFILL_GF_TRIPLES || batch.dabits.len() != REFILL_DABITS {
                return Err(ProtocolError::CheckFailed("refill batch sizes".into()));
            }
            if batch.report.flights >= REFILL_SLOT_STRIDE {
                return Err(ProtocolError::CheckFailed(format!(
                    "refill batch used {} flights, the slot holds {REFILL_SLOT_STRIDE}",
                    batch.report.flights
                )));
            }
            gf.extend(batch.gf_triples);
            dabits.extend(batch.dabits);
        }
        Ok((gf, dabits))
    }
}

/// Refuses a refill request whose batches would not fit the round layout.
pub(super) fn check_layout(request: &RefillRequest) -> Result<(), ProtocolError> {
    if request.pending > REFILL_MAX_PENDING {
        return Err(ProtocolError::Unsupported(format!(
            "refill of {} pending coordinates: a mask round holds at most {REFILL_MAX_PENDING}",
            request.pending
        )));
    }
    if request.round >= REFILL_MAX_ROUNDS {
        return Err(ProtocolError::Unsupported(format!(
            "refill in mask round {}: the round layout holds mask rounds below {REFILL_MAX_ROUNDS}",
            request.round
        )));
    }
    Ok(())
}

/// A request for F_q triples.
#[derive(Clone, Copy, Debug)]
pub struct FqRequest<'a> {
    /// The entry and attempt as the consuming code sees them.
    pub caller: Caller,
    /// The phase.
    pub phase: &'a str,
    /// The evaluation point of the consuming party.
    pub point: u8,
    /// The number of triples.
    pub count: usize,
    /// `false` for a planned slice of the main bank, `true` for the reserve.
    pub from_reserve: bool,
}

/// A fresh F_q bank generated on a reserve shortage.
#[derive(Clone, Debug)]
pub struct FreshBank {
    /// The fresh bank's number within the run (0 for the first).
    pub index: usize,
    /// The triples it was generated with ([`FRESH_SLACK`] more than requested).
    pub count: usize,
    /// The generation's report (its triples moved into the allocator).
    pub report: FreshTriples,
}

test_pub! {
    /// The F_q triples for `request`: a planned slice of the main bank, or a reserve slice, with a
    /// fresh bank generated on a reserve shortage (see the module documentation).
    /// `rng_for(first_round)` gives the fresh bank's private generator.
    pub async fn take_fq_triples<T, R, F>(
        allocator: &Mutex<Allocator>,
        ctx: Ctx<'_, T>,
        encoding: Encoding,
        request: &FqRequest<'_>,
        rng_for: F,
    ) -> Result<(Vec<FqTriple>, Option<FreshBank>), AllocError>
    where
        T: Transport,
        R: RngCore + CryptoRng,
        F: FnOnce(Round) -> R,
    {
        let (caller, phase, point, count) = (request.caller, request.phase, request.point, request.count);
        if count == 0 {
            return Ok((Vec::new(), None));
        }
        if !request.from_reserve {
            let planned = lock(allocator).fq_triples(caller, 0, phase, point, count)?;
            return Ok((planned, None));
        }
        let reserve = lock(allocator).reserve_bank;
        match lock(allocator).fq_triples(caller, reserve, phase, point, count) {
            Ok(triples) => return Ok((triples, None)),
            Err(AllocError::FqShortage { .. }) => {}
            Err(e) => return Err(e),
        }
        let mut fresh = fresh_bank(allocator, ctx, encoding, caller, count, rng_for).await?;
        let triples = std::mem::take(&mut fresh.report.triples);
        let bank = {
            let mut al = lock(allocator);
            let bank = al.add_fq_bank(triples)?;
            al.reserve_bank = bank;
            bank
        };
        let taken = lock(allocator).fq_triples(caller, bank, phase, point, count)?;
        Ok((taken, Some(fresh)))
    }
}

/// Generates the next fresh F_q bank for a request of `count` triples.
async fn fresh_bank<T, R, F>(
    allocator: &Mutex<Allocator>,
    ctx: Ctx<'_, T>,
    encoding: Encoding,
    caller: Caller,
    count: usize,
    rng_for: F,
) -> Result<FreshBank, AllocError>
where
    T: Transport,
    R: RngCore + CryptoRng,
    F: FnOnce(Round) -> R,
{
    let index = {
        let mut al = lock(allocator);
        al.fresh_banks += 1;
        al.fresh_banks - 1
    };
    let size = count + FRESH_SLACK;
    let first_round = fresh_first_round(index);
    let context = fresh_context(caller, index);
    let mut rng = rng_for(first_round);
    let report = bank::fresh_fq_triples(ctx, &mut rng, size, &context, encoding, first_round)
        .await
        .map_err(|e| AllocError::Generation(e.to_string()))?;
    Ok(FreshBank {
        index,
        count: size,
        report,
    })
}

/// The allocator behind `allocator`; a poisoned lock (a panic while allocating) ends the run.
fn lock(allocator: &Mutex<Allocator>) -> std::sync::MutexGuard<'_, Allocator> {
    allocator.lock().expect("allocator lock poisoned")
}

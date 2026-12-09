//! The range check of the dealt nonce contributions.
//!
//! **What.** `range_check` checks, for every dealer and every coefficient, that the dealt
//! contribution `g` lies in `[-(b - 1), b]`, without opening it. It returns
//! [`Verdict::Accept`] with the pooled share as a [`CheckedNonce`], or a [`Rejection`] that
//! names the failed check. It accepts only lanes that cover every coefficient exactly once: the
//! lanes are a public function of their count, so a dealer could put an out-of-range value on
//! any coefficient a partial check leaves out, and a partial check therefore proves nothing.
//! `range_check_partial` (test builds only) runs the same check on any lanes.
//!
//! **How to use.** Call it at every member after `deal_contribution`, with the same
//! lanes and rounds, before any use of the pooled nonce. The lanes are every coefficient once,
//! in the same order at every member (the networked run uses `check_lanes(L N, L N)`). The
//! [`TripleSource`] hands out
//! verified F_q Beaver triples by phase name (`nq_bitness`, then `nq_cmp_p{i}` for
//! `i = w - 3, ..., 0`); the check takes them in that order, each just before its products.
//! `stages` is called with the name of each sub-step when it ends (`nq_bits_deal`,
//! `nq_bitness_de_open`, `nq_resid_open`, `nq_range[products_per_word=...]`; on an abort in
//! the comparison, `nq_range`), so the caller can account time and bytes per sub-step.
//!
//! **How it works.** With `sigma = g + b - 1`, `g` is in range exactly when `0 <= sigma <=
//! 2b - 1`. Word `j n + (d - 1)` is coefficient `lanes[j]` of dealer `d`.
//! 1. Each dealer shares the `w` bits `beta_i` of its own `sigma` (as F_q values, degree
//!    `T - 1`, from the fresh generator) and sends them in one message per member.
//! 2. One batch of Beaver products gives `[beta_i^2]`. The residues `beta_i^2 - beta_i` of
//!    every bit and the link residues `(g + b - 1) - sum_i 2^i beta_i` of every word are
//!    opened in one checked opening. A nonzero bit residue rejects the word as not bits; a
//!    nonzero link residue rejects it as not the dealt contribution. Both are zero for an
//!    honest dealer, so the opening reveals nothing.
//! 3. On checked bits, `[sigma > c]` for the public `c = 2b - 1` is a sum of differences of
//!    prefix products of the bit equalities `[beta_i = c_i]` (`w - 2` Beaver rounds). Only
//!    these flags are opened; a flag 1 rejects the word as out of range.
//!
//! A failed checked opening (shares off the polynomial of degree `T - 1`) ends the check with
//! [`Rejection::OpeningFailed`]; the other errors of the run are `ProtocolError`s.

use rand::{CryptoRng, RngCore};

use super::super::checked_open::{
    beaver_products, decode_values, encode_values, open_checked, Triple, Q,
};
use super::super::{tamper, Ctx, ProtocolError};
use super::dealing::{pool, share, share_column, DealtNonce};
use super::params::{NonceParams, NonceRounds};
use super::{committee, sorted_peers};
use crate::transport::{Round, Transport};
use talus_core::sharing::PartyId;

/// Allocator phase of the bitness products' triples.
const BITNESS_PHASE: &str = "nq_bitness";
/// Stage names reported to the caller (the networked run's labels).
const STAGE_BITS_DEAL: &str = "nq_bits_deal";
const STAGE_BITNESS: &str = "nq_bitness_de_open";
const STAGE_RESIDUES: &str = "nq_resid_open";
const STAGE_RANGE: &str = "nq_range";
const STAGE_FLAGS: &str = "nq_flag_open";

/// Hands out verified F_q Beaver triples to the range check.
pub trait TripleSource {
    /// `count` fresh triples (this party's shares) for the phase `phase`; each phase is asked
    /// once. An error ends the check with [`ProtocolError::TriplesUnavailable`].
    fn take(&mut self, phase: &str, count: usize) -> Result<Vec<Triple>, String>;
}

impl<F: FnMut(&str, usize) -> Result<Vec<Triple>, String>> TripleSource for F {
    fn take(&mut self, phase: &str, count: usize) -> Result<Vec<Triple>, String> {
        self(phase, count)
    }
}

/// What the range check found. Not `Clone`, since [`Verdict::Accept`] holds the one
/// [`CheckedNonce`] of the check.
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every contribution is in range on every coefficient; the pooled nonce may be used, and
    /// this is the only way to obtain it as a [`CheckedNonce`].
    Accept(CheckedNonce),
    /// A check failed; the pooled nonce must not be used.
    Reject(Rejection),
}

/// This member's share of the pooled nonce after a range check accepted it.
///
/// **What.** This member's share of the pooled nonce: per coefficient, the sum mod q of the
/// shares of every dealer ([`DealtNonce::by_dealer`]), one value in `[0, q)`.
///
/// **How to use.** `range_check` returns it in [`Verdict::Accept`]; the attempt driver
/// (`crate::attempt`) takes the nonce of an attempt only in this form, so a caller cannot sign
/// with a nonce whose contributions were not range-checked on every coefficient.
///
/// **How it works.** The field is private and the only constructor outside test builds is the
/// accepting branch of `range_check`, after its full-coverage guard. Its value is the sum of
/// the dealings the check read (`DealtNonce::by_dealer`), recomputed there, not the caller's
/// `DealtNonce::pooled`. Its `Debug` output does not show the share. It is not `Clone`: the one
/// value a range check gives moves into the attempt's [`crate::attempt::Prepared`], and the
/// driver consumes that, so the same checked nonce cannot be handed to two attempts.
///
/// ```compile_fail
/// // CheckedNonce is not Clone.
/// fn needs_clone<T: Clone>() {}
/// needs_clone::<talus_mpc::protocol::nonce::CheckedNonce>();
/// ```
///
/// ```
/// // The read access stays.
/// fn share(nonce: &talus_mpc::protocol::nonce::CheckedNonce) -> &[u32] {
///     nonce.pooled()
/// }
/// ```
#[derive(PartialEq, Eq)]
pub struct CheckedNonce {
    pooled: Vec<u32>,
}

impl CheckedNonce {
    /// The pooled share, per coefficient.
    pub fn pooled(&self) -> &[u32] {
        &self.pooled
    }

    /// TEST-ONLY: a pooled share that no full range check accepted (the test variants of the
    /// nonce check, a partial check). Exists only in this crate's unit tests and with the
    /// feature `fault-injection`, which no production build enables.
    #[cfg(any(test, feature = "fault-injection"))]
    pub fn unchecked_for_tests(pooled: Vec<u32>) -> Self {
        Self { pooled }
    }
}

impl std::fmt::Debug for CheckedNonce {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "CheckedNonce {{ {} coefficients }}", self.pooled.len())
    }
}

/// Why the range check rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// A checked opening found shares off the polynomial (an abort): `stage` names the
    /// opening, `reason` is the opening's error.
    OpeningFailed { stage: String, reason: String },
    /// The dealt bits of these words are not all bits.
    NotBits { words: Vec<usize> },
    /// The dealt bits of these words do not recompose to the dealt contribution.
    LinkMismatch { words: Vec<usize> },
    /// These (lane index, dealer) contributions are out of range.
    OutOfRange { flagged: Vec<(usize, PartyId)> },
}

impl Rejection {
    /// `ABORT` for a failed opening, `REJECT` for a failed check (the run's output labels).
    pub fn kind(&self) -> &'static str {
        match self {
            Rejection::OpeningFailed { .. } => "ABORT",
            _ => "REJECT",
        }
    }
}

impl std::fmt::Display for Rejection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Rejection::OpeningFailed { stage, reason } => {
                write!(f, "stage={stage} reason=[{reason}]")
            }
            Rejection::NotBits { words } => write!(f, "stage=nq_bitness nonbit_words={words:?}"),
            Rejection::LinkMismatch { words } => {
                write!(f, "stage=nq_link nonzero_residual_words={words:?}")
            }
            Rejection::OutOfRange { flagged } => write!(f, "stage=nq_range flagged={flagged:?}"),
        }
    }
}

/// The inputs of one range check at one member.
pub struct RangeCheckInput<'a> {
    /// The nonce parameters of the dealing.
    pub params: &'a NonceParams,
    /// The checked coefficients, the same at every member: for `range_check`, every
    /// coefficient exactly once (`check_lanes(L N, L N)`).
    pub lanes: &'a [usize],
    /// This member's view of the dealing.
    pub dealt: &'a DealtNonce,
    /// The rounds of the check.
    pub rounds: &'a NonceRounds,
}

/// Runs the range check (see the module documentation) with `rng` for the bit sharings, on
/// every coefficient.
///
/// Fails with [`ProtocolError::Shape`] unless the lanes cover every coefficient exactly once,
/// or if the dealing does not fit the parameters, with [`ProtocolError::Unsupported`] for a
/// committee other than `1..=n` or a bound the check cannot handle, with
/// [`ProtocolError::Malformed`] or [`ProtocolError::CheckFailed`] for a malformed bit dealing,
/// with [`ProtocolError::TriplesUnavailable`] if `triples` refuses, and with
/// [`ProtocolError::Transport`] on a transport failure. The guard runs before anything is sent.
pub async fn range_check<T: Transport, R: RngCore + CryptoRng + ?Sized>(
    ctx: Ctx<'_, T>,
    rng: &mut R,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn TripleSource + Send),
    stages: &mut (dyn FnMut(&str) + Send),
) -> Result<Verdict, ProtocolError> {
    require_full_coverage(input)?;
    let found = check(ctx, rng, input, triples, stages).await?;
    Ok(verdict(found, input.dealt))
}

/// TEST-ONLY: `range_check` on any lanes, also a part of the coefficients. A partial check is
/// not sound (see the module documentation): coefficients outside the lanes are neither
/// range-checked nor checked for a consistent sharing, so an `Accept` says nothing about them.
/// For the equivalence tests against the frozen harness, which run small lane counts. Exists
/// only in this crate's unit tests and with the test-only features `fault-injection` or
/// `unvalidated-params`.
#[cfg(any(test, feature = "fault-injection", feature = "unvalidated-params"))]
pub async fn range_check_partial<T: Transport, R: RngCore + CryptoRng + ?Sized>(
    ctx: Ctx<'_, T>,
    rng: &mut R,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn TripleSource + Send),
    stages: &mut (dyn FnMut(&str) + Send),
) -> Result<Verdict, ProtocolError> {
    let found = check(ctx, rng, input, triples, stages).await?;
    Ok(verdict(found, input.dealt))
}

/// Refuses lanes that do not cover every coefficient exactly once. A length check alone is not
/// enough: `L N` lanes with a repeated coefficient leave another one unchecked.
fn require_full_coverage(input: &RangeCheckInput<'_>) -> Result<(), ProtocolError> {
    let coefficients = input.params.coefficients;
    let mut seen = vec![false; coefficients];
    for &lane in input.lanes {
        if lane >= coefficients || seen[lane] {
            return Err(not_full_coverage(input));
        }
        seen[lane] = true;
    }
    if input.lanes.len() != coefficients {
        return Err(not_full_coverage(input));
    }
    Ok(())
}

/// The refusal of [`require_full_coverage`].
fn not_full_coverage(input: &RangeCheckInput<'_>) -> ProtocolError {
    ProtocolError::Shape(format!(
        "range check: {} lanes do not cover each of the {} coefficients exactly once (partial coverage is test-only)",
        input.lanes.len(),
        input.params.coefficients
    ))
}

/// The verdict on what [`check`] found: if nothing, the pooled share recomputed from the
/// dealings the check read (`dealt.by_dealer`, whose shape [`Words::new`] validated). The field
/// `dealt.pooled` is not read, so the accepted nonce is the sum of exactly the checked dealings.
fn verdict(found: Option<Rejection>, dealt: &DealtNonce) -> Verdict {
    match found {
        None => Verdict::Accept(CheckedNonce {
            pooled: pool(&dealt.by_dealer, dealt.contribution.len()),
        }),
        Some(rejection) => Verdict::Reject(rejection),
    }
}

/// The check on `input.lanes`: `None` if every word passes, else the first rejection.
async fn check<T: Transport, R: RngCore + CryptoRng + ?Sized>(
    ctx: Ctx<'_, T>,
    rng: &mut R,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn TripleSource + Send),
    stages: &mut (dyn FnMut(&str) + Send),
) -> Result<Option<Rejection>, ProtocolError> {
    let words = Words::new(ctx, input)?;
    let own = own_sigma_bits(ctx, input, &words);
    let bits = deal_bits(ctx, rng, &own, &words, input.rounds.bits).await?;
    stages(STAGE_BITS_DEAL);
    let dealt = dealt_sigmas(input, &words);
    if let Some(rejection) = check_bits(ctx, &bits, &dealt, &words, input, triples, stages).await? {
        return Ok(Some(rejection));
    }
    let flags = match compare(ctx, &bits, &words, input, triples).await? {
        Ok(flags) => flags,
        Err(rejection) => {
            stages(STAGE_RANGE);
            return Ok(Some(rejection));
        }
    };
    let opened = match open_checked(ctx, input.rounds.flags, &flags).await {
        Ok(opened) => opened,
        Err(e) => {
            stages(STAGE_RANGE);
            return abort(STAGE_FLAGS, e).map(Some);
        }
    };
    stages(&format!(
        "{STAGE_RANGE}[products_per_word={}]",
        words.products
    ));
    out_of_range(&opened, &words)
}

/// The shape of the check: `count` words of `width` bits, `products` comparator rounds.
struct Words {
    count: usize,
    width: usize,
    products: usize,
    lanes: usize,
    n: usize,
}

impl Words {
    /// Validates the inputs and derives the shape.
    fn new<T: Transport>(
        ctx: Ctx<'_, T>,
        input: &RangeCheckInput<'_>,
    ) -> Result<Self, ProtocolError> {
        let n = committee(ctx)?.len();
        let params = input.params;
        params.validate()?;
        input.rounds.validate(params)?;
        let dealt = input.dealt;
        let fits = |v: &Vec<u32>| v.len() == params.coefficients;
        let shapes_fit = dealt.contribution.len() == params.coefficients
            && dealt.by_dealer.len() == n
            && dealt.by_dealer.iter().all(fits);
        if !shapes_fit || input.lanes.iter().any(|&c| c >= params.coefficients) {
            return Err(ProtocolError::Shape(
                "range check: dealing or lanes do not fit the parameters".into(),
            ));
        }
        Ok(Self {
            count: input.lanes.len() * n,
            width: params.sigma_width(),
            products: params.comparator_products(),
            lanes: input.lanes.len(),
            n,
        })
    }
}

/// The bits of this member's own `sigma = g + b - 1` per checked lane, flat
/// `[lane * width + i]`, after the fault injector saw them.
fn own_sigma_bits<T: Transport>(
    ctx: Ctx<'_, T>,
    input: &RangeCheckInput<'_>,
    words: &Words,
) -> Vec<u64> {
    let bound = input.params.bound;
    let mask = (1u64 << words.width) - 1;
    let mut bits = Vec::with_capacity(words.lanes * words.width);
    for &c in input.lanes {
        let g = input.dealt.contribution[c];
        let sigma = ((g + bound - 1) % Q) & mask;
        bits.extend((0..words.width).map(|i| (sigma >> i) & 1));
    }
    tamper!(ctx, NonceBits, Field, bits);
    bits
}

/// Shares `own` (one sharing per bit) with the committee in `round` and returns this member's
/// shares of every dealer's bits, flat `[word * width + i]`.
async fn deal_bits<T: Transport, R: RngCore + CryptoRng + ?Sized>(
    ctx: Ctx<'_, T>,
    rng: &mut R,
    own: &[u64],
    words: &Words,
    round: Round,
) -> Result<Vec<u64>, ProtocolError> {
    let mut shares = Vec::with_capacity(own.len() * words.n);
    for &bit in own {
        shares.extend(share(bit, ctx.threshold(), words.n, rng));
    }
    for to in sorted_peers(ctx) {
        let column = share_column(&shares, words.n, to);
        ctx.net().send_to(round, to, encode_values(&column)).await?;
    }
    let received = ctx.net().recv_round(round, &sorted_peers(ctx)).await?;
    let mut by_dealer = vec![Vec::new(); words.n];
    for (from, payload) in received {
        let values = decode_values(&payload).ok_or(ProtocolError::Malformed { round, from })?;
        by_dealer[(from - 1) as usize] = values;
    }
    let me = ctx.my_id();
    by_dealer[(me - 1) as usize] = share_column(&shares, words.n, me);
    arrange_bits(&by_dealer, words, round)
}

/// The received bit shares in word order: word `j n + (d - 1)` holds dealer `d`'s bits of lane
/// `j`.
fn arrange_bits(
    by_dealer: &[Vec<u32>],
    words: &Words,
    round: Round,
) -> Result<Vec<u64>, ProtocolError> {
    let width = words.width;
    let mut bits = vec![0u64; words.count * width];
    for w in 0..words.count {
        let (lane, dealer) = (w / words.n, w % words.n + 1);
        let from = by_dealer[dealer - 1].as_slice();
        if from.len() != width * words.lanes {
            return Err(ProtocolError::Malformed {
                round,
                from: dealer as PartyId,
            });
        }
        for i in 0..width {
            let v = u64::from(from[lane * width + i]);
            if v >= Q {
                return Err(ProtocolError::CheckFailed(format!(
                    "F_q sigma bit share from {dealer}: not canonical"
                )));
            }
            bits[w * width + i] = v;
        }
    }
    Ok(bits)
}

/// This member's shares of every word's `sigma = g + b - 1`, from the nonce dealing.
fn dealt_sigmas(input: &RangeCheckInput<'_>, words: &Words) -> Vec<u64> {
    let bound = input.params.bound;
    (0..words.count)
        .map(|w| {
            let lane = input.lanes[w / words.n];
            let g = u64::from(input.dealt.by_dealer[w % words.n][lane]) % Q;
            (g + bound - 1) % Q
        })
        .collect()
}

/// Steps 1-2 of the module documentation after the dealing: bitness products, then the exact
/// opening of the bit and link residues. `None` if every word passes.
async fn check_bits<T: Transport>(
    ctx: Ctx<'_, T>,
    bits: &[u64],
    sigmas: &[u64],
    words: &Words,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn TripleSource + Send),
    stages: &mut (dyn FnMut(&str) + Send),
) -> Result<Option<Rejection>, ProtocolError> {
    let tri = take(triples, BITNESS_PHASE, bits.len())?;
    let squares = beaver_products(ctx, input.rounds.bitness, bits, bits, &tri).await;
    stages(STAGE_BITNESS);
    let squares = match squares {
        Ok(s) => s,
        Err(e) => return abort(STAGE_BITNESS, e).map(Some),
    };
    let residues = residues(bits, &squares, sigmas, words);
    let opened = open_checked(ctx, input.rounds.residues, &residues).await;
    stages(STAGE_RESIDUES);
    let opened = match opened {
        Ok(o) => o,
        Err(e) => return abort(STAGE_RESIDUES, e).map(Some),
    };
    Ok(residue_rejection(&opened, words))
}

/// The residues `beta^2 - beta` of every bit, then `sigma - sum 2^i beta_i` of every word.
fn residues(bits: &[u64], squares: &[u64], sigmas: &[u64], words: &Words) -> Vec<u32> {
    let mut out: Vec<u32> = bits
        .iter()
        .zip(squares)
        .map(|(&b, &s)| ((s + Q - b) % Q) as u32)
        .collect();
    for (w, &sigma) in sigmas.iter().enumerate() {
        let word = &bits[w * words.width..(w + 1) * words.width];
        let recomposed = word
            .iter()
            .enumerate()
            .fold(0u64, |acc, (i, &b)| (acc + (b << i) % Q) % Q);
        out.push(((sigma + Q - recomposed) % Q) as u32);
    }
    out
}

/// The rejection the opened residues call for: first non-bits, then link mismatches.
fn residue_rejection(opened: &[u64], words: &Words) -> Option<Rejection> {
    let width = words.width;
    let bit_count = words.count * width;
    let not_bits: Vec<usize> = (0..words.count)
        .filter(|&w| opened[w * width..(w + 1) * width].iter().any(|&r| r != 0))
        .collect();
    if !not_bits.is_empty() {
        return Some(Rejection::NotBits { words: not_bits });
    }
    let unlinked: Vec<usize> = (0..words.count)
        .filter(|&w| opened[bit_count + w] != 0)
        .collect();
    if !unlinked.is_empty() {
        return Some(Rejection::LinkMismatch { words: unlinked });
    }
    None
}

/// Step 3 of the module documentation up to the flags: this member's shares of
/// `[sigma > 2b - 1]` per word, or the rejection of a failed opening.
async fn compare<T: Transport>(
    ctx: Ctx<'_, T>,
    bits: &[u64],
    words: &Words,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn TripleSource + Send),
) -> Result<Result<Vec<u32>, Rejection>, ProtocolError> {
    let constant = Constant::new(input.params.sigma_max(), words.width)?;
    let width = words.width;
    let eq = |w: usize, j: usize| constant.equal(bits[w * width + j], j);
    // prefix[i][w] = product of eq(w, j) for j > i; prefix[width - 1] stays 0, as in the
    // flag sum below.
    let mut prefix = vec![vec![0u64; words.count]; width];
    prefix[width - 2] = (0..words.count).map(|w| eq(w, width - 1)).collect();
    for i in (0..width - 2).rev() {
        let tri = take(triples, &format!("nq_cmp_p{i}"), words.count)?;
        let ys: Vec<u64> = (0..words.count).map(|w| eq(w, i + 1)).collect();
        let round = input.rounds.comparator(width - 2 - i);
        match beaver_products(ctx, round, &prefix[i + 1], &ys, &tri).await {
            Ok(p) => prefix[i] = p,
            Err(e) => return abort_in_comparison(&format!("{STAGE_RANGE}_p{i}"), e),
        }
    }
    Ok(Ok(constant.flags(&prefix, words.count)))
}

/// A failed comparator opening as the inner rejection; other errors as the outer error.
fn abort_in_comparison(
    stage: &str,
    e: ProtocolError,
) -> Result<Result<Vec<u32>, Rejection>, ProtocolError> {
    Ok(Err(abort(stage, e)?))
}

/// The public comparison constant `c` and its bits.
struct Constant {
    bits: Vec<u64>,
}

impl Constant {
    /// `c` as `width` bits. `c` must be odd and below `2^width` (the comparator's form).
    fn new(c: u64, width: usize) -> Result<Self, ProtocolError> {
        let bits: Vec<u64> = (0..width).map(|i| (c >> i) & 1).collect();
        if bits[0] != 1 || c >= 1 << width {
            return Err(ProtocolError::Shape("comparator constant shape".into()));
        }
        Ok(Self { bits })
    }

    /// The share of `[beta = c_j]`: `beta` if `c_j = 1`, else `1 - beta` (linear).
    fn equal(&self, beta: u64, j: usize) -> u64 {
        if self.bits[j] == 1 {
            beta
        } else {
            (1 + Q - beta) % Q
        }
    }

    /// `[sigma > c] = sum over i >= 1 with c_i = 0 of (P_i - P_{i-1})`, per word.
    fn flags(&self, prefix: &[Vec<u64>], count: usize) -> Vec<u32> {
        (0..count)
            .map(|w| {
                let mut f = 0u64;
                for i in 1..self.bits.len() {
                    if self.bits[i] == 0 {
                        f = (f + prefix[i][w] + Q - prefix[i - 1][w]) % Q;
                    }
                }
                f as u32
            })
            .collect()
    }
}

/// The rejection the opened flags call for: the flagged (lane, dealer) pairs, if any.
fn out_of_range(opened: &[u64], words: &Words) -> Result<Option<Rejection>, ProtocolError> {
    if opened.iter().any(|&f| f > 1) {
        return Err(ProtocolError::CheckFailed(
            "comparator output not Boolean on checked bits".into(),
        ));
    }
    let flagged: Vec<(usize, PartyId)> = (0..words.count)
        .filter(|&w| opened[w] == 1)
        .map(|w| (w / words.n, (w % words.n + 1) as PartyId))
        .collect();
    if flagged.is_empty() {
        return Ok(None);
    }
    Ok(Some(Rejection::OutOfRange { flagged }))
}

/// A failed checked opening as an abort rejection; every other error is passed on.
fn abort(stage: &str, e: ProtocolError) -> Result<Rejection, ProtocolError> {
    match e {
        ProtocolError::InconsistentOpening { reason, .. } => Ok(Rejection::OpeningFailed {
            stage: stage.to_string(),
            reason,
        }),
        other => Err(other),
    }
}

/// `count` triples of `phase` from the source.
fn take(
    source: &mut (dyn TripleSource + Send),
    phase: &str,
    count: usize,
) -> Result<Vec<Triple>, ProtocolError> {
    source
        .take(phase, count)
        .map_err(ProtocolError::TriplesUnavailable)
}

//! Sampling and dealing of a member's nonce contribution.
//!
//! **What.** `sample_contribution` draws a member's contribution, uniform in `[-(b - 1), b]`
//! per coefficient. `deal_contribution` shares it with every member and returns this
//! member's share of the pooled nonce and the shares it received.
//!
//! **How to use.** Call both with the same private generator, in this order; every member
//! deals in the same round. The generator is drawn in a fixed order (all coefficients, then
//! the sharing polynomials coefficient by coefficient), so a deterministic generator gives a
//! reproducible run.
//!
//! **How it works.** Each coefficient `v` is shared by a polynomial `v + r_1 x + ... +
//! r_{T-1} x^{T-1}` with uniform `r_i`, evaluated at the party ids `1..=n`. The share for
//! party `j` of all coefficients goes to `j` in one message (a `Vec<u32>` in the bincode
//! layout of `checked_open::encode_values`). The pooled share is the sum, per coefficient, of
//! the shares received from all dealers, this member's own included.

use rand::{CryptoRng, Rng, RngCore};

use super::super::checked_open::{decode_values, encode_values, Q};
use super::super::{tamper, Ctx, ProtocolError};
use super::params::NonceParams;
use super::{committee, sorted_peers};
use crate::transport::{Round, Transport};
use talus_core::sharing::PartyId;

/// A member's contribution: `L * N` coefficients, each `g` in `[-(b - 1), b]`, as canonical
/// field elements (`g mod q`).
pub fn sample_contribution<R: RngCore + CryptoRng + ?Sized>(
    params: &NonceParams,
    rng: &mut R,
) -> Vec<u64> {
    let bound = params.bound;
    let lowest = bound as i64 - 1;
    (0..params.coefficients)
        .map(|_| {
            let draw = rng.gen_range(0..2 * bound);
            canonical(draw as i64 - lowest)
        })
        .collect()
}

/// `v mod q` in `[0, q)`.
fn canonical(v: i64) -> u64 {
    let q = Q as i64;
    ((v % q + q) % q) as u64
}

/// This member's view of the dealt nonce.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DealtNonce {
    /// The contribution this member dealt (after the fault injector saw it).
    pub contribution: Vec<u64>,
    /// This member's share of the pooled nonce, per coefficient, in `[0, q)`: the sum of
    /// `by_dealer`. The range check does not read this field; it returns the sum of the
    /// dealings it checked (`range_check::CheckedNonce`), so an edited `pooled` has no effect.
    pub pooled: Vec<u32>,
    /// The shares received from each dealer, as sent (index `d - 1` for dealer `d`; this
    /// member's own shares included).
    pub by_dealer: Vec<Vec<u32>>,
}

/// Shares `contribution` with the committee in `round` and collects the other members'
/// dealings.
///
/// Returns this member's [`DealtNonce`]. Fails with [`ProtocolError::Unsupported`] unless the
/// committee ids are `1..=n`, with [`ProtocolError::Malformed`] if a dealer's message does not
/// hold one share per coefficient, and with [`ProtocolError::Transport`] on a transport
/// failure.
pub async fn deal_contribution<T: Transport, R: RngCore + CryptoRng + ?Sized>(
    ctx: Ctx<'_, T>,
    rng: &mut R,
    contribution: &[u64],
    round: Round,
) -> Result<DealtNonce, ProtocolError> {
    let ids = committee(ctx)?;
    let n = ids.len();
    let mut values = contribution.to_vec();
    tamper!(ctx, NonceContribution, Field, values);
    let mut shares = share_all(&values, ctx.threshold(), n, rng);
    tamper!(ctx, NonceShares, Field, shares);
    for to in sorted_peers(ctx) {
        let column = share_column(&shares, n, to);
        ctx.net().send_to(round, to, encode_values(&column)).await?;
    }
    let by_dealer = collect_dealings(ctx, round, &shares, n, values.len()).await?;
    let pooled = pool(&by_dealer, values.len());
    Ok(DealtNonce {
        contribution: values,
        pooled,
        by_dealer,
    })
}

/// Shares of `value` for the parties `1..=n` from a random polynomial of degree `t - 1`;
/// index `p - 1` holds party `p`'s share.
pub(super) fn share<R: RngCore + CryptoRng + ?Sized>(
    value: u64,
    t: usize,
    n: usize,
    rng: &mut R,
) -> Vec<u64> {
    let mut coefficients = Vec::with_capacity(t);
    coefficients.push(value % Q);
    for _ in 1..t {
        coefficients.push(rng.gen_range(0..Q));
    }
    (1..=n as u64).map(|x| horner(&coefficients, x)).collect()
}

/// The polynomial with `coefficients` (constant first) at `x`, mod q.
fn horner(coefficients: &[u64], x: u64) -> u64 {
    coefficients
        .iter()
        .rev()
        .fold(0, |acc, &c| (acc * x + c) % Q)
}

/// The shares of every value, flat: index `c * n + (p - 1)` is party `p`'s share of value `c`.
fn share_all<R: RngCore + CryptoRng + ?Sized>(
    values: &[u64],
    t: usize,
    n: usize,
    rng: &mut R,
) -> Vec<u64> {
    let mut flat = Vec::with_capacity(values.len() * n);
    for &v in values {
        flat.extend(share(v, t, n, rng));
    }
    flat
}

/// Party `to`'s shares of every value, from the flat layout of [`share_all`].
pub(super) fn share_column(flat: &[u64], n: usize, to: PartyId) -> Vec<u32> {
    let p = (to - 1) as usize;
    flat.chunks(n).map(|row| row[p] as u32).collect()
}

/// The dealings of all members (index `d - 1`), this member's own from `own`.
async fn collect_dealings<T: Transport>(
    ctx: Ctx<'_, T>,
    round: Round,
    own: &[u64],
    n: usize,
    len: usize,
) -> Result<Vec<Vec<u32>>, ProtocolError> {
    let received = ctx.net().recv_round(round, &sorted_peers(ctx)).await?;
    let mut by_dealer = vec![Vec::new(); n];
    for (from, payload) in received {
        let values = decode_values(&payload).ok_or(ProtocolError::Malformed { round, from })?;
        if values.len() != len {
            return Err(ProtocolError::Malformed { round, from });
        }
        by_dealer[(from - 1) as usize] = values;
    }
    let me = ctx.my_id();
    by_dealer[(me - 1) as usize] = share_column(own, n, me);
    Ok(by_dealer)
}

/// Per coefficient, the sum of the shares of all dealers, mod q.
pub(super) fn pool(by_dealer: &[Vec<u32>], len: usize) -> Vec<u32> {
    (0..len)
        .map(|c| {
            let sum: u64 = by_dealer.iter().map(|d| u64::from(d[c])).sum();
            (sum % Q) as u32
        })
        .collect()
}

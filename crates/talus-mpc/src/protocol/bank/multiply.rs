//! Multiplication of shared values during bank generation.
//!
//! **What.** [`Flights::king_multiply`] computes this party's degree-`(T-1)` shares of inner
//! products `sum_k x_k y_k` of shared vectors, one per call, with double sharings and a
//! rotating "king" party. [`Flights::beaver_multiply`] computes lane-wise products with
//! verified Beaver triples and a checked opening.
//!
//! **How to use.** `king_multiply` consumes one double sharing per call from the end of
//! `pairs`, and advances the king counter `king` by one per call (the counter runs across all
//! calls of one triple batch). `beaver_multiply` consumes one triple per lane from a
//! [`TripleBank`].
//!
//! **How it works.** King multiplication: each party adds `[r]_{2(T-1)}` to its local product
//! share (a degree-`2(T-1)` sharing of the inner product) and sends the sum to the call's
//! king; the king reconstructs the masked value `e` from all `n` shares (rejecting shares off
//! one degree-`2(T-1)` polynomial), deals a fresh degree-`(T-1)` sharing of `e`, and every
//! party subtracts `[r]_{T-1}`. All calls of a group share two flights. Beaver multiplication
//! opens `d = x - a` and `e = y - b` with checked openings of degree `T - 1` and computes
//! `c + e a + d b + d e`.

use rand::{CryptoRng, RngCore};

use super::super::ProtocolError;
use super::field::{decode_all, encode_all, Field};
use super::flights::Flights;
use super::poly::{evaluate, points, random_poly, Reconstructor};
use crate::transport::Transport;

/// One inner product to compute: this party's shares of `x` and of `y`.
pub(super) type InnerProduct<F> = (Vec<F>, Vec<F>);

/// Verified triples consumed in order, each exactly once.
pub(super) struct TripleBank<F> {
    pub(super) triples: Vec<(F, F, F)>,
    pub(super) next: usize,
}

impl<F: Field> TripleBank<F> {
    /// The next `count` triples. Fails with [`ProtocolError::TriplesExhausted`] if fewer are left.
    fn take(&mut self, count: usize) -> Result<&[(F, F, F)], ProtocolError> {
        let available = self.triples.len() - self.next;
        if count > available {
            return Err(ProtocolError::TriplesExhausted {
                needed: count,
                available,
            });
        }
        let lo = self.next;
        self.next += count;
        Ok(&self.triples[lo..lo + count])
    }
}

/// The values a party received in one flight, read in order per sender.
struct Cursor<F> {
    values: Vec<Vec<F>>,
    next: Vec<usize>,
}

impl<F: Field> Cursor<F> {
    fn new(values: Vec<Vec<F>>) -> Self {
        let next = vec![0; values.len()];
        Self { values, next }
    }

    /// The next value from party index `from`.
    fn take(&mut self, from: usize, round: u64) -> Result<F, ProtocolError> {
        let malformed = ProtocolError::Malformed {
            round,
            from: from as u32 + 1,
        };
        let value = *self.values[from].get(self.next[from]).ok_or(malformed)?;
        self.next[from] += 1;
        Ok(value)
    }
}

/// Decode every member's message of a flight as a vector of field elements.
fn decode_flight<F: Field>(received: &[Vec<u8>], round: u64) -> Result<Vec<Vec<F>>, ProtocolError> {
    received
        .iter()
        .enumerate()
        .map(|(i, bytes)| {
            decode_all(bytes).ok_or(ProtocolError::Malformed {
                round,
                from: i as u32 + 1,
            })
        })
        .collect()
}

impl<T: Transport> Flights<'_, T> {
    /// This party's shares of the inner products `calls`, with one double sharing per call
    /// from `pairs` and kings `king, king + 1, ...` (mod n). Fails with
    /// [`ProtocolError::CheckFailed`] if a king's shares are inconsistent or the double
    /// sharings run out, and with [`ProtocolError::Malformed`] on a message of the wrong length.
    pub(super) async fn king_multiply<F: Field, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        king: &mut usize,
        calls: &[InnerProduct<F>],
        pairs: &mut Vec<(F, F)>,
    ) -> Result<Vec<F>, ProtocolError> {
        let n = self.n();
        let me = self.me();
        let mut kings = Vec::with_capacity(calls.len());
        let mut masks_low = Vec::with_capacity(calls.len());
        let mut to_kings: Vec<Vec<F>> = vec![Vec::new(); n];
        for (xs, ys) in calls {
            let (low, high) = pairs
                .pop()
                .ok_or_else(|| ProtocolError::CheckFailed("double pairs exhausted".into()))?;
            masks_low.push(low);
            let k = *king % n;
            *king += 1;
            kings.push(k);
            let masked = xs
                .iter()
                .zip(ys)
                .fold(high, |acc, (x, y)| acc.add(x.mul(*y)));
            to_kings[k].push(masked);
        }
        let messages: Vec<Vec<u8>> = to_kings.iter().map(|v| encode_all(v)).collect();
        let received = self.exchange(messages).await?;
        let mut from_members = Cursor::new(decode_flight::<F>(&received, self.round)?);
        let replies = self.king_replies(rng, &kings, me, &mut from_members)?;
        let messages: Vec<Vec<u8>> = replies.iter().map(|v| encode_all(v)).collect();
        let received = self.exchange(messages).await?;
        let mut from_kings = Cursor::new(decode_flight::<F>(&received, self.round)?);
        let mut out = Vec::with_capacity(calls.len());
        for (j, &k) in kings.iter().enumerate() {
            let fresh = from_kings.take(k, self.round)?;
            out.push(fresh.sub(masks_low[j]));
        }
        Ok(out)
    }

    /// As king of some calls: open each masked value and deal a fresh degree-`(T-1)` sharing of
    /// it. Returns the shares per recipient, in call order.
    fn king_replies<F: Field, R: RngCore + ?Sized>(
        &self,
        rng: &mut R,
        kings: &[usize],
        me: usize,
        received: &mut Cursor<F>,
    ) -> Result<Vec<Vec<F>>, ProtocolError> {
        let n = self.n();
        let degree = self.ctx.threshold() - 1;
        let opener = Reconstructor::<F>::new(n, 2 * degree);
        let xs = points::<F>(n);
        let mut replies: Vec<Vec<F>> = vec![Vec::new(); n];
        for &k in kings.iter().filter(|&&k| k == me) {
            debug_assert_eq!(k, me);
            let shares = (0..n)
                .map(|x| received.take(x, self.round))
                .collect::<Result<Vec<F>, _>>()?;
            let masked = opener
                .open(&shares)
                .ok_or_else(|| ProtocolError::CheckFailed("degree-2t".into()))?;
            let poly = random_poly(rng, masked, degree);
            for (x, reply) in replies.iter_mut().enumerate() {
                reply.push(evaluate(&poly, xs[x]));
            }
        }
        Ok(replies)
    }

    /// This party's shares of `x_j y_j` for every lane `j`, with one triple per lane from
    /// `bank` and one checked opening. Fails with [`ProtocolError::TriplesExhausted`] if the
    /// bank runs out and with [`ProtocolError::CheckFailed`] if an opening is inconsistent.
    pub(super) async fn beaver_multiply<F: Field>(
        &mut self,
        xs: &[F],
        ys: &[F],
        bank: &mut TripleBank<F>,
    ) -> Result<Vec<F>, ProtocolError> {
        let triples = bank.take(xs.len())?.to_vec();
        let mut masked = Vec::with_capacity(2 * xs.len());
        for (j, (x, y)) in xs.iter().zip(ys).enumerate() {
            masked.push(x.sub(triples[j].0));
            masked.push(y.sub(triples[j].1));
        }
        let received = self.exchange_same(encode_all(&masked)).await?;
        let parts = decode_flight::<F>(&received, self.round)?;
        let opener = Reconstructor::<F>::new(self.n(), self.ctx.threshold() - 1);
        let mut out = Vec::with_capacity(xs.len());
        for (j, &(a, b, c)) in triples.iter().enumerate() {
            let d = self.open_lane(&opener, &parts, 2 * j, "d")?;
            let e = self.open_lane(&opener, &parts, 2 * j + 1, "e")?;
            out.push(c.add(e.mul(a)).add(d.mul(b)).add(d.mul(e)));
        }
        Ok(out)
    }

    /// The opening of position `pos` of every member's vector `parts`.
    fn open_lane<F: Field>(
        &self,
        opener: &Reconstructor<F>,
        parts: &[Vec<F>],
        pos: usize,
        what: &str,
    ) -> Result<F, ProtocolError> {
        let mut shares = Vec::with_capacity(parts.len());
        for (i, part) in parts.iter().enumerate() {
            let share = part.get(pos).ok_or(ProtocolError::Malformed {
                round: self.round,
                from: i as u32 + 1,
            })?;
            shares.push(*share);
        }
        opener
            .open(&shares)
            .ok_or_else(|| ProtocolError::CheckFailed(format!("checked opening of {what} failed")))
    }
}

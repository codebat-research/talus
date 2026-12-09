//! Shared randomness for one triple batch: random sharings and double sharings, from one
//! dealing flight.
//!
//! **What.** [`Flights::deal_randomness`] gives this party its shares of
//! * random degree-`(T-1)` sharings in the base field (the factors `a`, `b` of the triples),
//! * double sharings `([r]_{T-1}, [r]_{2(T-1)})` in the base field (for the products `c`),
//! * random sharings and double sharings in the check field (for the product check),
//!
//! where `T` is the threshold. Each is uniform and unknown to any `T - 1` parties.
//!
//! **How to use.** Ask for a number of extraction batches of each kind; each batch yields `T`
//! outputs ([`super::params::outputs_per_batch`]).
//!
//! **How it works.** Every party deals one sharing (or one pair of sharings of the same secret)
//! per batch to all parties in a single flight; then every party applies the same Vandermonde
//! extraction ([`super::poly::extract`]) to the `n` dealings of a batch. With at most `T - 1`
//! corrupt dealers and `n >= 2T - 1`, the `T` outputs are uniform. The message to party `x` is
//! the concatenation of its evaluations: base-field values first (random batches, then the two
//! sharings of each double batch), then the check-field values (one random batch, then the
//! double batches).

use rand::{CryptoRng, RngCore};

use super::super::ProtocolError;
use super::field::{decode_all, Field};
use super::flights::Flights;
use super::params::outputs_per_batch;
use super::poly::{evaluate, extract, points, random_poly};
use crate::transport::Transport;

/// This party's shares from one dealing flight.
pub(super) struct Randomness<B, K> {
    /// Random base-field sharings.
    pub(super) base_random: Vec<B>,
    /// Base-field double sharings `(degree T-1, degree 2(T-1))`.
    pub(super) base_double: Vec<(B, B)>,
    /// Random check-field sharings.
    pub(super) check_random: Vec<K>,
    /// Check-field double sharings.
    pub(super) check_double: Vec<(K, K)>,
}

/// How many extraction batches of each kind one dealing flight deals.
#[derive(Clone, Copy)]
pub(super) struct DealingSizes {
    pub(super) base_random: usize,
    pub(super) base_double: usize,
    /// Check-field random batches: always one.
    pub(super) check_random: usize,
    pub(super) check_double: usize,
}

/// Appends the evaluations of `poly` at every party's point to that party's message.
fn push_evaluations<F: Field>(messages: &mut [Vec<u8>], poly: &[F], xs: &[F]) {
    for (message, x) in messages.iter_mut().zip(xs) {
        evaluate(poly, *x).encode(message);
    }
}

/// Deals `random` single sharings and `double` double sharings of fresh secrets.
fn deal<F: Field, R: RngCore + ?Sized>(
    rng: &mut R,
    messages: &mut [Vec<u8>],
    random: usize,
    double: usize,
    degree: usize,
) {
    let xs = points::<F>(messages.len());
    for _ in 0..random {
        let secret = F::random(rng);
        let poly = random_poly(rng, secret, degree);
        push_evaluations(messages, &poly, &xs);
    }
    for _ in 0..double {
        let secret = F::random(rng);
        let low = random_poly(rng, secret, degree);
        let high = random_poly(rng, secret, 2 * degree);
        push_evaluations(messages, &low, &xs);
        push_evaluations(messages, &high, &xs);
    }
}

/// One dealer's values, split into its single sharings and the two halves of its doubles.
struct DealerValues<F> {
    random: Vec<F>,
    low: Vec<F>,
    high: Vec<F>,
}

fn split_dealer<F: Field>(values: &[F], random: usize, double: usize) -> DealerValues<F> {
    DealerValues {
        random: values[..random].to_vec(),
        low: (0..double).map(|j| values[random + 2 * j]).collect(),
        high: (0..double).map(|j| values[random + 2 * j + 1]).collect(),
    }
}

/// Extraction of every dealer's values: the single sharings and the double pairs.
fn extract_all<F: Field>(
    dealers: &[DealerValues<F>],
    random: usize,
    double: usize,
    outputs: usize,
) -> (Vec<F>, Vec<(F, F)>) {
    let singles: Vec<Vec<F>> = dealers.iter().map(|d| d.random.clone()).collect();
    let lows: Vec<Vec<F>> = dealers.iter().map(|d| d.low.clone()).collect();
    let highs: Vec<Vec<F>> = dealers.iter().map(|d| d.high.clone()).collect();
    let random_out = extract(&singles, random, outputs);
    let low_out = extract(&lows, double, outputs);
    let high_out = extract(&highs, double, outputs);
    (random_out, low_out.into_iter().zip(high_out).collect())
}

impl<T: Transport> Flights<'_, T> {
    /// One dealing flight of the sizes `sizes`. Fails with [`ProtocolError::Malformed`] if a
    /// dealing has the wrong length or a non-canonical value, and on transport failures.
    pub(super) async fn deal_randomness<B: Field, K: Field, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        sizes: DealingSizes,
    ) -> Result<Randomness<B, K>, ProtocolError> {
        let n = self.n();
        let degree = self.ctx.threshold() - 1;
        let mut messages = vec![Vec::new(); n];
        deal::<B, R>(
            rng,
            &mut messages,
            sizes.base_random,
            sizes.base_double,
            degree,
        );
        deal::<K, R>(
            rng,
            &mut messages,
            sizes.check_random,
            sizes.check_double,
            degree,
        );
        let received = self.exchange(messages).await?;
        let base_bytes = (sizes.base_random + 2 * sizes.base_double) * B::ENCODED_BYTES;
        let check_bytes = (sizes.check_random + 2 * sizes.check_double) * K::ENCODED_BYTES;
        let mut base = Vec::with_capacity(n);
        let mut check = Vec::with_capacity(n);
        for (i, v) in received.iter().enumerate() {
            let malformed = ProtocolError::Malformed {
                round: self.round,
                from: i as u32 + 1,
            };
            if v.len() != base_bytes + check_bytes {
                return Err(malformed);
            }
            let bv: Vec<B> = decode_all(&v[..base_bytes]).ok_or(malformed.clone())?;
            let kv: Vec<K> = decode_all(&v[base_bytes..]).ok_or(malformed)?;
            base.push(split_dealer(&bv, sizes.base_random, sizes.base_double));
            check.push(split_dealer(&kv, sizes.check_random, sizes.check_double));
        }
        let outputs = outputs_per_batch(self.ctx.threshold());
        let (base_random, base_double) =
            extract_all(&base, sizes.base_random, sizes.base_double, outputs);
        let (check_random, check_double) =
            extract_all(&check, sizes.check_random, sizes.check_double, outputs);
        Ok(Randomness {
            base_random,
            base_double,
            check_random,
            check_double,
        })
    }
}

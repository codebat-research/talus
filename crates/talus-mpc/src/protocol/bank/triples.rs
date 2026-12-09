//! Verified Beaver triples: generation of a batch and its public-coin product check.
//!
//! **What.** [`Flights::verified_triples`] produces this party's shares of `m` triples
//! `(a, b, c = a b)` over a base field `B` (F_q or GF(2^8)), and checks the whole batch at once
//! in a check field `K` that contains `B`. The batch is usable only if every party's check
//! passed and all parties agree on the check transcript (the VALID vote, [`super::manifest`]).
//!
//! **How to use.** Call it with the batch size and a tag that is unique within the run; the
//! tag and size bind the batch's coins and its VALID digest. Do not use the triples unless
//! the returned `usable` is true.
//!
//! **How it works.** (paper: preprocessing, verified triples)
//! 1. One dealing flight gives random sharings `a_j`, `b_j` and double sharings; the products
//!    `c_j` come from one round of king multiplication ([`super::multiply`]). A corrupt party
//!    can add an error to a `c_j`, which the check below catches.
//! 2. Embed into `K` and draw a public coin `r`. The batch is correct iff (with overwhelming
//!    probability over `r`) `sum_j r^j a_j b_j = sum_j r^j c_j`: an inner product of the
//!    vectors `(r^j a_j)` and `(b_j)` claimed equal to the shared value `c`.
//! 3. Compress the inner-product claim: split both vectors into
//!    [`PRODUCT_CHECK_FAN_IN`] groups, view group `i` as the value at point `i + 1` of
//!    polynomials `f`, `g` of degree `fan_in - 1`, compute the inner products at the extra
//!    points `fan_in + 1 ..= 2 fan_in - 1` by king multiplication, derive the remaining one from
//!    the claim, and recurse on `f(rho)`, `g(rho)` and `h(rho)` at a fresh coin `rho` (one layer).
//! 4. When at most `fan_in` entries remain, mask the claim with one random pair `(x0, y0)`, do
//!    one last such step, and open the three values `f(rho)`, `g(rho)`, `h(rho)`: the check
//!    passes iff the first two multiply to the third.
//! 5. VALID: exchange the digest of the batch's coins and opened values (or an empty vote).

use rand::{CryptoRng, RngCore};

use super::super::ProtocolError;
use super::dealing::{DealingSizes, Randomness};
use super::extension::CheckField;
use super::field::{decode_all, encode_all, Field};
use super::flights::Flights;
use super::manifest::{all_agree, vote, Manifest};
use super::multiply::InnerProduct;
use super::params::{batches_for, outputs_per_batch, PRODUCT_CHECK_FAN_IN};
use super::poly::{combine, lagrange_at, points, Reconstructor};
use crate::transport::Transport;

/// This party's shares of one batch of triples.
pub(super) struct TripleBatch<B> {
    pub(super) a: Vec<B>,
    pub(super) b: Vec<B>,
    pub(super) c: Vec<B>,
    /// Whether every party passed the check and agreed on its transcript.
    pub(super) usable: bool,
}

/// Number of compression layers for an inner product of length `m`.
fn layer_count(m: usize) -> usize {
    let mut layers = 0;
    let mut len = m;
    while len > PRODUCT_CHECK_FAN_IN {
        len = len.div_ceil(PRODUCT_CHECK_FAN_IN);
        layers += 1;
    }
    layers
}

/// King-multiplication calls of the whole check of a batch of `m`: `2 (fan_in - 1)` per layer
/// and `2 fan_in` for the final step.
fn check_calls(m: usize) -> usize {
    layer_count(m) * 2 * (PRODUCT_CHECK_FAN_IN - 1) + 2 * PRODUCT_CHECK_FAN_IN
}

/// The inner-product claim under compression: `<a, b> = c`, and the check-field randomness
/// still available.
struct Claim<K> {
    a: Vec<K>,
    b: Vec<K>,
    c: K,
    random: Vec<K>,
    double: Vec<(K, K)>,
    /// Commitments and seeds of the batch's coins (for the VALID digest).
    log: Vec<u8>,
    layers: usize,
}

impl<T: Transport> Flights<'_, T> {
    /// A verified batch of `m >= 1` triples over `B`, checked in `K` (`embed` maps `B` into
    /// `K`). Fails on transport errors, malformed messages and inconsistent openings; a failed
    /// product check is not an error but `usable == false`.
    pub(super) async fn verified_triples<
        B: Field,
        K: CheckField,
        R: RngCore + CryptoRng + ?Sized,
    >(
        &mut self,
        rng: &mut R,
        m: usize,
        tag: &str,
        embed: fn(B) -> K,
    ) -> Result<TripleBatch<B>, ProtocolError> {
        let batch_id = format!("{}|bank|{tag}|{m}", self.context);
        let outputs = outputs_per_batch(self.ctx.threshold());
        let sizes = DealingSizes {
            base_random: batches_for(2 * m, outputs),
            base_double: batches_for(m, outputs),
            check_random: 1,
            check_double: batches_for(check_calls(m), outputs),
        };
        let dealt: Randomness<B, K> = self.deal_randomness(rng, sizes).await?;
        let mut base_random = dealt.base_random;
        let mut base_double = dealt.base_double;
        let xs: Vec<B> = (0..m)
            .map(|_| base_random.pop().expect("dealt for 2m"))
            .collect();
        let ys: Vec<B> = (0..m)
            .map(|_| base_random.pop().expect("dealt for 2m"))
            .collect();
        let mut king = 0usize;
        let calls: Vec<InnerProduct<B>> = (0..m).map(|j| (vec![xs[j]], vec![ys[j]])).collect();
        let zs = self
            .king_multiply(rng, &mut king, &calls, &mut base_double)
            .await?;
        let (a, b, c, log) = self
            .weighted_claim(rng, [&xs, &ys, &zs], embed, &batch_id)
            .await?;
        let mut claim = Claim {
            a,
            b,
            c,
            random: dealt.check_random,
            double: dealt.check_double,
            log,
            layers: 0,
        };
        while claim.a.len() > PRODUCT_CHECK_FAN_IN {
            self.compress(rng, &mut king, &mut claim, &batch_id).await?;
        }
        let usable = self.final_check(rng, &mut king, claim, &batch_id).await?;
        Ok(TripleBatch {
            a: xs,
            b: ys,
            c: zs,
            usable,
        })
    }

    /// The claim `sum_j r^j x_j y_j = sum_j r^j z_j` in `K` at a public coin `r`, as the
    /// vectors `(r^j x_j)`, `(y_j)`, the value `sum_j r^j z_j`, and the coin's log.
    async fn weighted_claim<B: Field, K: CheckField, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        [xs, ys, zs]: [&[B]; 3],
        embed: fn(B) -> K,
        batch_id: &str,
    ) -> Result<(Vec<K>, Vec<K>, K, Vec<u8>), ProtocolError> {
        let mut log = Vec::new();
        let r: K = self
            .coin(rng, &format!("{batch_id}|delin"), &mut log)
            .await?;
        let mut powers = vec![K::one()];
        for _ in 1..xs.len() {
            let last = *powers.last().expect("non-empty");
            powers.push(last.mul(r));
        }
        let a: Vec<K> = xs
            .iter()
            .zip(&powers)
            .map(|(x, p)| p.mul(embed(*x)))
            .collect();
        let b: Vec<K> = ys.iter().map(|y| embed(*y)).collect();
        let c = zs
            .iter()
            .zip(&powers)
            .fold(K::zero(), |acc, (z, p)| acc.add(p.mul(embed(*z))));
        Ok((a, b, c, log))
    }

    /// One compression layer: the claim on vectors of length `L` becomes a claim on length
    /// `ceil(L / fan_in)`.
    async fn compress<K: CheckField, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        king: &mut usize,
        claim: &mut Claim<K>,
        batch_id: &str,
    ) -> Result<(), ProtocolError> {
        let fan_in = PRODUCT_CHECK_FAN_IN;
        claim.layers += 1;
        while !claim.a.len().is_multiple_of(fan_in) {
            claim.a.push(K::zero());
            claim.b.push(K::zero());
        }
        let len = claim.a.len() / fan_in;
        let nodes = points::<K>(2 * fan_in + 1);
        let group = |v: &[K], i: usize| v[i * len..(i + 1) * len].to_vec();
        let at_node = |v: &[K], weights: &[K]| -> Vec<K> {
            (0..len)
                .map(|j| {
                    (0..fan_in).fold(K::zero(), |acc, i| acc.add(weights[i].mul(v[i * len + j])))
                })
                .collect()
        };
        let mut calls: Vec<InnerProduct<K>> = (0..fan_in - 1)
            .map(|i| (group(&claim.a, i), group(&claim.b, i)))
            .collect();
        for node in fan_in..2 * fan_in - 1 {
            let weights = lagrange_at(&nodes[..fan_in], nodes[node]);
            calls.push((at_node(&claim.a, &weights), at_node(&claim.b, &weights)));
        }
        let products = self
            .king_multiply(rng, king, &calls, &mut claim.double)
            .await?;
        let mut h_values: Vec<K> = products[..fan_in - 1].to_vec();
        let last = h_values.iter().fold(claim.c, |acc, v| acc.sub(*v));
        h_values.push(last);
        h_values.extend_from_slice(&products[fan_in - 1..]);
        let rho: K = self
            .coin(
                rng,
                &format!("{batch_id}|round{}", claim.layers),
                &mut claim.log,
            )
            .await?;
        if nodes[..fan_in].contains(&rho) {
            return Err(ProtocolError::CheckFailed("node abort".into()));
        }
        let at_rho = lagrange_at(&nodes[..fan_in], rho);
        let h_at_rho = lagrange_at(&nodes[..2 * fan_in - 1], rho);
        claim.a = at_node(&claim.a, &at_rho);
        claim.b = at_node(&claim.b, &at_rho);
        claim.c = combine(&h_at_rho, &h_values);
        Ok(())
    }

    /// The last step on at most `fan_in` entries, masked by a random pair, then the opening and
    /// the VALID vote. Returns whether the batch is usable.
    async fn final_check<K: CheckField, R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        king: &mut usize,
        mut claim: Claim<K>,
        batch_id: &str,
    ) -> Result<bool, ProtocolError> {
        let fan_in = PRODUCT_CHECK_FAN_IN;
        while claim.a.len() < fan_in {
            claim.a.push(K::zero());
            claim.b.push(K::zero());
        }
        let nodes = points::<K>(2 * fan_in + 1);
        let x0 = claim
            .random
            .pop()
            .ok_or_else(|| ProtocolError::Shape("check randomness exhausted".into()))?;
        let y0 = claim
            .random
            .pop()
            .ok_or_else(|| ProtocolError::Shape("check randomness exhausted".into()))?;
        let tx: Vec<K> = std::iter::once(x0).chain(claim.a.iter().copied()).collect();
        let ty: Vec<K> = std::iter::once(y0).chain(claim.b.iter().copied()).collect();
        let mut calls: Vec<InnerProduct<K>> = vec![(vec![x0], vec![y0])];
        for i in 0..fan_in - 1 {
            calls.push((vec![claim.a[i]], vec![claim.b[i]]));
        }
        for node in fan_in + 1..2 * fan_in + 1 {
            let weights = lagrange_at(&nodes[..fan_in + 1], nodes[node]);
            calls.push((vec![combine(&weights, &tx)], vec![combine(&weights, &ty)]));
        }
        let products = self
            .king_multiply(rng, king, &calls, &mut claim.double)
            .await?;
        let mut tz = vec![products[0]];
        let mut last = claim.c;
        for p in &products[1..fan_in] {
            tz.push(*p);
            last = last.sub(*p);
        }
        tz.push(last);
        tz.extend_from_slice(&products[fan_in..2 * fan_in]);
        let rho: K = self
            .coin(rng, &format!("{batch_id}|final"), &mut claim.log)
            .await?;
        if nodes[..fan_in + 1].contains(&rho) {
            return Err(ProtocolError::CheckFailed("node abort".into()));
        }
        let f_weights = lagrange_at(&nodes[..fan_in + 1], rho);
        let h_weights = lagrange_at(&nodes[..2 * fan_in + 1], rho);
        let opened = [
            combine(&f_weights, &tx),
            combine(&f_weights, &ty),
            combine(&h_weights, &tz),
        ];
        self.open_and_vote(&opened, &claim.log, batch_id).await
    }

    /// Open the final `(f, g, h)`, test `f g = h`, and run the VALID vote.
    async fn open_and_vote<K: CheckField>(
        &mut self,
        mine: &[K; 3],
        log: &[u8],
        batch_id: &str,
    ) -> Result<bool, ProtocolError> {
        let received = self.exchange_same(encode_all(mine)).await?;
        let n = self.n();
        let mut shares = [vec![K::zero(); n], vec![K::zero(); n], vec![K::zero(); n]];
        for (x, bytes) in received.iter().enumerate() {
            let malformed = ProtocolError::Malformed {
                round: self.round,
                from: x as u32 + 1,
            };
            let values: Vec<K> = decode_all(bytes).ok_or(malformed.clone())?;
            if values.len() < 3 {
                return Err(malformed);
            }
            for t in 0..3 {
                shares[t][x] = values[t];
            }
        }
        let opener = Reconstructor::<K>::new(n, self.ctx.threshold() - 1);
        let values: Vec<Option<K>> = shares.iter().map(|s| opener.open(s)).collect();
        let passed = match (values[0], values[1], values[2]) {
            (Some(f), Some(g), Some(h)) => f.mul(g) == h,
            _ => false,
        };
        let mut manifest = Manifest::new(self.encoding);
        manifest.update(batch_id.as_bytes());
        manifest.update(log);
        if passed {
            for v in values.iter().flatten() {
                manifest.update(&encode_all(&[*v]));
            }
        }
        let digest = manifest.digest(batch_id, &mut self.hash_counts);
        let votes = self.exchange_same(vote(&digest, passed)).await?;
        Ok(all_agree(&votes, &digest))
    }
}

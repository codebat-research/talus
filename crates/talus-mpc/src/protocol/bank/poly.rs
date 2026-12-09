//! Shamir sharing over a generic field: dealing, Lagrange interpolation, checked
//! reconstruction, and randomness extraction from many dealings.
//!
//! **What.** The helpers that every part of the bank generation shares. Party `i` (ids `1..=n`)
//! holds the evaluation of a sharing polynomial at the point `i`.
//!
//! **How to use.** [`random_poly`] and [`evaluate`] deal a value; [`Reconstructor`] opens a
//! value from all `n` shares and refuses shares that do not lie on one polynomial of the
//! given degree; [`extract`] turns `n` dealings into `threshold` sharings that are uniform as
//! long as at most `threshold - 1` dealers are corrupt (requires `n >= 2 threshold - 1`).
//!
//! **How it works.** Interpolation uses the Lagrange basis at the first `degree + 1` points;
//! the remaining shares are checked against the interpolating polynomial. Extraction applies
//! the Vandermonde rows `(1, i, i^2, ...)` of the dealer points: output `j` of a batch is
//! `sum_i i^j s_i`, where `s_i` is dealer `i`'s sharing.

use rand::RngCore;

use super::field::Field;

/// `cf[0] + cf[1] x + ...` at `x` (Horner).
pub(super) fn evaluate<F: Field>(cf: &[F], x: F) -> F {
    let mut acc = F::zero();
    for c in cf.iter().rev() {
        acc = acc.mul(x).add(*c);
    }
    acc
}

/// A polynomial of `degree` with constant term `secret` and uniform other coefficients.
pub(super) fn random_poly<F: Field, R: RngCore + ?Sized>(
    rng: &mut R,
    secret: F,
    degree: usize,
) -> Vec<F> {
    let mut cf = vec![secret];
    for _ in 0..degree {
        cf.push(F::random(rng));
    }
    cf
}

/// The evaluation points `1..=count`.
pub(super) fn points<F: Field>(count: usize) -> Vec<F> {
    (1..=count as u64).map(F::from_int).collect()
}

/// The Lagrange coefficients of the interpolation through `nodes`, evaluated at `x0`.
pub(super) fn lagrange_at<F: Field>(nodes: &[F], x0: F) -> Vec<F> {
    (0..nodes.len())
        .map(|i| {
            let mut num = F::one();
            let mut den = F::one();
            for (j, node) in nodes.iter().enumerate() {
                if i != j {
                    num = num.mul(x0.sub(*node));
                    den = den.mul(nodes[i].sub(*node));
                }
            }
            num.mul(den.inverse())
        })
        .collect()
}

/// The sum `sum_i weights[i] values[i]`.
pub(super) fn combine<F: Field>(weights: &[F], values: &[F]) -> F {
    weights
        .iter()
        .zip(values)
        .fold(F::zero(), |acc, (w, v)| acc.add(w.mul(*v)))
}

/// Checked opening of values shared with polynomials of one degree among `n` parties.
pub(super) struct Reconstructor<F> {
    degree: usize,
    /// Lagrange coefficients at 0 through the first `degree + 1` points.
    at_zero: Vec<F>,
    /// For each further point, the Lagrange coefficients at that point.
    at_extra: Vec<Vec<F>>,
}

impl<F: Field> Reconstructor<F> {
    /// The reconstructor for `n` parties and sharings of `degree`. Needs `n > degree`.
    pub(super) fn new(n: usize, degree: usize) -> Self {
        let nodes = points::<F>(n);
        let basis = &nodes[..degree + 1];
        let at_zero = lagrange_at(basis, F::zero());
        let at_extra = nodes[degree + 1..]
            .iter()
            .map(|x| lagrange_at(basis, *x))
            .collect();
        Self {
            degree,
            at_zero,
            at_extra,
        }
    }

    /// The secret behind `shares` (party `i` at index `i - 1`), or `None` if a share beyond the
    /// first `degree + 1` does not lie on their polynomial.
    pub(super) fn open(&self, shares: &[F]) -> Option<F> {
        let basis = &shares[..self.degree + 1];
        for (k, weights) in self.at_extra.iter().enumerate() {
            if combine(weights, basis) != shares[self.degree + 1 + k] {
                return None;
            }
        }
        Some(combine(&self.at_zero, basis))
    }
}

/// Randomness extraction: `received[i]` holds dealer `i + 1`'s shares, one per batch. For each
/// batch, returns `outputs` combinations, batch-major: output `j` is
/// `sum_i (i + 1)^j received[i][batch]`.
pub(super) fn extract<F: Field>(received: &[Vec<F>], batches: usize, outputs: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(batches * outputs);
    for batch in 0..batches {
        for j in 0..outputs {
            let mut acc = F::zero();
            for (i, dealer) in received.iter().enumerate() {
                let weight = F::from_int(i as u64 + 1).pow(j as u128);
                acc = acc.add(weight.mul(dealer[batch]));
            }
            out.push(acc);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::super::field::Fq;
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn a_dealt_value_reopens_and_a_bad_share_is_refused() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let poly = random_poly(&mut rng, Fq(42), 2);
        let mut shares: Vec<Fq> = points::<Fq>(5)
            .iter()
            .map(|x| evaluate(&poly, *x))
            .collect();
        let r = Reconstructor::<Fq>::new(5, 2);
        assert_eq!(r.open(&shares), Some(Fq(42)));
        shares[4] = shares[4].add(Fq(1));
        assert_eq!(r.open(&shares), None);
    }
}

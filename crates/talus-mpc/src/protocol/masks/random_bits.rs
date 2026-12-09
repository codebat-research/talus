//! Random bits shared over F_q, from random field elements and the square-root trick.
//!
//! **What.** [`random_bits`] gives this party's shares of `count` uniformly random bits, each
//! shared over F_q with the threshold of the context.
//!
//! **How to use.** Called by the mask selection (`super::full_field_masks`) with a source of
//! verified F_q Beaver triples, the tag of the selection round and the next free round of the
//! square openings, which it advances.
//!
//! **How it works.** For each bit, take a random shared `r` (the `a` part of a fresh triple;
//! the whole triple is consumed), compute `s = r^2` with a second, independent triple and open
//! `s`. A zero square is replaced with a fresh `r` (the retry loop). Then `s != 0` has the two
//! roots `+-t`; with `t` the smaller one, `r / t` is `+1` or `-1` with probability one half
//! each, independent of `s`, so `b = (1 + r / t) / 2` is a uniformly random bit, computed
//! locally on the shares. A non-square `s` means a party cheated, and the run aborts.

use super::super::checked_open::{beaver_products, open_checked, staged, Q};
use super::super::{tamper, Ctx, ProtocolError};
use super::{MaskTripleSource, TripleRequest};
use crate::transport::{Round, Transport};

/// `(q + 1) / 2`, the inverse of 2 mod q.
const INVERSE_OF_TWO: u64 = Q.div_ceil(2);

/// The bits of one call, with what the run reports about them.
pub(super) struct Bits {
    /// This party's shares, one per bit.
    pub(super) shares: Vec<u64>,
    /// The report line `qbits_{tag}[n=..,zero_retries=..,retry_passes=..]`.
    pub(super) note: String,
}

/// Where the shared values come from: the main bank (planned) or the reserve.
struct Draw<'s, S> {
    source: &'s mut S,
    tag: &'s str,
    notes: &'s mut Vec<String>,
}

impl<S: MaskTripleSource> Draw<'_, S> {
    /// `count` triples for `phase`; the note of the source, if any, goes to the report.
    async fn take(
        &mut self,
        phase: String,
        count: usize,
        from_reserve: bool,
    ) -> Result<Vec<super::Triple>, ProtocolError> {
        if count == 0 {
            return Ok(Vec::new());
        }
        let request = TripleRequest {
            phase: &phase,
            count,
            from_reserve,
        };
        let taken = self
            .source
            .take(request)
            .await
            .map_err(ProtocolError::TriplesUnavailable)?;
        if let Some(note) = taken.note {
            self.notes.push(note);
        }
        Ok(taken.triples)
    }
}

/// `count` random bits shared over F_q (see the module documentation). Selection round 0
/// (`tag == "r0"`) draws from the main bank; later rounds and every retry draw from the
/// reserve. `next_round` is the round of the next square opening; it advances by two per
/// opened batch. `notes` collects the source's notes.
pub(super) async fn random_bits<T: Transport, S: MaskTripleSource>(
    ctx: Ctx<'_, T>,
    source: &mut S,
    count: usize,
    tag: &str,
    next_round: &mut Round,
    notes: &mut Vec<String>,
) -> Result<Bits, ProtocolError> {
    let planned = tag == "r0";
    let mut draw = Draw { source, tag, notes };
    let roots = draw
        .take(format!("mbit_src_{}", draw.tag), count, !planned)
        .await?;
    let squarers = draw
        .take(format!("mbit_sq_{}", draw.tag), count, !planned)
        .await?;
    let mut r: Vec<u64> = roots.iter().map(|t| u64::from(t.0) % Q).collect();
    let first_round = *next_round + 1;
    let mut s = open_squares(ctx, &r, &squarers, next_round).await?;
    tamper!(
        ctx,
        OpenedSquares,
        FieldAt {
            round: first_round,
            values: &mut s
        }
    );
    let (retried, passes) = retry_zero_squares(ctx, &mut draw, &mut r, &mut s, next_round).await?;
    let shares = bits_from_roots(&r, &s)?;
    let note = format!("qbits_{tag}[n={count},zero_retries={retried},retry_passes={passes}]");
    Ok(Bits { shares, note })
}

/// Replaces every `r` whose square opened to zero with a fresh one, until no square is zero.
/// Returns the number of replaced values and of passes.
async fn retry_zero_squares<T: Transport, S: MaskTripleSource>(
    ctx: Ctx<'_, T>,
    draw: &mut Draw<'_, S>,
    r: &mut [u64],
    s: &mut [u64],
    next_round: &mut Round,
) -> Result<(usize, usize), ProtocolError> {
    let mut retried = 0;
    let mut passes = 0;
    loop {
        let zeros: Vec<usize> = (0..s.len()).filter(|&i| s[i] == 0).collect();
        if zeros.is_empty() {
            return Ok((retried, passes));
        }
        let m = zeros.len();
        let tag = draw.tag;
        let roots = draw
            .take(format!("mbit_retry_src_{tag}_{passes}"), m, true)
            .await?;
        let squarers = draw
            .take(format!("mbit_retry_sq_{tag}_{passes}"), m, true)
            .await?;
        let fresh: Vec<u64> = roots.iter().map(|t| u64::from(t.0) % Q).collect();
        let fresh_squares = open_squares(ctx, &fresh, &squarers, next_round).await?;
        for (u, &i) in zeros.iter().enumerate() {
            r[i] = fresh[u];
            s[i] = fresh_squares[u];
        }
        retried += m;
        passes += 1;
    }
}

/// Opens `r_i^2` for every `i`: one Beaver product batch in `*next_round`, then the opening of
/// the products in `*next_round + 1`; advances `next_round` by two.
async fn open_squares<T: Transport>(
    ctx: Ctx<'_, T>,
    r: &[u64],
    triples: &[super::Triple],
    next_round: &mut Round,
) -> Result<Vec<u64>, ProtocolError> {
    let product_round = *next_round;
    let squares = beaver_products(ctx, product_round, r, r, triples)
        .await
        .map_err(|e| staged("qbit_square_de", e))?;
    *next_round += 1;
    let open_round = *next_round;
    let mut shares: Vec<u64> = squares;
    tamper!(
        ctx,
        BitGeneration,
        FieldAt {
            round: open_round,
            values: &mut shares
        }
    );
    let sent: Vec<u32> = shares.iter().map(|&v| v as u32).collect();
    let opened = open_checked(ctx, open_round, &sent)
        .await
        .map_err(|e| staged("qbit_square_open", e))?;
    *next_round += 1;
    Ok(opened)
}

/// `b_i = (1 + r_i / t_i) / 2` with `t_i` the smaller square root of `s_i`. Fails with
/// [`ProtocolError::CheckFailed`] if some `s_i` is not a square.
fn bits_from_roots(r: &[u64], s: &[u64]) -> Result<Vec<u64>, ProtocolError> {
    let mut bits = Vec::with_capacity(r.len());
    for (&ri, &si) in r.iter().zip(s) {
        let root = smaller_square_root(si).ok_or_else(|| {
            ProtocolError::CheckFailed(
                "stage=qbit_nonsquare: opened square is not a square mod q (abort)".into(),
            )
        })?;
        let ratio = ri * inverse(root) % Q;
        bits.push(INVERSE_OF_TWO * ((1 + ratio) % Q) % Q);
    }
    Ok(bits)
}

/// `base^exponent mod q`.
fn power(base: u64, exponent: u64) -> u64 {
    let mut result = 1;
    let mut square = base % Q;
    let mut e = exponent;
    while e > 0 {
        if e & 1 == 1 {
            result = result * square % Q;
        }
        square = square * square % Q;
        e >>= 1;
    }
    result
}

/// `a^-1 mod q` (Fermat) for `a != 0`.
fn inverse(a: u64) -> u64 {
    power(a, Q - 2)
}

/// Whether `a != 0` is a square mod q (Euler's criterion).
fn is_square(a: u64) -> bool {
    power(a, (Q - 1) / 2) == 1
}

/// The smallest quadratic non-residue mod q: the generator of Tonelli-Shanks, and the factor
/// a test uses to turn an opened square into a non-square.
pub fn smallest_non_square() -> u64 {
    (2..Q)
        .find(|&z| power(z, (Q - 1) / 2) == Q - 1)
        .expect("q is an odd prime")
}

/// The smaller of the two square roots of `a` mod q (0 for 0), or `None` if `a` is not a
/// square. Tonelli-Shanks with `q - 1 = odd * 2^twos`.
fn smaller_square_root(a: u64) -> Option<u64> {
    let a = a % Q;
    if a == 0 {
        return Some(0);
    }
    if !is_square(a) {
        return None;
    }
    let twos = (Q - 1).trailing_zeros();
    let odd = (Q - 1) >> twos;
    let mut order_bound = twos;
    let mut c = power(smallest_non_square(), odd);
    let mut t = power(a, odd);
    let mut root = power(a, odd.div_ceil(2));
    while t != 1 {
        let i = order_exponent(t, order_bound)?;
        let b = power(c, 1 << (order_bound - i - 1));
        order_bound = i;
        c = b * b % Q;
        t = t * c % Q;
        root = root * b % Q;
    }
    Some(root.min(Q - root))
}

/// The least `i` with `t^(2^i) = 1`, if it is below `bound`.
fn order_exponent(t: u64, bound: u32) -> Option<u32> {
    let mut i = 0;
    let mut x = t;
    while x != 1 {
        x = x * x % Q;
        i += 1;
        if i == bound {
            return None;
        }
    }
    Some(i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn square_roots_are_the_smaller_root_and_non_squares_are_refused() {
        for a in [1u64, 2, 4, 9, 12_345, Q - 1, Q - 4] {
            let a2 = a * a % Q;
            let root = smaller_square_root(a2).expect("a square");
            assert_eq!(root * root % Q, a2);
            assert_eq!(root, a.min(Q - a));
        }
        assert_eq!(smaller_square_root(0), Some(0));
        let z = smallest_non_square();
        assert_eq!(smaller_square_root(z), None);
        assert_eq!(smaller_square_root(4 * z % Q), None);
    }

    #[test]
    fn bits_from_roots_are_bits_for_both_signs() {
        for r in [3u64, Q - 3, 77, Q - 77] {
            let s = r * r % Q;
            let b = bits_from_roots(&[r], &[s]).expect("square")[0];
            assert_eq!(b, u64::from(r <= Q / 2));
        }
    }
}

//! The commitment `W = A y` on shares and its masked opening `B' = W + R` (paper: protocol,
//! preprocessing of an entry, the masked opening).
//!
//! **What.** [`commitment_share`] computes this party's share of `W = A y` from its share of
//! the pooled nonce `y`, on the coordinates the run works on ([`commitment_lanes`]).
//! [`open_masked_commitment`] adds this party's share of the mask `R`
//! (`super::masks::full_field_masks`) and opens `B' = W + R` with a checked opening.
//!
//! **How to use.** Every member calls [`commitment_lanes`] with the same count, then
//! [`commitment_share`] with the public matrix `A` and its own share of `y`, then
//! [`open_masked_commitment`] with its shares of `W` and `R` and the same round. The opened
//! `B'` is public and goes to the decomposition (`super::decompose`) together with the shared
//! bits of `R`. Fails with [`ProtocolError::Unsupported`] for a committee without checkable
//! openings, with [`ProtocolError::Shape`] if the inputs differ in length, and otherwise as
//! [`checked_open::open_checked`].
//!
//! **How it works.** `A y` is linear in `y`, so each party applies `A` to its share locally
//! (no message). `R` is uniform on `[0, q)` and unknown to every coalition below the
//! threshold, so `B'` reveals nothing about `W`. The opening checks every share beyond the
//! first `T` against the polynomial through them, so a wrong share aborts the run.

use super::checked_open::{self, Q};
use super::{require_checked_openings, Ctx, ProtocolError};
use crate::transport::{Round, Transport};
use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;

/// Stride of the rule that orders the coordinates of `W`: lane `j` is coefficient
/// `(j * COMMITMENT_LANE_STRIDE + COMMITMENT_LANE_OFFSET) mod K N`. Source: the networked run
/// (the harness's `coords`). 97 is prime and does not divide `K N` (a multiple of 256) for any
/// parameter set, so the lanes are distinct, and with `K N` lanes every coefficient is used
/// once.
pub const COMMITMENT_LANE_STRIDE: usize = 97;

/// Offset of the lane rule. Source: as [`COMMITMENT_LANE_STRIDE`].
pub const COMMITMENT_LANE_OFFSET: usize = 13;

/// The round of the masked opening in the networked signing run (the harness's round).
pub const MASKED_OPENING_ROUND: Round = 3;

/// The coefficients of `W` (flat index `poly * N + coefficient`) that lanes `0..count` work
/// on. Fails with [`ProtocolError::Shape`] unless `1 <= count <= K N`.
pub fn commitment_lanes<L: MlDsaLevel>(count: usize) -> Result<Vec<usize>, ProtocolError> {
    let coefficients = L::K * N;
    if count == 0 || count > coefficients {
        return Err(ProtocolError::Shape(format!(
            "{count} commitment lanes for {coefficients} coefficients"
        )));
    }
    let lane = |j: usize| (j * COMMITMENT_LANE_STRIDE + COMMITMENT_LANE_OFFSET) % coefficients;
    Ok((0..count).map(lane).collect())
}

/// This party's share of `W = A y` on `lanes`, from its share `y_share` of the pooled nonce.
pub fn commitment_share<L: MlDsaLevel>(
    a: &L::AMatrix,
    y_share: &L::S1Vec,
    lanes: &[usize],
) -> Vec<u64> {
    let w = L::mat_vec_mul(a, y_share);
    lanes
        .iter()
        .map(|&c| u64::from(w.poly(c / N).coeffs[c % N]) % Q)
        .collect()
}

/// Opens `B' = W + R` lane by lane in `round` (see the module documentation).
pub async fn open_masked_commitment<T: Transport>(
    ctx: Ctx<'_, T>,
    w_share: &[u64],
    r_share: &[u64],
    round: Round,
) -> Result<Vec<u64>, ProtocolError> {
    require_checked_openings(ctx)?;
    if w_share.len() != r_share.len() {
        return Err(ProtocolError::Shape(
            "masked opening: W and R differ in length".into(),
        ));
    }
    let masked: Vec<u32> = w_share
        .iter()
        .zip(r_share)
        .map(|(&w, &r)| ((w + r) % Q) as u32)
        .collect();
    checked_open::open_checked(ctx, round, &masked).await
}

#[cfg(test)]
mod tests {
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    use super::*;
    use crate::protocol::test_support::{run_committee, shamir};
    use talus_core::level::MlDsa65;

    #[test]
    fn the_lane_rule_covers_every_coefficient_once() {
        let lanes = commitment_lanes::<MlDsa65>(MlDsa65::K * N).expect("lanes");
        let mut seen = vec![false; MlDsa65::K * N];
        for c in lanes {
            assert!(!seen[c]);
            seen[c] = true;
        }
        assert_eq!(
            commitment_lanes::<MlDsa65>(2).expect("lanes"),
            vec![13, 110]
        );
        assert!(commitment_lanes::<MlDsa65>(0).is_err());
        assert!(commitment_lanes::<MlDsa65>(MlDsa65::K * N + 1).is_err());
    }

    #[test]
    fn the_opening_is_w_plus_r_and_a_wrong_share_aborts() {
        for (n, t) in [(5, 3), (7, 4)] {
            let mut rng = ChaCha20Rng::seed_from_u64(9);
            let w: Vec<u64> = (0..4).map(|_| rng.gen_range(0..Q)).collect();
            let r: Vec<u64> = (0..4).map(|_| rng.gen_range(0..Q)).collect();
            let ws: Vec<Vec<u64>> = w.iter().map(|&v| shamir(v, t, n, &mut rng)).collect();
            let rs: Vec<Vec<u64>> = r.iter().map(|&v| shamir(v, t, n, &mut rng)).collect();
            for skew in [0, 1] {
                let out = run_committee(n, |id, end| {
                    let p = (id - 1) as usize;
                    let mut wp: Vec<u64> = ws.iter().map(|s| s[p]).collect();
                    if id == 2 {
                        wp[0] = (wp[0] + skew) % Q;
                    }
                    let rp: Vec<u64> = rs.iter().map(|s| s[p]).collect();
                    async move {
                        let ctx = Ctx::unvalidated(&end, t)?;
                        open_masked_commitment(ctx, &wp, &rp, MASKED_OPENING_ROUND).await
                    }
                });
                for opened in out {
                    if skew == 0 {
                        let expect: Vec<u64> = (0..4).map(|j| (w[j] + r[j]) % Q).collect();
                        assert_eq!(opened.expect("honest"), expect);
                    } else {
                        assert!(matches!(
                            opened,
                            Err(ProtocolError::InconsistentOpening { .. })
                        ));
                    }
                }
            }
        }
    }
}

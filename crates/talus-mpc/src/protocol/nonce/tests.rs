//! Nonce dealing and range check between parties: honest committees accept and pool the sum
//! of the contributions; out-of-range contributions, non-bits, unlinked bits and shares off
//! the polynomial are rejected at the expected check.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use super::*;
use crate::protocol::checked_open::{Triple, Q};
use crate::protocol::test_support::{deal_triples, reconstruct, run_committee_with_timeout};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use talus_core::level::{MlDsa65, MlDsaLevel};

/// Round timeout of the test committees.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(5);
/// Checked lanes in these tests.
const LANES: usize = 3;

/// One party's result: the dealing (if it finished) and the verdict.
type PartyResult = Result<(DealtNonce, Verdict), ProtocolError>;

/// A trusted dealer's triples for every party, handed out in order.
struct Dealt(Vec<Triple>);

impl TripleSource for Dealt {
    fn take(&mut self, _phase: &str, count: usize) -> Result<Vec<Triple>, String> {
        if count > self.0.len() {
            return Err(format!("{count} triples requested, {} left", self.0.len()));
        }
        Ok(self.0.drain(..count).collect())
    }
}

/// Runs dealing and the (partial, test-only) range check on [`LANES`] lanes at every party of
/// an (n, t) committee with `faults`.
fn run(n: usize, t: usize, faults: &(dyn FaultInjector + Sync)) -> Vec<PartyResult> {
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let lanes = check_lanes(LANES, params.coefficients).expect("lanes");
    let needed = range_check_triples(&params, LANES * n);
    let mut dealer = ChaCha20Rng::seed_from_u64(0x7e57);
    let triples = deal_triples(needed, t, n, &mut dealer);
    run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let mut source = Dealt(triples[(id - 1) as usize].clone());
        let lanes = lanes.clone();
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let mut rng = ChaCha20Rng::seed_from_u64(u64::from(id));
            let contribution = sample_contribution(&params, &mut rng);
            let rounds = NonceRounds::NETWORKED_RUN;
            let dealt =
                deal_contribution(ctx, &mut rng, &contribution, rounds.contribution).await?;
            let input = RangeCheckInput {
                params: &params,
                lanes: &lanes,
                dealt: &dealt,
                rounds: &rounds,
            };
            let mut bit_rng = ChaCha20Rng::seed_from_u64(100 + u64::from(id));
            let verdict =
                range_check_partial(ctx, &mut bit_rng, &input, &mut source, &mut |_| {}).await?;
            Ok((dealt, verdict))
        }
    })
}

/// `g` in `[-(b - 1), b]`, from its canonical form.
fn in_range(g: u64, bound: u64) -> bool {
    let centred = if g > Q / 2 {
        g as i64 - Q as i64
    } else {
        g as i64
    };
    centred > -(bound as i64) && centred <= bound as i64
}

#[test]
fn honest_committees_accept_and_pool_the_sum() {
    for (n, t) in [(5, 3), (3, 2), (7, 4)] {
        let results = run(n, t, &NoFaults);
        let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
        let dealt: Vec<DealtNonce> = results
            .into_iter()
            .map(|r| {
                let (d, verdict) = r.expect("honest run");
                assert!(
                    matches!(&verdict, Verdict::Accept(c) if c.pooled() == d.pooled.as_slice()),
                    "({n},{t})"
                );
                d
            })
            .collect();
        for c in [0, 1, params.coefficients - 1] {
            let shares: Vec<u64> = dealt.iter().map(|d| u64::from(d.pooled[c])).collect();
            let sum = dealt.iter().map(|d| d.contribution[c]).sum::<u64>() % Q;
            assert_eq!(reconstruct(&shares, t), sum, "({n},{t}) coefficient {c}");
            assert!(dealt
                .iter()
                .all(|d| in_range(d.contribution[c], params.bound)));
        }
    }
}

/// Party 5 changes its contribution, its shares or its dealt bits.
enum Fault {
    /// Coefficient of lane 0 set to `b + 1` (above the range).
    AboveRange,
    /// Coefficient of lane 0 set to `-b` (below the range: sigma wraps).
    BelowRange,
    /// Party 1's share of lane 0 off the polynomial.
    ShareOffPolynomial,
    /// Bit 0 of lane 0 flipped (bits no longer recompose to the contribution).
    Unlinked,
    /// Bits 0, 1 of lane 1 changed to non-bits with the same weighted sum: `(1, b)` becomes
    /// `(q - 1, b + 1)`, `(0, b)` becomes `(2, b - 1)`.
    NotBits,
}

impl FaultInjector for Fault {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let lanes = check_lanes(LANES, MlDsa65::L * talus_core::params::N).expect("lanes");
        let bound = NonceParams::for_level::<MlDsa65>(5).expect("params").bound;
        let width = 18;
        match (self, point, party, target) {
            (Fault::AboveRange, FaultPoint::NonceContribution, 5, FaultTarget::Field(v)) => {
                v[lanes[0]] = bound + 1
            }
            (Fault::BelowRange, FaultPoint::NonceContribution, 5, FaultTarget::Field(v)) => {
                v[lanes[0]] = Q - bound
            }
            (Fault::ShareOffPolynomial, FaultPoint::NonceShares, 5, FaultTarget::Field(s)) => {
                s[lanes[0] * 5] = (s[lanes[0] * 5] + 1) % Q
            }
            (Fault::Unlinked, FaultPoint::NonceBits, 5, FaultTarget::Field(b)) => b[0] ^= 1,
            (Fault::NotBits, FaultPoint::NonceBits, 5, FaultTarget::Field(b)) => {
                let (b0, b1) = (b[width], b[width + 1]);
                if b0 == 1 {
                    b[width] = Q - 1;
                    b[width + 1] = b1 + 1;
                } else {
                    b[width] = 2;
                    b[width + 1] = (b1 + Q - 1) % Q;
                }
            }
            _ => {}
        }
    }
}

/// The verdict every party reaches.
fn common_verdict(results: Vec<PartyResult>) -> Verdict {
    let verdicts: Vec<Verdict> = results.into_iter().map(|r| r.expect("run").1).collect();
    assert!(verdicts.windows(2).all(|w| w[0] == w[1]), "{verdicts:?}");
    verdicts.into_iter().next().expect("a party")
}

#[test]
fn out_of_range_contributions_are_flagged() {
    let flagged = Verdict::Reject(Rejection::OutOfRange {
        flagged: vec![(0, 5)],
    });
    assert_eq!(common_verdict(run(5, 3, &Fault::AboveRange)), flagged);
    let wrapped = common_verdict(run(5, 3, &Fault::BelowRange));
    assert_eq!(
        wrapped,
        Verdict::Reject(Rejection::LinkMismatch { words: vec![4] })
    );
}

#[test]
fn unlinked_bits_and_non_bits_are_rejected() {
    let unlinked = common_verdict(run(5, 3, &Fault::Unlinked));
    assert_eq!(
        unlinked,
        Verdict::Reject(Rejection::LinkMismatch { words: vec![4] })
    );
    let not_bits = common_verdict(run(5, 3, &Fault::NotBits));
    assert_eq!(
        not_bits,
        Verdict::Reject(Rejection::NotBits { words: vec![9] })
    );
}

#[test]
fn a_share_off_the_polynomial_aborts_at_the_residue_opening() {
    let verdict = common_verdict(run(5, 3, &Fault::ShareOffPolynomial));
    match verdict {
        Verdict::Reject(r @ Rejection::OpeningFailed { .. }) => {
            assert_eq!(r.kind(), "ABORT");
            assert!(
                r.to_string().starts_with("stage=nq_resid_open reason=["),
                "{r}"
            );
        }
        other => panic!("expected an abort, got {other:?}"),
    }
}

#[test]
fn rejection_texts_match_the_networked_run() {
    let r = Rejection::OutOfRange {
        flagged: vec![(0, 5)],
    };
    assert_eq!(
        (r.kind(), r.to_string().as_str()),
        ("REJECT", "stage=nq_range flagged=[(0, 5)]")
    );
    let r = Rejection::NotBits { words: vec![9] };
    assert_eq!(r.to_string(), "stage=nq_bitness nonbit_words=[9]");
    let r = Rejection::LinkMismatch { words: vec![4] };
    assert_eq!(r.to_string(), "stage=nq_link nonzero_residual_words=[4]");
}

#[test]
fn contributions_are_in_range_with_one_value_per_coefficient() {
    let params = NonceParams::for_level::<MlDsa65>(5).expect("params");
    let mut rng = ChaCha20Rng::seed_from_u64(1);
    let contribution = sample_contribution(&params, &mut rng);
    assert_eq!(contribution.len(), params.coefficients);
    assert!(contribution.iter().all(|&g| in_range(g, params.bound)));
}

/// Every party's attempt to deal its contribution in an `(n, t)` committee, with a context
/// built without the shape check of `Ctx::new`, so that the step's own refusal is what is
/// tested.
fn deal_in(n: usize, t: usize) -> Vec<Result<DealtNonce, ProtocolError>> {
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| async move {
        let ctx = Ctx::any_shape(&end, t);
        let mut rng = ChaCha20Rng::seed_from_u64(u64::from(id));
        let contribution = sample_contribution(&params, &mut rng);
        let round = NonceRounds::NETWORKED_RUN.contribution;
        deal_contribution(ctx, &mut rng, &contribution, round).await
    })
}

#[test]
fn committees_without_checkable_openings_are_refused_up_front() {
    // T = 1 (shares equal the secret), n = T (no redundancy), n = 2T - 2 (too little).
    for (n, t) in [(3, 1), (3, 3), (4, 3), (6, 4)] {
        for result in deal_in(n, t) {
            match result {
                Err(ProtocolError::Unsupported(why)) => {
                    assert!(
                        why.contains("need T >= 2 and n >= 2T - 1"),
                        "({n},{t}): {why}"
                    )
                }
                other => panic!("({n},{t}) accepted: {:?}", other.map(|_| ())),
            }
        }
    }
    // The smallest accepted committees of each threshold still deal.
    for (n, t) in [(3, 2), (5, 3), (7, 4)] {
        assert!(deal_in(n, t).iter().all(|r| r.is_ok()), "({n},{t}) refused");
    }
}

// ---- full coverage ----

/// The library's range check refuses every lane list that is not each coefficient exactly
/// once, before it sends anything: a part of the coefficients, a list of full length with a
/// repeated coefficient, an empty list, a coefficient out of range.
#[test]
fn the_range_check_takes_only_full_coverage() {
    let params = NonceParams::for_level::<MlDsa65>(5).expect("params");
    let full = check_lanes(params.coefficients, params.coefficients).expect("lanes");
    let mut repeated = full.clone();
    repeated[1] = repeated[0];
    let mut outside = full.clone();
    outside[0] = params.coefficients;
    let partial = check_lanes(LANES, params.coefficients).expect("lanes");
    let net = crate::transport::InProcessNetwork::new(5);
    let end = net.endpoint(1);
    let ctx = Ctx::unvalidated(&end, 3).expect("context");
    let dealt = DealtNonce {
        contribution: vec![0; params.coefficients],
        pooled: vec![0; params.coefficients],
        by_dealer: vec![vec![0; params.coefficients]; 5],
    };
    let rounds = NonceRounds::NETWORKED_RUN;
    for (name, lanes) in [
        ("partial", partial),
        ("repeated", repeated),
        ("empty", vec![]),
        ("outside", outside),
    ] {
        let input = RangeCheckInput {
            params: &params,
            lanes: &lanes,
            dealt: &dealt,
            rounds: &rounds,
        };
        let mut source = Dealt(Vec::new());
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let refused = crate::protocol::test_support::block_on(range_check(
            ctx,
            &mut rng,
            &input,
            &mut source,
            &mut |_| {},
        ));
        assert!(
            matches!(&refused, Err(ProtocolError::Shape(why)) if why.contains("exactly once")),
            "{name}: {refused:?}"
        );
    }
}

/// An honest committee accepts with every coefficient as a lane, and the accepted nonce is the
/// pooled share.
#[test]
fn an_honest_committee_accepts_with_full_coverage() {
    let (n, t) = (3, 2);
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let lanes = check_lanes(params.coefficients, params.coefficients).expect("lanes");
    let needed = range_check_triples(&params, params.coefficients * n);
    let mut dealer = ChaCha20Rng::seed_from_u64(0x7e58);
    let triples = deal_triples(needed, t, n, &mut dealer);
    let results = run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let mut source = Dealt(triples[(id - 1) as usize].clone());
        let lanes = lanes.clone();
        async move {
            let ctx = Ctx::unvalidated(&end, t)?;
            let mut rng = ChaCha20Rng::seed_from_u64(u64::from(id));
            let contribution = sample_contribution(&params, &mut rng);
            let rounds = NonceRounds::NETWORKED_RUN;
            let dealt =
                deal_contribution(ctx, &mut rng, &contribution, rounds.contribution).await?;
            let input = RangeCheckInput {
                params: &params,
                lanes: &lanes,
                dealt: &dealt,
                rounds: &rounds,
            };
            let mut bit_rng = ChaCha20Rng::seed_from_u64(100 + u64::from(id));
            let verdict = range_check(ctx, &mut bit_rng, &input, &mut source, &mut |_| {}).await?;
            Ok::<_, ProtocolError>((dealt, verdict))
        }
    });
    for r in results {
        let (dealt, verdict) = r.expect("honest run");
        assert!(matches!(&verdict, Verdict::Accept(c) if c.pooled() == dealt.pooled.as_slice()));
    }
}

/// The accepted nonce is the sum of the dealings the check read: a `DealtNonce` whose `pooled`
/// field was edited after the dealing still gives the pooled share of its `by_dealer`.
#[test]
fn an_edited_pooled_share_has_no_effect_on_the_checked_nonce() {
    let (n, t) = (3, 2);
    let params = NonceParams::for_level::<MlDsa65>(n).expect("params");
    let lanes = check_lanes(params.coefficients, params.coefficients).expect("lanes");
    let needed = range_check_triples(&params, params.coefficients * n);
    let mut dealer = ChaCha20Rng::seed_from_u64(0x7e59);
    let triples = deal_triples(needed, t, n, &mut dealer);
    let results = run_committee_with_timeout(n, ROUND_TIMEOUT, |id, end| {
        let mut source = Dealt(triples[(id - 1) as usize].clone());
        let lanes = lanes.clone();
        async move {
            let ctx = Ctx::unvalidated(&end, t)?;
            let mut rng = ChaCha20Rng::seed_from_u64(u64::from(id));
            let contribution = sample_contribution(&params, &mut rng);
            let rounds = NonceRounds::NETWORKED_RUN;
            let honest =
                deal_contribution(ctx, &mut rng, &contribution, rounds.contribution).await?;
            let mut edited = honest.clone();
            edited.pooled = edited
                .pooled
                .iter()
                .map(|&v| (v + 1) % (Q as u32))
                .collect();
            let input = RangeCheckInput {
                params: &params,
                lanes: &lanes,
                dealt: &edited,
                rounds: &rounds,
            };
            let mut bit_rng = ChaCha20Rng::seed_from_u64(100 + u64::from(id));
            let verdict = range_check(ctx, &mut bit_rng, &input, &mut source, &mut |_| {}).await?;
            Ok::<_, ProtocolError>((honest, edited, verdict))
        }
    });
    for r in results {
        let (honest, edited, verdict) = r.expect("honest run");
        let Verdict::Accept(checked) = verdict else {
            panic!("an honest committee must accept")
        };
        assert_eq!(
            checked.pooled(),
            honest.pooled.as_slice(),
            "the checked nonce is the sum of the checked dealings"
        );
        assert_ne!(
            checked.pooled(),
            edited.pooled.as_slice(),
            "the edited field was not used"
        );
    }
}

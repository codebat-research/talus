//! Bank generation between parties: the outputs are valid triples and daBits, and the checks
//! catch the faults they are meant to catch.

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use super::field::{Field, Fq, Gf256};
use super::poly::Reconstructor;
use super::*;
use crate::protocol::test_support::{run_committee, run_committee_with_timeout};
use crate::testing::{FaultInjector, FaultPoint, FaultTarget, NoFaults};
use crate::transport::InProcessTransport;
use talus_core::sharing::PartyId;

/// Round timeout of the test committees: a party whose peers aborted stops waiting after it.
const ROUND_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(5);

/// A small request: a few of each, small buckets, small chunks (several frames per flight).
fn small_request(check: BitCheck, encoding: Encoding) -> BankRequest<'static> {
    BankRequest {
        gf_triples: 9,
        dabits: 7,
        fq_triples: 5,
        buckets: BucketParams {
            bucket_size: 4,
            audited: 10,
        },
        check,
        encoding,
        context: "entry=1|attempt=0|bank=b0|role=test",
        first_round: 7_000_000,
        chunk_bytes: 64,
    }
}

/// Run `request` at every party of an (n, t) committee with `faults`.
fn run(
    n: usize,
    t: usize,
    request: &BankRequest<'_>,
    faults: &(dyn FaultInjector + Sync),
) -> Vec<Result<Bank, ProtocolError>> {
    run_committee_with_timeout(n, ROUND_TIMEOUT, |id: PartyId, end: InProcessTransport| {
        let request = request.clone();
        async move {
            let ctx = Ctx::unvalidated(&end, t)?.with_faults(faults);
            let mut rng = ChaCha20Rng::seed_from_u64(0x5eed ^ u64::from(id));
            generate(ctx, &mut rng, &request).await
        }
    })
}

/// Opens position `pos` of every party's vector, checking all n shares.
fn open<F: Field>(shares: &[F], t: usize) -> F {
    Reconstructor::new(shares.len(), t - 1)
        .open(shares)
        .expect("consistent shares")
}

/// Every output is a valid triple or daBit, opened from all n shares.
fn check_outputs(banks: &[Bank], request: &BankRequest<'_>, t: usize) {
    for b in banks {
        assert_eq!(b.gf_triples.len(), request.gf_triples);
        assert_eq!(b.fq_triples.len(), request.fq_triples);
        assert_eq!(b.dabits.len(), request.dabits);
    }
    for j in 0..request.fq_triples {
        let part = |f: fn(&FqTriple) -> u32| -> Fq {
            open(
                &banks
                    .iter()
                    .map(|b| Fq(f(&b.fq_triples[j])))
                    .collect::<Vec<_>>(),
                t,
            )
        };
        assert_eq!(
            part(|x| x.0).mul(part(|x| x.1)),
            part(|x| x.2),
            "F_q triple {j}"
        );
    }
    for j in 0..request.gf_triples {
        let part = |f: fn(&GfTriple) -> u8| -> Gf256 {
            open(
                &banks
                    .iter()
                    .map(|b| Gf256(f(&b.gf_triples[j])))
                    .collect::<Vec<_>>(),
                t,
            )
        };
        assert_eq!(
            part(|x| x.0).mul(part(|x| x.1)),
            part(|x| x.2),
            "GF triple {j}"
        );
    }
    let mut ones = 0;
    for j in 0..request.dabits {
        let g = open(
            &banks
                .iter()
                .map(|b| Gf256(b.dabits[j].0))
                .collect::<Vec<_>>(),
            t,
        );
        let q = open(
            &banks.iter().map(|b| Fq(b.dabits[j].1)).collect::<Vec<_>>(),
            t,
        );
        assert!(
            q.0 <= 1 && u32::from(g.0) == q.0,
            "daBit {j}: F_q {} vs GF {}",
            q.0,
            g.0
        );
        ones += q.0;
    }
    assert!(
        ones > 0 && ones < request.dabits as u32,
        "daBits are not constant"
    );
}

#[test]
fn committees_generate_valid_triples_and_dabits() {
    for (n, t) in [(5, 3), (3, 2), (7, 4), (4, 2)] {
        for check in [BitCheck::Aggregate, BitCheck::PerWitness, BitCheck::Both] {
            let request = small_request(check, Encoding::Test);
            let banks: Vec<Bank> = run(n, t, &request, &NoFaults)
                .into_iter()
                .map(|r| r.expect("honest run"))
                .collect();
            check_outputs(&banks, &request, t);
            let r = &banks[0].report;
            assert_eq!(r.xor_triples_used, (t - 1) * request.dabits, "({n},{t})");
            assert_eq!(r.aggregate.is_some(), check != BitCheck::PerWitness);
        }
    }
}

#[test]
fn the_paper_encoding_generates_valid_material() {
    let request = small_request(BitCheck::Aggregate, Encoding::Paper);
    let banks: Vec<Bank> = run(5, 3, &request, &NoFaults)
        .into_iter()
        .map(|r| r.expect("honest run"))
        .collect();
    check_outputs(&banks, &request, 3);
    assert!(banks[0].report.hash_counts.valid_digests > 0);
}

#[test]
fn fresh_triples_are_valid() {
    let outs = run_committee(5, |id: PartyId, end: InProcessTransport| async move {
        let ctx = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65)?;
        let mut rng = ChaCha20Rng::seed_from_u64(u64::from(id));
        fresh_fq_triples(ctx, &mut rng, 11, "fresh|test", Encoding::Test, 9_000).await
    });
    let outs: Vec<FreshTriples> = outs.into_iter().map(|r| r.expect("honest run")).collect();
    for j in 0..11 {
        let part = |f: fn(&FqTriple) -> u32| -> Fq {
            open(
                &outs
                    .iter()
                    .map(|o| Fq(f(&o.triples[j])))
                    .collect::<Vec<_>>(),
                3,
            )
        };
        assert_eq!(part(|x| x.0).mul(part(|x| x.1)), part(|x| x.2));
    }
}

#[test]
fn unsupported_committees_are_refused_up_front() {
    let request = small_request(BitCheck::Aggregate, Encoding::Test);
    for (n, t) in [(4, 3), (3, 1)] {
        for result in run(n, t, &request, &NoFaults) {
            assert!(
                matches!(result, Err(ProtocolError::Unsupported(_))),
                "({n},{t})"
            );
        }
    }
}

#[test]
fn committees_beyond_the_gf256_points_are_refused() {
    let net = crate::transport::InProcessNetwork::new(MAX_COMMITTEE_SIZE + 1);
    let end = net.endpoint(1);
    let refused = Ctx::new(&end, 3, crate::protocol::committee::Level::MlDsa65).map(|_| ());
    assert!(
        matches!(refused, Err(ProtocolError::Unsupported(ref why)) if why.contains("GF(2^8)")),
        "{refused:?}"
    );
    // the generation's own check, behind the context's gate
    let ctx = Ctx::any_shape(&end, 3);
    let refused = check_committee(ctx);
    assert!(
        matches!(refused, Err(ProtocolError::Unsupported(ref why)) if why.contains("GF(2^8)")),
        "{refused:?}"
    );
    let net = crate::transport::InProcessNetwork::new(MAX_COMMITTEE_SIZE);
    let end = net.endpoint(1);
    let ctx = Ctx::unvalidated(&end, 3).expect("context");
    assert_eq!(check_committee(ctx), Ok(()));
}

/// The faults of the networked run's fault switches, as injectors.
enum Fault {
    /// Party 1 re-sends its first claim frame in place of the second.
    ChunkDuplicate,
    /// Party 1 drops the last byte of its last claim frame.
    ChunkTruncate,
    /// Party 1 flips its first relation bit `d`.
    WrongRelationBit,
    /// Party 5 sends party 1 a wrong aggregate F_q value.
    SplitAggregate,
}

impl FaultInjector for Fault {
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        match (self, point, party, target) {
            (
                Fault::ChunkDuplicate,
                FaultPoint::Chunk,
                1,
                FaultTarget::Chunks {
                    flight: "dabit|claims",
                    frames,
                    ..
                },
            ) => {
                frames[1].offset = 0;
                frames[1].data = frames[0].data.clone();
            }
            (
                Fault::ChunkTruncate,
                FaultPoint::Chunk,
                1,
                FaultTarget::Chunks {
                    flight: "dabit|claims",
                    frames,
                    ..
                },
            ) => {
                frames.last_mut().expect("frames").data.pop();
            }
            (Fault::WrongRelationBit, FaultPoint::AggregateCheck, 1, FaultTarget::Bytes(d)) => {
                d[0] ^= 1
            }
            (
                Fault::SplitAggregate,
                FaultPoint::AggregateCheck,
                5,
                FaultTarget::Message { to: 1, payload },
            ) => {
                let v = u32::from_le_bytes(payload[..4].try_into().unwrap());
                payload[..4].copy_from_slice(&Fq(v).add(Fq(1)).0.to_le_bytes());
            }
            _ => {}
        }
    }
}

fn error_text(result: &Result<Bank, ProtocolError>) -> String {
    match result {
        Ok(_) => "accepted".into(),
        Err(e) => e.to_string(),
    }
}

#[test]
fn the_checks_catch_the_faults() {
    let request = small_request(BitCheck::Aggregate, Encoding::Test);
    let results = run(5, 3, &request, &Fault::ChunkDuplicate);
    assert!(results.iter().all(|r| r.is_err()));
    for r in &results[1..] {
        assert!(
            error_text(r).contains("chunk 1 from 1: offset 0 != expected 64 (duplicate or gap)"),
            "{}",
            error_text(r)
        );
    }
    let results = run(5, 3, &request, &Fault::ChunkTruncate);
    for r in &results[1..] {
        assert!(
            error_text(r).contains("logical message from 1: assembled"),
            "{}",
            error_text(r)
        );
    }
    let results = run(5, 3, &request, &Fault::WrongRelationBit);
    for r in &results {
        assert!(
            error_text(r).contains("aggregate residual check failed (q false, gf false)"),
            "{}",
            error_text(r)
        );
    }
    let results = run(5, 3, &request, &Fault::SplitAggregate);
    assert!(error_text(&results[0]).contains("aggregate residual check failed (q false, gf true)"));
    for r in &results[1..] {
        assert!(
            error_text(r).starts_with("bit bank not usable: None"),
            "{}",
            error_text(r)
        );
    }
    let per_witness = small_request(BitCheck::PerWitness, Encoding::Test);
    for r in &run(5, 3, &per_witness, &Fault::WrongRelationBit) {
        assert!(
            error_text(r).contains("supplier 1 residual check failed (bucket 0, witness 1)"),
            "{}",
            error_text(r)
        );
    }
}

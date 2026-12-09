//! Bank generation: the verified correlated randomness that preprocessing consumes (paper:
//! preprocessing, triple and daBit generation).
//!
//! **What.** `generate` runs, at one party and together with the rest of the committee, the
//! generation of one bank:
//! * Beaver triples over F_q (for the XOR of daBits and for the consumers' arithmetic),
//! * Beaver triples over GF(2^8) (for Boolean gates),
//! * daBits: random bits shared both over F_q and over GF(2^8).
//!
//! Every batch is verified before use (product checks with public coins for triples; audits,
//! bucket relations and an optional aggregate check for daBits), and every batch ends with a
//! VALID vote: the bank is returned only if every party's checks passed and all parties saw
//! the same check transcript. `fresh_fq_triples` generates only F_q triples, for a bank that
//! runs out later.
//!
//! **How to use.** Build a [`BankRequest`] with the sizes, the bucket parameters
//! ([`params`]), the check mode, the encoding and the run's context string and first round,
//! and call `generate` with the party's [`Ctx`] and a cryptographic random generator. Every
//! party uses the same request; each gets its own shares. The rounds used are
//! `first_round + 1 ..` (consecutive); the report says how many flights were used. The
//! committee must be the ids `1..=n` with `n >= 2T - 1` and `T >= 2`.
//!
//! **How it works.** In this order: F_q triples in instances of at most
//! [`params::FACTORY_INSTANCE_MAX`] (`triples.rs`); GF(2^8) triples likewise; then the daBits
//! (`dabits.rs`), whose F_q-side XOR consumes the first `(S - 1) M` F_q triples of the bank
//! (`S` suppliers, `M` daBits); the remaining F_q triples are returned to the caller. Faults
//! are injected only through the context's `FaultInjector`: the chunks of a chunked flight
//! (`FaultPoint::Chunk`), the public relation bits of a daBit claim and the aggregate value
//! sent to each peer (`FaultPoint::AggregateCheck`).

pub mod bucket_bound;
mod chunks;
mod coin;
mod dabits;
mod dealing;
mod encoding;
mod extension;
mod field;
mod flights;
mod manifest;
mod multiply;
pub mod params;
mod poly;
mod shuffle;
#[rustfmt::skip]
mod tower;
mod triples;

pub use chunks::ChunkFrame;
pub use params::BucketParams;

use rand::{CryptoRng, RngCore};

use super::{Ctx, ProtocolError};
use crate::transport::{Round, Transport};
use dabits::DabitSpec;
use extension::{embed_fq, embed_gf256};
use field::{Fq, Gf256};
use flights::Flights;
use multiply::TripleBank;
use params::{dabit_suppliers, FACTORY_INSTANCE_MAX, MAX_COMMITTEE_SIZE};

/// One party's shares `(a, b, c)` of a Beaver triple over F_q, `c = a b`.
pub type FqTriple = (u32, u32, u32);
/// One party's shares `(a, b, c)` of a Beaver triple over GF(2^8), `c = a b`.
pub type GfTriple = (u8, u8, u8);
/// One party's shares of a daBit: (GF(2^8) share, F_q share) of the same bit.
pub type DaBit = (u8, u32);

/// How the daBit relations are checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitCheck {
    /// Each witness relation against every party's own shares (residual sharings in the claim).
    PerWitness,
    /// One random linear combination of all relations per field, opened (no residuals).
    Aggregate,
    /// Both; the batch is rejected by the aggregate check, and the report compares the two.
    Both,
}

impl BitCheck {
    /// The name used on the command line and in reports: `orig`, `agg`, `both`.
    pub fn name(self) -> &'static str {
        match self {
            BitCheck::PerWitness => "orig",
            BitCheck::Aggregate => "agg",
            BitCheck::Both => "both",
        }
    }

    /// The mode named `name` ([`BitCheck::name`]); `None` for any other name.
    pub fn from_name(name: &str) -> Option<Self> {
        [BitCheck::PerWitness, BitCheck::Aggregate, BitCheck::Both]
            .into_iter()
            .find(|m| m.name() == name)
    }
}

/// The hash encodings of coins, supplier permutations and VALID digests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    /// SHA3-256 with the networked run's domain tags (the deterministic test profile; the
    /// golden transcripts use it).
    Test,
    /// SHAKE256 with the paper's context encodings (the OS-randomness profile).
    Paper,
}

/// Hash evaluations of the [`Encoding::Paper`] encoding, by role.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HashCounts {
    /// 32-byte context derivations.
    pub context: u64,
    /// Coin commitments computed or checked.
    pub commitments: u64,
    /// Coin expansions.
    pub expansions: u64,
    /// Re-evaluations of the shuffle coin's expansion for the supplier permutations.
    pub permutation_reevaluations: u64,
    /// VALID digests.
    pub valid_digests: u64,
}

/// Cost of one stage of a generation run at this party.
#[derive(Clone, Debug, PartialEq)]
pub struct StageCost {
    /// Stage name (`factory_q`, `factory_gf`, `bit_dealing`, `bit_coin`, `bit_claims_checks`,
    /// `bit_agg_coins`, `bit_agg_open`, `bit_valid`, `dabit_xor`).
    pub name: &'static str,
    /// Bytes this party sent during the stage.
    pub bytes: u64,
    /// Wall time of the stage.
    pub seconds: f64,
    /// Flights of the stage.
    pub flights: u64,
}

/// The aggregate daBit check of a batch.
#[derive(Clone, Debug, PartialEq)]
pub struct AggregateReport {
    /// Relations combined (suppliers times witnesses).
    pub terms: usize,
    /// Local time to combine them.
    pub seconds: f64,
    /// The F_q combination opened to zero.
    pub q_ok: bool,
    /// The GF(2^8) combination opened to zero.
    pub gf_ok: bool,
}

/// [`BitCheck::Both`]: what each check concluded at this party.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OracleReport {
    /// A per-witness residual check failed.
    pub residual_reject: bool,
    /// The batch was rejected.
    pub batch_reject: bool,
}

/// What `generate` makes.
#[derive(Clone, Debug)]
pub struct BankRequest<'a> {
    /// GF(2^8) triples to return.
    pub gf_triples: usize,
    /// DaBits to return.
    pub dabits: usize,
    /// F_q triples to return (beyond those the daBit XOR consumes).
    pub fq_triples: usize,
    /// Bucket parameters of the daBit check.
    pub buckets: BucketParams,
    /// How the daBit relations are checked.
    pub check: BitCheck,
    /// Hash encoding.
    pub encoding: Encoding,
    /// The run's context string; binds every coin, chunk and VALID digest of the run.
    pub context: &'a str,
    /// The round before the first one the run uses.
    pub first_round: Round,
    /// Largest frame of a chunked flight, in bytes.
    pub chunk_bytes: usize,
}

/// A generated bank: this party's shares and the run's report.
#[derive(Clone, Debug)]
pub struct Bank {
    /// This party's shares of `request.gf_triples` GF(2^8) triples.
    pub gf_triples: Vec<GfTriple>,
    /// This party's shares of `request.dabits` daBits.
    pub dabits: Vec<DaBit>,
    /// This party's shares of `request.fq_triples` F_q triples.
    pub fq_triples: Vec<FqTriple>,
    /// Costs and counts.
    pub report: BankReport,
}

/// The costs and counts of one generation run at this party.
#[derive(Clone, Debug)]
pub struct BankReport {
    /// Per-stage costs, in order.
    pub stages: Vec<StageCost>,
    /// Flights of the run.
    pub flights: u64,
    /// Frames sent by chunked flights.
    pub chunk_frames_sent: usize,
    /// F_q triple instances generated.
    pub fq_instances: usize,
    /// GF(2^8) triple instances generated.
    pub gf_instances: usize,
    /// F_q triples the daBit XOR consumed.
    pub xor_triples_used: usize,
    /// Raw bits each supplier dealt.
    pub raw_per_supplier: usize,
    /// Bytes of each supplier's claim.
    pub claim_bytes: usize,
    /// The aggregate check, if it ran.
    pub aggregate: Option<AggregateReport>,
    /// [`BitCheck::Both`] only.
    pub oracle: Option<OracleReport>,
    /// Hash evaluations of the paper encoding.
    pub hash_counts: HashCounts,
}

/// The fresh F_q triples of `fresh_fq_triples`.
#[derive(Clone, Debug)]
pub struct FreshTriples {
    /// This party's shares of the triples.
    pub triples: Vec<FqTriple>,
    /// Instances generated.
    pub instances: usize,
    /// Flights used.
    pub flights: u64,
    /// Hash evaluations of the paper encoding.
    pub hash_counts: HashCounts,
}

/// Refuses committees the generation does not handle: ids other than `1..=n`, `T < 2`,
/// `n < 2T - 1`, or `n > MAX_COMMITTEE_SIZE` (255: the GF(2^8) evaluation points).
/// Validation only; it changes no arithmetic.
fn check_committee<T: Transport>(ctx: Ctx<'_, T>) -> Result<(), ProtocolError> {
    let n = ctx.committee_size();
    let t = ctx.threshold();
    let mut ids: Vec<_> = ctx.net().peers().to_vec();
    ids.push(ctx.my_id());
    ids.sort_unstable();
    let expected: Vec<_> = (1..=n as u32).collect();
    if ids != expected {
        return Err(ProtocolError::Unsupported(format!(
            "committee ids {ids:?} (need 1..={n})"
        )));
    }
    if n > MAX_COMMITTEE_SIZE {
        return Err(ProtocolError::Unsupported(format!(
            "committee of {n} parties: the GF(2^8) evaluation points allow at most {MAX_COMMITTEE_SIZE}"
        )));
    }
    if t < 2 || n < 2 * t - 1 {
        return Err(ProtocolError::Unsupported(format!(
            "(n, T) = ({n}, {t}): need T >= 2 and n >= 2T - 1"
        )));
    }
    Ok(())
}

/// `count` verified triples over `B` in instances of at most [`FACTORY_INSTANCE_MAX`], tagged
/// `{prefix}{instance}`; returns the triples and the number of instances.
async fn triples_in_instances<
    T: Transport,
    B: field::Field,
    K: extension::CheckField,
    R: RngCore + CryptoRng + ?Sized,
>(
    flights: &mut Flights<'_, T>,
    rng: &mut R,
    count: usize,
    prefix: &str,
    embed: fn(B) -> K,
) -> Result<(Vec<(B, B, B)>, usize), ProtocolError> {
    let mut out = Vec::with_capacity(count);
    let mut instances = 0;
    while out.len() < count {
        let m = FACTORY_INSTANCE_MAX.min(count - out.len());
        let tag = format!("{prefix}{instances}");
        let batch = flights.verified_triples(rng, m, &tag, embed).await?;
        if !batch.usable {
            return Err(ProtocolError::CheckFailed(format!(
                "{prefix} factory instance {instances} not usable (VALID incomplete)"
            )));
        }
        out.extend((0..m).map(|j| (batch.a[j], batch.b[j], batch.c[j])));
        instances += 1;
    }
    Ok((out, instances))
}

test_pub! {
    /// Generate one bank at this party; see the module documentation. Fails with
    /// [`ProtocolError::Unsupported`] for a committee it does not handle, with
    /// [`ProtocolError::CheckFailed`] if a batch is not usable or a check fails, and with
    /// [`ProtocolError::Transport`] / [`ProtocolError::Malformed`] on message failures.
    pub async fn generate<T: Transport, R: RngCore + CryptoRng + ?Sized>(
        ctx: Ctx<'_, T>,
        rng: &mut R,
        request: &BankRequest<'_>,
    ) -> Result<Bank, ProtocolError> {
        check_committee(ctx)?;
        let committee: Vec<u32> = (1..=ctx.committee_size() as u32).collect();
        let suppliers = dabit_suppliers(&committee, ctx.threshold()).len();
        let xor_triples = (suppliers - 1) * request.dabits;
        let mut flights = Flights::new(ctx, request.context, request.encoding, request.first_round);
        let (fq, fq_instances) = triples_in_instances(
            &mut flights,
            rng,
            xor_triples + request.fq_triples,
            "qbank",
            embed_fq,
        )
        .await?;
        flights.mark("factory_q");
        let (gf, gf_instances) =
            triples_in_instances(&mut flights, rng, request.gf_triples, "gfbank", embed_gf256).await?;
        flights.mark("factory_gf");
        let mut xor_bank: TripleBank<Fq> = TripleBank {
            triples: fq[..xor_triples].to_vec(),
            next: 0,
        };
        let spec = DabitSpec {
            count: request.dabits,
            buckets: request.buckets,
            check: request.check,
            chunk_bytes: request.chunk_bytes,
        };
        let batch = flights.verified_dabits(rng, &spec, &mut xor_bank).await?;
        if xor_bank.next != xor_triples {
            return Err(ProtocolError::TriplesLeft {
                used: xor_bank.next,
                allocated: xor_triples,
            });
        }
        let fq_triples = fq[xor_triples..]
            .iter()
            .map(|(a, b, c)| (a.0, b.0, c.0))
            .collect();
        let gf_triples = gf
            .iter()
            .map(|(a, b, c): &(Gf256, Gf256, Gf256)| (a.0, b.0, c.0))
            .collect();
        let report = BankReport {
            stages: flights.take_stages(),
            flights: flights.flights,
            chunk_frames_sent: flights.chunk_frames_sent,
            fq_instances,
            gf_instances,
            xor_triples_used: xor_bank.next,
            raw_per_supplier: batch.raw_per_supplier,
            claim_bytes: batch.claim_bytes,
            aggregate: batch.aggregate,
            oracle: batch.oracle,
            hash_counts: flights.hash_counts,
        };
        Ok(Bank {
            gf_triples,
            dabits: batch.dabits,
            fq_triples,
            report,
        })
    }
}

test_pub! {
    /// Generate `count` verified F_q triples at this party (instances of at most
    /// [`FACTORY_INSTANCE_MAX`], tagged `qfresh<i>`), in the rounds after `first_round`. Fails as
    /// `generate`.
    pub async fn fresh_fq_triples<T: Transport, R: RngCore + CryptoRng + ?Sized>(
        ctx: Ctx<'_, T>,
        rng: &mut R,
        count: usize,
        context: &str,
        encoding: Encoding,
        first_round: Round,
    ) -> Result<FreshTriples, ProtocolError> {
        check_committee(ctx)?;
        let mut flights = Flights::new(ctx, context, encoding, first_round);
        let (triples, instances) =
            triples_in_instances(&mut flights, rng, count, "qfresh", embed_fq).await?;
        Ok(FreshTriples {
            triples: triples.iter().map(|(a, b, c)| (a.0, b.0, c.0)).collect(),
            instances,
            flights: flights.flights,
            hash_counts: flights.hash_counts,
        })
    }
}

#[cfg(test)]
mod tests;

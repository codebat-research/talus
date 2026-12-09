//! Verified daBits: bits shared both in F_q and in GF(2^8), from several suppliers.
//!
//! **What.** [`Flights::verified_dabits`] produces this party's shares of `M` daBits: random
//! bits `b` shared as `[b]` over F_q and as `[b]` over GF(2^8), with the same `b` on both
//! sides. Each output is the XOR of one checked bit from every supplier
//! ([`super::params::dabit_suppliers`]), so it is uniform as long as one supplier is honest.
//!
//! **How to use.** Call it with the number of daBits, the bucket parameters, the check mode
//! and a bank of verified F_q triples holding at least `(S - 1) M` triples for `S`
//! suppliers (the XOR on the F_q side). The batch is usable only if every party's checks
//! passed and all parties agree on the check transcript; otherwise the call fails.
//!
//! **How it works.** (paper: preprocessing, daBit generation)
//! 1. *Dealing.* Each supplier deals `R = O + g M` raw bits, each as a degree-`(T-1)` F_q
//!    sharing and a GF(2^8) sharing of the same bit, in one chunked flight. Every party stores
//!    the raw shares before anything else happens (the freeze).
//! 2. *Shuffle.* A public coin fixes a permutation of each supplier's raw bits
//!    ([`super::shuffle`]). The first `O` positions are audited; the rest form `M` buckets of
//!    `g`: a representative and `g - 1` witnesses.
//! 3. *Claims.* Each supplier publishes, in one chunked flight, the full sharing polynomials
//!    of its audited bits and, per witness, the public bit `d = r XOR w` (packed) and, in the
//!    per-witness mode, the non-constant coefficients of the residual sharings that prove
//!    `r - f w - d = 0` over F_q (with `f = 1 - 2d`) and `r + w + d = 0` over GF(2^8).
//! 4. *Checks.* Every party checks, before using any material: the claim's length, header and
//!    padding; that each audited polynomial has a bit as its constant term on both sides,
//!    linked, and passes through the party's own shares; and either each residual against
//!    its own shares (per-witness mode), or one random linear combination of all residual
//!    relations, opened in each field (aggregate mode, [`BitCheck`]).
//! 5. *VALID.* The digest of the coins, claims and aggregate shares is exchanged; any
//!    disagreement or failed check discards the batch.
//! 6. *XOR.* The representatives of the `S` suppliers' buckets `j` are XORed into daBit `j`:
//!    linearly over GF(2^8), and over F_q as `x + y - 2 x y` with verified Beaver triples.

use rand::{CryptoRng, Rng, RngCore};
use sha3::{Digest, Sha3_256};

use super::super::{tamper, ProtocolError};
use super::coin::SHUFFLE_LABEL;
use super::extension::{embed_fq, FqExt, Gf2Ext, Gf2ExtHorner};
use super::field::{Field, Fq, Gf256};
use super::flights::Flights;
use super::manifest::{all_agree, vote, Manifest};
use super::multiply::TripleBank;
use super::params::{dabit_suppliers, BucketParams};
use super::poly::{evaluate, points, random_poly, Reconstructor};
use super::shuffle::permutations;
use super::{AggregateReport, BitCheck, OracleReport};
use crate::transport::Transport;
use talus_core::params::Q;
use talus_core::sharing::PartyId;

/// Bytes of one stored raw share: the F_q share (4 bytes) then the GF(2^8) share (1 byte).
const RAW_SHARE_BYTES: usize = 5;
/// Magic bytes at the start of a claim.
const CLAIM_MAGIC: &[u8] = b"V588";
/// Claim format version with per-witness residuals.
const CLAIM_VERSION_WITH_RESIDUALS: u8 = 1;
/// Claim format version without residuals (aggregate mode).
const CLAIM_VERSION_AGGREGATE: u8 = 2;
/// Two fixed bytes of the claim header (format fields of the networked run, values 1 and 2).
const CLAIM_FORMAT_FIELDS: [u8; 2] = [1, 2];
/// Domain tag of the claim context hash.
const CLAIM_CONTEXT_TAG: &[u8] = b"v593|dabit|shuffle|ctx|";
/// Label of the aggregate-check coin in F_{q^11}.
const AGGREGATE_Q_LABEL: &str = "agg|theta|q";
/// Label of the aggregate-check coin in GF(2^240).
const AGGREGATE_GF_LABEL: &str = "agg|theta|gf";
/// Phase names of the two chunked flights.
const DEALING_FLIGHT: &str = "dabit|dealing";
const CLAIMS_FLIGHT: &str = "dabit|claims";

/// What a daBit batch needs to know.
pub(super) struct DabitSpec {
    pub(super) count: usize,
    pub(super) buckets: BucketParams,
    pub(super) check: BitCheck,
    pub(super) chunk_bytes: usize,
}

/// This party's daBit shares and the batch's report data.
pub(super) struct DabitBatch {
    pub(super) dabits: Vec<(u8, u32)>,
    pub(super) raw_per_supplier: usize,
    pub(super) claim_bytes: usize,
    pub(super) aggregate: Option<AggregateReport>,
    pub(super) oracle: Option<OracleReport>,
}

/// The sizes and byte layout of one batch's claims.
struct Layout {
    count: usize,
    bucket: usize,
    audited: usize,
    raw: usize,
    coefficients: usize,
    suppliers: Vec<PartyId>,
    residuals: bool,
    witnesses: usize,
    d_bytes: usize,
    header_bytes: usize,
    claim_bytes: usize,
}

impl Layout {
    fn new(
        spec: &DabitSpec,
        committee: &[PartyId],
        threshold: usize,
    ) -> Result<Self, ProtocolError> {
        let BucketParams {
            bucket_size: bucket,
            audited,
        } = spec.buckets;
        if !(2..=usize::from(u8::MAX)).contains(&bucket) {
            return Err(ProtocolError::Unsupported(format!("bucket size {bucket}")));
        }
        let count = spec.count;
        let raw = audited + bucket * count;
        let witnesses = count * (bucket - 1);
        let residuals = spec.check != BitCheck::Aggregate;
        let d_bytes = witnesses.div_ceil(8);
        let header_bytes = CLAIM_MAGIC.len() + 1 + CLAIM_FORMAT_FIELDS.len() + 4 + 1 + 4 + 1 + 32;
        let audit_bytes = audited * RAW_SHARE_BYTES * threshold;
        let residual_bytes = if residuals {
            witnesses * RAW_SHARE_BYTES * (threshold - 1)
        } else {
            0
        };
        Ok(Self {
            count,
            bucket,
            audited,
            raw,
            coefficients: threshold,
            suppliers: dabit_suppliers(committee, threshold),
            residuals,
            witnesses,
            d_bytes,
            header_bytes,
            claim_bytes: header_bytes + audit_bytes + residual_bytes + d_bytes,
        })
    }

    /// The claim header of supplier index `si` under the claim context `ctx`.
    fn header(&self, si: usize, ctx: &[u8; 32]) -> Vec<u8> {
        let version = if self.residuals {
            CLAIM_VERSION_WITH_RESIDUALS
        } else {
            CLAIM_VERSION_AGGREGATE
        };
        let mut h = CLAIM_MAGIC.to_vec();
        h.push(version);
        h.extend_from_slice(&CLAIM_FORMAT_FIELDS);
        h.extend_from_slice(&(self.count as u32).to_le_bytes());
        h.push(self.bucket as u8);
        h.extend_from_slice(&(self.audited as u32).to_le_bytes());
        h.push(si as u8);
        h.extend_from_slice(ctx);
        h
    }

    /// Raw position of the representative of bucket `bucket`, and of its witness `w` (`w >= 1`).
    fn position(&self, perm: &[usize], bucket: usize, w: usize) -> usize {
        perm[self.audited + bucket * self.bucket + w]
    }
}

/// A supplier's own raw bits: the sharing polynomials (constant term first) on both sides.
struct OwnRawBits {
    q: Vec<Vec<Fq>>,
    g: Vec<Vec<Gf256>>,
}

/// Every party's stored raw shares of every supplier's raw bits.
struct StoredShares(Vec<Vec<u8>>);

impl StoredShares {
    fn q(&self, si: usize, i: usize) -> Fq {
        let at = RAW_SHARE_BYTES * i;
        Fq(u32::from_le_bytes(
            self.0[si][at..at + 4].try_into().expect("4 bytes"),
        ))
    }
    fn g(&self, si: usize, i: usize) -> Gf256 {
        Gf256(self.0[si][RAW_SHARE_BYTES * i + 4])
    }
}

/// `-1` if `d = 1`, else `1`: the factor `f = 1 - 2d` of the F_q relation `r - f w = d`.
fn sign_of(d: u8) -> Fq {
    if d == 1 {
        Fq::MINUS_ONE
    } else {
        Fq::one()
    }
}

/// Bit `k` of the packed bit vector `bits`.
fn bit_at(bits: &[u8], k: usize) -> u8 {
    (bits[k / 8] >> (k % 8)) & 1
}

/// The raw bits of a batch as this party holds them: the layout, the stored shares and the
/// supplier permutations.
struct RawView<'a> {
    layout: &'a Layout,
    stored: &'a StoredShares,
    perms: &'a [Vec<usize>],
}

/// What the claim checks found.
struct ClaimVerdict {
    /// The first failed check that rejects the batch.
    reject: Option<String>,
    /// The first failed per-witness residual check, in every mode that has residuals.
    residual_reject: Option<String>,
    /// Each supplier's packed `d` bits.
    d_bits: Vec<Vec<u8>>,
}

impl<T: Transport> Flights<'_, T> {
    /// A verified batch of daBits; see the module documentation. Fails with
    /// [`ProtocolError::CheckFailed`] if the batch is not usable, and on transport errors and
    /// malformed messages.
    pub(super) async fn verified_dabits<R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        spec: &DabitSpec,
        xor_bank: &mut TripleBank<Fq>,
    ) -> Result<DabitBatch, ProtocolError> {
        let committee: Vec<PartyId> = (1..=self.n() as PartyId).collect();
        let layout = Layout::new(spec, &committee, self.ctx.threshold())?;
        let my_slot = layout.suppliers.iter().position(|&s| s == self.ctx.my_id());
        let own = my_slot.map(|_| deal_own_bits(rng, &layout));
        let stored = self
            .store_raw_shares(&layout, own.as_ref(), spec.chunk_bytes)
            .await?;
        self.mark("bit_dealing");
        let mut log = Vec::new();
        let coin: Gf2Ext = self.coin(rng, SHUFFLE_LABEL, &mut log).await?;
        let seed = super::field::encode_all(&[coin]);
        self.mark("bit_coin");
        let suppliers = layout.suppliers.len();
        let perms = permutations(
            self.encoding,
            &seed,
            self.shuffle_input.as_deref(),
            suppliers,
            layout.raw,
            &mut self.hash_counts,
        )?;
        let claim_ctx = self.claim_context(&seed);
        let mine = match (my_slot, own) {
            (Some(si), Some(own)) => self.claim(&layout, si, &own, &perms[si], &claim_ctx),
            _ => Vec::new(),
        };
        let claims = self
            .exchange_claims(&layout, mine, spec.chunk_bytes)
            .await?;
        let mut manifest = Manifest::new(self.encoding);
        manifest.update(&log);
        let raw = RawView {
            layout: &layout,
            stored: &stored,
            perms: &perms,
        };
        let mut verdict = self.check_claims(&raw, &claims, &claim_ctx, spec.check, &mut manifest);
        self.mark("bit_claims_checks");
        let aggregate = if spec.check != BitCheck::PerWitness && verdict.reject.is_none() {
            let report = self
                .aggregate_check(rng, &raw, &verdict.d_bits, &mut log, &mut manifest)
                .await?;
            if !(report.q_ok && report.gf_ok) {
                verdict.reject = Some(format!(
                    "aggregate residual check failed (q {}, gf {})",
                    report.q_ok, report.gf_ok
                ));
            }
            Some(report)
        } else {
            None
        };
        let oracle = (spec.check == BitCheck::Both).then(|| OracleReport {
            residual_reject: verdict.residual_reject.is_some(),
            batch_reject: verdict.reject.is_some(),
        });
        manifest.update(&log);
        self.valid_vote(&manifest, &verdict, aggregate.as_ref())
            .await?;
        self.mark("bit_valid");
        let dabits = self.xor_combine(&layout, &stored, &perms, xor_bank).await?;
        self.mark("dabit_xor");
        Ok(DabitBatch {
            dabits,
            raw_per_supplier: layout.raw,
            claim_bytes: layout.claim_bytes,
            aggregate,
            oracle,
        })
    }

    /// Exchange the raw dealings (one chunked flight) and keep every supplier's shares at this
    /// party, after checking their length and that the F_q shares are canonical.
    async fn store_raw_shares(
        &mut self,
        layout: &Layout,
        own: Option<&OwnRawBits>,
        chunk_bytes: usize,
    ) -> Result<StoredShares, ProtocolError> {
        let n = self.n();
        let mut messages = vec![Vec::new(); n];
        if let Some(own) = own {
            let xq = points::<Fq>(n);
            let xg = points::<Gf256>(n);
            for (x, message) in messages.iter_mut().enumerate() {
                message.reserve_exact(RAW_SHARE_BYTES * layout.raw);
                for (pq, pg) in own.q.iter().zip(&own.g) {
                    evaluate(pq, xq[x]).encode(message);
                    evaluate(pg, xg[x]).encode(message);
                }
            }
        }
        let own_message = std::mem::take(&mut messages[self.me()]);
        let max_total = RAW_SHARE_BYTES * layout.raw;
        let mut received = self
            .chunked_exchange(DEALING_FLIGHT, &messages, max_total, chunk_bytes)
            .await?;
        received.insert(self.ctx.my_id(), own_message);
        let mut stored = Vec::with_capacity(layout.suppliers.len());
        for &s in &layout.suppliers {
            let v = received
                .remove(&s)
                .ok_or_else(|| rejected(format!("no dealing from supplier {s}")))?;
            if v.len() != max_total {
                return Err(rejected(format!("raw dealing length from supplier {s}")));
            }
            let canonical = v
                .chunks(RAW_SHARE_BYTES)
                .all(|share| Fq::decode(&share[..4]).is_some());
            if !canonical {
                return Err(rejected(format!(
                    "non-canonical raw share from supplier {s}"
                )));
            }
            stored.push(v);
        }
        Ok(StoredShares(stored))
    }

    /// The claim context: `SHA3-256(tag || run context || shuffle coin)`.
    fn claim_context(&self, seed: &[u8]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(CLAIM_CONTEXT_TAG);
        h.update(self.context.as_bytes());
        h.update(seed);
        h.finalize().into()
    }

    /// Exchange the claims (one chunked flight); returns every member's claim, own included.
    async fn exchange_claims(
        &mut self,
        layout: &Layout,
        mine: Vec<u8>,
        chunk_bytes: usize,
    ) -> Result<Vec<Vec<u8>>, ProtocolError> {
        let messages = vec![mine.clone(); self.n()];
        let mut received = self
            .chunked_exchange(CLAIMS_FLIGHT, &messages, layout.claim_bytes, chunk_bytes)
            .await?;
        received.insert(self.ctx.my_id(), mine);
        Ok(received.into_values().collect())
    }

    /// Supplier `si`'s claim on its own raw bits under the permutation `perm`.
    fn claim(
        &self,
        layout: &Layout,
        si: usize,
        own: &OwnRawBits,
        perm: &[usize],
        ctx: &[u8; 32],
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(layout.claim_bytes);
        out.extend(layout.header(si, ctx));
        for &i in &perm[..layout.audited] {
            own.q[i].iter().for_each(|c| c.encode(&mut out));
            own.g[i].iter().for_each(|c| c.encode(&mut out));
        }
        let mut d_bits = relation_bits(layout, own, perm);
        tamper!(self.ctx, AggregateCheck, Bytes, d_bits);
        if layout.residuals {
            append_residuals(layout, own, perm, &d_bits, &mut out);
        }
        out.extend_from_slice(&d_bits);
        out
    }
}

/// A supplier's raw bits: for each, a random bit shared by a random polynomial of degree
/// `T - 1` on each side.
fn deal_own_bits<R: RngCore + ?Sized>(rng: &mut R, layout: &Layout) -> OwnRawBits {
    let degree = layout.coefficients - 1;
    let mut q = Vec::with_capacity(layout.raw);
    let mut g = Vec::with_capacity(layout.raw);
    for _ in 0..layout.raw {
        let bit: u8 = rng.gen::<u8>() & 1;
        q.push(random_poly(rng, Fq(u32::from(bit)), degree));
        g.push(random_poly(rng, Gf256(bit), degree));
    }
    OwnRawBits { q, g }
}

/// The packed bits `d = r XOR w` of every (bucket, witness) pair, in bucket-major order.
fn relation_bits(layout: &Layout, own: &OwnRawBits, perm: &[usize]) -> Vec<u8> {
    let mut d_bits = vec![0u8; layout.d_bytes];
    let mut k = 0;
    for bucket in 0..layout.count {
        let r = layout.position(perm, bucket, 0);
        for w in 1..layout.bucket {
            let wi = layout.position(perm, bucket, w);
            let d = ((own.q[r][0].0 & 1) ^ (own.q[wi][0].0 & 1)) as u8;
            d_bits[k / 8] |= d << (k % 8);
            k += 1;
        }
    }
    d_bits
}

/// The non-constant coefficients of each witness's residual sharings
/// `[r] - f [w]` (F_q) and `[r] + [w]` (GF(2^8)).
fn append_residuals(
    layout: &Layout,
    own: &OwnRawBits,
    perm: &[usize],
    d_bits: &[u8],
    out: &mut Vec<u8>,
) {
    let mut k = 0;
    for bucket in 0..layout.count {
        let r = layout.position(perm, bucket, 0);
        for w in 1..layout.bucket {
            let wi = layout.position(perm, bucket, w);
            let f = sign_of(bit_at(d_bits, k));
            k += 1;
            for t in 1..layout.coefficients {
                own.q[r][t].sub(f.mul(own.q[wi][t])).encode(out);
            }
            for t in 1..layout.coefficients {
                own.g[r][t].add(own.g[wi][t]).encode(out);
            }
        }
    }
}

fn rejected(why: String) -> ProtocolError {
    ProtocolError::CheckFailed(why)
}

/// The claim of one supplier, split into its parts after the structural checks.
struct ClaimParts<'c> {
    audits: &'c [u8],
    residuals: &'c [u8],
    d_bits: &'c [u8],
}

/// Length, header and padding checks of supplier index `si`'s claim `claim` (party `s`).
fn claim_parts<'c>(
    layout: &Layout,
    claim: &'c [u8],
    si: usize,
    s: PartyId,
    ctx: &[u8; 32],
) -> Result<ClaimParts<'c>, String> {
    if claim.len() != layout.claim_bytes {
        return Err(format!(
            "supplier {s} claim length {} != {}",
            claim.len(),
            layout.claim_bytes
        ));
    }
    if claim[..layout.header_bytes] != layout.header(si, ctx)[..] {
        return Err(format!("supplier {s} header/version/context check"));
    }
    let d_bits = &claim[layout.claim_bytes - layout.d_bytes..];
    let used_bits = layout.witnesses % 8;
    if used_bits != 0 && (d_bits[layout.d_bytes - 1] >> used_bits) != 0 {
        return Err(format!("supplier {s} nonzero d padding"));
    }
    let audit_end = layout.header_bytes + layout.audited * RAW_SHARE_BYTES * layout.coefficients;
    Ok(ClaimParts {
        audits: &claim[layout.header_bytes..audit_end],
        residuals: &claim[audit_end..layout.claim_bytes - layout.d_bytes],
        d_bits,
    })
}

/// Little-endian `u32` at `at`.
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

/// This party's view of the checks of one supplier's claim.
struct SupplierCheck<'a> {
    layout: &'a Layout,
    stored: &'a StoredShares,
    si: usize,
    s: PartyId,
    perm: &'a [usize],
    x_q: Fq,
    x_g: Gf256,
}

impl SupplierCheck<'_> {
    /// The first failed audit: a non-canonical coefficient, a constant term that is not a bit
    /// or differs between the two sides, or a polynomial that misses this party's share.
    fn audit(&self, audits: &[u8]) -> Option<String> {
        let t = self.layout.coefficients;
        let entry = RAW_SHARE_BYTES * t;
        let s = self.s;
        for (k, &i) in self.perm[..self.layout.audited].iter().enumerate() {
            let at = k * entry;
            let q: Vec<u32> = (0..t).map(|c| u32_at(audits, at + 4 * c)).collect();
            let g: Vec<Gf256> = audits[at + 4 * t..at + entry]
                .iter()
                .map(|&b| Gf256(b))
                .collect();
            if q.iter().any(|&v| v >= Q) {
                return Some(format!("supplier {s} noncanonical audit coefficient"));
            }
            if q[0] > 1 || u32::from(g[0].0) != q[0] {
                return Some(format!(
                    "supplier {s} audit: non-bit or unlinked constant at {i}"
                ));
            }
            let pq: Vec<Fq> = q.iter().map(|&v| Fq(v)).collect();
            if evaluate(&pq, self.x_q) != self.stored.q(self.si, i)
                || evaluate(&g, self.x_g) != self.stored.g(self.si, i)
            {
                return Some(format!("supplier {s} audit: own-point mismatch at {i}"));
            }
        }
        None
    }

    /// The per-witness residual checks, in claim order; `on_failure(is_mismatch, reason)` is
    /// called for each failure (a non-canonical coefficient, or a residual that misses this
    /// party's shares).
    fn residuals(&self, residuals: &[u8], d_bits: &[u8], mut on_failure: impl FnMut(bool, String)) {
        let layout = self.layout;
        let degree = layout.coefficients - 1;
        let entry = RAW_SHARE_BYTES * degree;
        let s = self.s;
        let mut k = 0;
        for bucket in 0..layout.count {
            let r = layout.position(self.perm, bucket, 0);
            for w in 1..layout.bucket {
                let at = k * entry;
                let d = bit_at(d_bits, k);
                k += 1;
                let q: Vec<u32> = (0..degree).map(|c| u32_at(residuals, at + 4 * c)).collect();
                if q.iter().any(|&v| v >= Q) {
                    on_failure(
                        false,
                        format!("supplier {s} noncanonical residual coefficient"),
                    );
                    continue;
                }
                let wi = layout.position(self.perm, bucket, w);
                let pq: Vec<Fq> = std::iter::once(Fq::zero())
                    .chain(q.iter().map(|&v| Fq(v)))
                    .collect();
                let pg: Vec<Gf256> = std::iter::once(Gf256::zero())
                    .chain(
                        residuals[at + 4 * degree..at + entry]
                            .iter()
                            .map(|&b| Gf256(b)),
                    )
                    .collect();
                let expected_q = self
                    .stored
                    .q(self.si, r)
                    .sub(sign_of(d).mul(self.stored.q(self.si, wi)))
                    .sub(Fq(u32::from(d)));
                let expected_g = self
                    .stored
                    .g(self.si, r)
                    .add(self.stored.g(self.si, wi))
                    .add(Gf256(d));
                if evaluate(&pq, self.x_q) != expected_q || evaluate(&pg, self.x_g) != expected_g {
                    on_failure(
                        true,
                        format!(
                            "supplier {s} residual check failed (bucket {bucket}, witness {w})"
                        ),
                    );
                }
            }
        }
    }
}

impl<T: Transport> Flights<'_, T> {
    /// Check every supplier's claim at this party, before any material is used. Every claim
    /// enters `manifest`.
    fn check_claims(
        &self,
        raw: &RawView<'_>,
        claims: &[Vec<u8>],
        ctx: &[u8; 32],
        mode: BitCheck,
        manifest: &mut Manifest,
    ) -> ClaimVerdict {
        let RawView {
            layout,
            stored,
            perms,
        } = *raw;
        let mut verdict = ClaimVerdict {
            reject: None,
            residual_reject: None,
            d_bits: vec![Vec::new(); layout.suppliers.len()],
        };
        for (si, &s) in layout.suppliers.iter().enumerate() {
            let claim = &claims[s as usize - 1];
            manifest.update(claim);
            let parts = match claim_parts(layout, claim, si, s, ctx) {
                Ok(parts) => parts,
                Err(why) => {
                    verdict.reject.get_or_insert(why);
                    continue;
                }
            };
            verdict.d_bits[si] = parts.d_bits.to_vec();
            let check = SupplierCheck {
                layout,
                stored,
                si,
                s,
                perm: &perms[si],
                x_q: Fq::from_int(self.me() as u64 + 1),
                x_g: Gf256::from_int(self.me() as u64 + 1),
            };
            if let Some(why) = check.audit(parts.audits) {
                verdict.reject.get_or_insert(why);
            }
            if !layout.residuals {
                continue;
            }
            check.residuals(parts.residuals, parts.d_bits, |is_mismatch, why| {
                if is_mismatch {
                    verdict.residual_reject.get_or_insert(why.clone());
                }
                if !is_mismatch || mode == BitCheck::PerWitness {
                    verdict.reject.get_or_insert(why);
                }
            });
        }
        verdict
    }

    /// The aggregate check: one random linear combination (Horner in the public order
    /// supplier, bucket, witness, with coins `theta_q`, `theta_gf`) of all residual relations
    /// in each field, opened; it must be zero. The opened shares enter `manifest`.
    async fn aggregate_check<R: RngCore + CryptoRng + ?Sized>(
        &mut self,
        rng: &mut R,
        raw: &RawView<'_>,
        d_bits: &[Vec<u8>],
        log: &mut Vec<u8>,
        manifest: &mut Manifest,
    ) -> Result<AggregateReport, ProtocolError> {
        let RawView {
            layout,
            stored,
            perms,
        } = *raw;
        let theta_q: FqExt = self.coin(rng, AGGREGATE_Q_LABEL, log).await?;
        let theta_g: Gf2Ext = self.coin(rng, AGGREGATE_GF_LABEL, log).await?;
        self.mark("bit_agg_coins");
        let started = std::time::Instant::now();
        let mut z_q = FqExt::zero();
        let mut horner_g = Gf2ExtHorner::new(theta_g);
        for (si, perm) in perms.iter().enumerate() {
            let mut k = 0;
            for bucket in 0..layout.count {
                let r = layout.position(perm, bucket, 0);
                for w in 1..layout.bucket {
                    let d = bit_at(&d_bits[si], k);
                    k += 1;
                    let wi = layout.position(perm, bucket, w);
                    let e_q = stored
                        .q(si, r)
                        .sub(sign_of(d).mul(stored.q(si, wi)))
                        .sub(Fq(u32::from(d)));
                    let e_g = stored.g(si, r).add(stored.g(si, wi)).add(Gf256(d));
                    z_q = z_q.mul(theta_q).add(embed_fq(e_q));
                    horner_g.push(e_g);
                }
            }
        }
        let z_g = horner_g.finish();
        let seconds = started.elapsed().as_secs_f64();
        let (q_ok, gf_ok) = self.open_aggregate(z_q, z_g, manifest).await?;
        self.mark("bit_agg_open");
        Ok(AggregateReport {
            terms: layout.suppliers.len() * layout.witnesses,
            seconds,
            q_ok,
            gf_ok,
        })
    }

    /// Open the two aggregate values; whether each is zero.
    async fn open_aggregate(
        &mut self,
        z_q: FqExt,
        z_g: Gf2Ext,
        manifest: &mut Manifest,
    ) -> Result<(bool, bool), ProtocolError> {
        let mut mine = super::field::encode_all(&[z_q]);
        z_g.encode(&mut mine);
        let mut messages = vec![mine; self.n()];
        for &peer in self.ctx.net().peers() {
            tamper!(
                self.ctx,
                AggregateCheck,
                Message {
                    to: peer,
                    payload: &mut messages[peer as usize - 1]
                }
            );
        }
        let received = self.exchange(messages).await?;
        let n = self.n();
        let (mut shares_q, mut shares_g) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for (x, v) in received.iter().enumerate() {
            let malformed = ProtocolError::Malformed {
                round: self.round,
                from: x as u32 + 1,
            };
            if v.len() != FqExt::ENCODED_BYTES + Gf2Ext::ENCODED_BYTES {
                return Err(rejected("aggregate share length".into()));
            }
            shares_q.push(FqExt::decode(&v[..FqExt::ENCODED_BYTES]).ok_or(malformed.clone())?);
            shares_g.push(Gf2Ext::decode(&v[FqExt::ENCODED_BYTES..]).ok_or(malformed)?);
            manifest.update(v);
        }
        let degree = self.ctx.threshold() - 1;
        let q_ok = Reconstructor::new(n, degree).open(&shares_q) == Some(FqExt::zero());
        let gf_ok = Reconstructor::new(n, degree).open(&shares_g) == Some(Gf2Ext::zero());
        Ok((q_ok, gf_ok))
    }

    /// The batch's VALID vote; fails unless every member voted for this party's digest.
    async fn valid_vote(
        &mut self,
        manifest: &Manifest,
        verdict: &ClaimVerdict,
        aggregate: Option<&AggregateReport>,
    ) -> Result<(), ProtocolError> {
        let batch_context = format!("{}|dabit-batch", self.context);
        let digest = manifest.digest(&batch_context, &mut self.hash_counts);
        let votes = self
            .exchange_same(vote(&digest, verdict.reject.is_none()))
            .await?;
        if all_agree(&votes, &digest) {
            return Ok(());
        }
        let aggregate = aggregate.map_or(String::new(), |a| {
            format!(" aggregate[q_ok={},gf_ok={}]", a.q_ok, a.gf_ok)
        });
        Err(rejected(format!(
            "bit bank not usable: {:?}{aggregate}",
            verdict.reject
        )))
    }

    /// DaBit `j` is the XOR of the representatives of bucket `j` of every supplier.
    async fn xor_combine(
        &mut self,
        layout: &Layout,
        stored: &StoredShares,
        perms: &[Vec<usize>],
        bank: &mut TripleBank<Fq>,
    ) -> Result<Vec<(u8, u32)>, ProtocolError> {
        let representative = |si: usize, j: usize| layout.position(&perms[si], j, 0);
        let mut acc_q: Vec<Fq> = (0..layout.count)
            .map(|j| stored.q(0, representative(0, j)))
            .collect();
        let mut acc_g: Vec<Gf256> = (0..layout.count)
            .map(|j| stored.g(0, representative(0, j)))
            .collect();
        for si in 1..layout.suppliers.len() {
            let next_q: Vec<Fq> = (0..layout.count)
                .map(|j| stored.q(si, representative(si, j)))
                .collect();
            let products = self.beaver_multiply(&acc_q, &next_q, bank).await?;
            for j in 0..layout.count {
                let twice = Fq(2).mul(products[j]);
                acc_q[j] = acc_q[j].add(next_q[j]).sub(twice);
                acc_g[j] = acc_g[j].add(stored.g(si, representative(si, j)));
            }
        }
        Ok(acc_g.iter().zip(&acc_q).map(|(g, q)| (g.0, q.0)).collect())
    }
}

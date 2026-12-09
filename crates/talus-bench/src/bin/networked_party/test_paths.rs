//! The test variants and the test fixtures of `networked_party`.
//!
//! **What.** Everything of the binary that only a test run reaches: the nonce-check test
//! variants (`--ncheck masked | dp`, `--kn` below `L N`, `--ncheck-only`) and the mask test
//! variants (`--mask-mode five | dabit2` with `--qmask false`), with the bank, the allocator
//! and the nonce step they run on, `[W] = A [Y]` and the opening of `B'` of the variants; the
//! allocator's controls and `--alloc-cheat` fixtures; the test profile's boundary values of the
//! nonce; the `--prefix` exposure; the circuit self-test (`--qcirc-selftest`); the golden
//! diagnostic after the online rounds; the durable ledger's probe (`--ledger-probe`,
//! `--probe-fault`, in `ledger_probe.rs`).
//!
//! **How to use.** `networked_party.rs` calls `variant_preprocessing` for a run off the
//! measured path and the fixtures at their points; nothing here runs under `--profile
//! os-model`.
//!
//! **How it works.** The code of the frozen harness's test paths, on the library's steps where
//! they exist (`docs/ARCHITECTURE.md`).

use super::*;

use rand::Rng;
use serde::{Deserialize, Serialize};

use talus_bench::net_add::{share_ints_for_test, ShareInt};
use talus_bench::net_and::{deal_triples, open_bits, TripleShare};
use talus_bench::net_and_batch::bit_gt_batch;
use talus_bench::net_cef_batch::sigma_flags;
use talus_mpc::boolean::BitShare;
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};
use talus_mpc::protocol::allocator::refill::{self, RefillRequest};
use talus_mpc::protocol::allocator::sizing::{
    MainBank, NonceCheck, SizingInput, GF_RANGE_TRIPLES_PER_MASK_WORD,
};
use talus_mpc::protocol::allocator::{
    self, controls,
    fixtures::{self, Fixture},
    AllocError,
};
use talus_mpc::protocol::bank::{self, BankReport, BankRequest};
use talus_mpc::protocol::clearance;
use talus_mpc::protocol::decompose;
use talus_mpc::protocol::lanes::{ClearMultiplier, LaneCircuit, Word};
use talus_mpc::protocol::masked_opening::MASKED_OPENING_ROUND;
use talus_mpc::protocol::masks;
use talus_mpc::protocol::nonce::{self, CheckedNonce, NonceRounds, RangeCheckInput, Verdict};

/// The ledger probe (`--ledger-probe`, `--probe-fault`; see that file).
#[path = "ledger_probe.rs"]
mod ledger_probe;
pub(super) use ledger_probe::ledger_probe;

/// A test variant of the preprocessing (`--ncheck masked | dp`, `--kn` below `L N`,
/// `--ncheck-only`, `--qmask false`): the bank and the nonce of this binary, the test masks
/// (`--mask-mode five | dabit2`) and the opening of B'. It ends there: the GF(2^8) conversion
/// of the test masks is not part of this binary. `None` if a check ended the run; the bank's
/// measurements go to `measures` once the opening of B' is done.
pub(super) async fn variant_preprocessing<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
    measures: &mut Option<Measures>,
) -> Result<Option<Prepared>> {
    let generated = generate_main_bank(run).await?;
    barrier(run.party, 1).await?;
    let Some(pooled) = nonce_step(run, stage).await? else {
        return Ok(None);
    };
    let w_sh = commitment_share(run, &pooled, stage);
    let Some(r_ar) = mask_step(run, stage).await? else {
        return Ok(None);
    };
    open_bprime(run, &w_sh, &r_ar, stage).await?;
    *measures = Some(generated);
    bail!("{TEST_MASKS_STOP_BEFORE_THE_CONVERSION}")
}

/// This run's allocator, set once after the main bank is generated.
static ALLOC: std::sync::OnceLock<std::sync::Mutex<Allocator>> = std::sync::OnceLock::new();
/// The entry and attempt as the consuming code sees them, set once at the start.
static CALLER: std::sync::OnceLock<Caller> = std::sync::OnceLock::new();
fn caller() -> Caller {
    *CALLER.get().expect("caller context")
}
pub(super) fn allocator() -> Result<&'static std::sync::Mutex<Allocator>> {
    ALLOC.get().ok_or_else(|| anyhow!("no allocator"))
}
fn with_allocator<V>(
    f: impl FnOnce(&mut Allocator) -> std::result::Result<V, AllocError>,
) -> Result<V> {
    Ok(f(&mut allocator()?.lock().unwrap())?)
}
/// GF(2^8) triples of `bank` for `phase`, as the GF(2^8) gadgets' shares at `point`.
fn alloc_triples_b(bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<TripleShare>> {
    let triples = with_allocator(|al| al.gf_triples(caller(), bank, phase, point, count))?;
    let share = |value: u8| BitShare { x: point, value };
    Ok(triples
        .into_iter()
        .map(|(a, b, c)| TripleShare {
            a: share(a),
            b: share(b),
            c: share(c),
        })
        .collect())
}
fn alloc_dabits_b(
    bank: usize,
    phase: &str,
    point: u8,
    count: usize,
) -> Result<(Vec<u8>, Vec<u32>)> {
    with_allocator(|al| al.dabits(caller(), bank, phase, point, count))
}
fn alloc_triples(phase: &str, point: u8, count: usize) -> Result<Vec<TripleShare>> {
    alloc_triples_b(0, phase, point, count)
}
fn alloc_qtriples(phase: &str, point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> {
    with_allocator(|al| al.fq_triples(caller(), 0, phase, point, count))
}
fn alloc_dabits(phase: &str, point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>)> {
    alloc_dabits_b(0, phase, point, count)
}
/// a fresh validated refill bank, bound to its mask round (bank id == round); earlier spares are never reused
fn alloc_add_bank(bank: usize, gf: Vec<(u8, u8, u8)>, da: Vec<(u8, u32)>) -> Result<()> {
    with_allocator(|al| al.add_refill_bank(bank, gf, da))
}

/// The refill bank of mask round `round` (`protocol::allocator::refill::refill_bank`), with the
/// batches' notes for the result line.
#[allow(clippy::too_many_arguments)]
async fn refill_bank<L: PartyLevel>(
    net: &Net<'_>,
    t: usize,
    idx: usize,
    entry: u64,
    attempt: u64,
    round: u64,
    pending: usize,
    chunk: usize,
) -> Result<(Vec<(u8, u8, u8)>, Vec<(u8, u32)>, String)> {
    let request = RefillRequest {
        caller: Caller { entry, attempt },
        round,
        pending,
        check: bit_check(),
        encoding: bank_encoding(),
        chunk_bytes: chunk,
    };
    let rng_for = |first_round: u64| private_rng(GEN_SEED ^ ((idx as u64 + 1) << 24) ^ first_round);
    let mut notes = Vec::new();
    let on_batch = |report: &BankReport, request: &BankRequest<'_>| {
        add_hash_counts(&report.hash_counts);
        notes.push(bank_note(report, request));
    };
    let (gf, da) = refill::refill_bank(
        bank_ctx::<L>(net, t, BankFaultScope::RefillBatch)?,
        &request,
        rng_for,
        on_batch,
    )
    .await?;
    Ok((gf, da, format!("batches={pending} {}", notes.join(" ; "))))
}

/// GF(2^8) triples of the range check of one 23-bit word of the test variants.
const RANGE_PER_WORD: usize = GF_RANGE_TRIPLES_PER_MASK_WORD;

#[derive(Serialize, Deserialize)]
struct Deal {
    bits: Vec<u8>,
    arith: Vec<u32>,
}

#[derive(Serialize, Deserialize)]
struct DaDeal {
    bits: Vec<u8>,
    arith: Vec<u32>,
}

/// Same serde layout as the opener's private wire type (x, value).
#[derive(Serialize, Deserialize, Clone, Copy)]
struct WireBit {
    x: u8,
    value: u8,
}

#[derive(Serialize, Deserialize)]
struct Reveal {
    contribution: Vec<u32>,
    pooled: Vec<u32>,
}

fn fips(r: u64, gamma2: u64, q: u64) -> (u64, i64) {
    let alpha = 2 * gamma2;
    let mut r0 = (r % alpha) as i64;
    if r0 > gamma2 as i64 {
        r0 -= alpha as i64;
    }
    let diff = r as i64 - r0;
    if diff == q as i64 - 1 {
        (0, r0 - 1)
    } else {
        ((diff / alpha as i64) as u64, r0)
    }
}
fn pw(mut a: u64, mut e: u64, q: u64) -> u64 {
    let mut r = 1u64;
    a %= q;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % q;
        }
        a = a * a % q;
        e >>= 1;
    }
    r
}
fn interp(pts: &[(u64, u64)], x0: u64, q: u64) -> u64 {
    let mut acc = 0u64;
    for (i, &(xi, yi)) in pts.iter().enumerate() {
        let (mut num, mut den) = (1u64, 1u64);
        for (j, &(xj, _)) in pts.iter().enumerate() {
            if i != j {
                num = num * ((x0 + q - xj) % q) % q;
                den = den * ((xi + q - xj) % q) % q;
            }
        }
        acc = (acc + yi * num % q * pw(den, q - 2, q)) % q;
    }
    acc
}
/// Reconstruct from all points, checking every point beyond the first t lies on the same polynomial.
fn open_checked(mut pts: Vec<(u64, u64)>, t: usize, q: u64) -> Option<u64> {
    pts.sort_unstable();
    let base = pts[..t].to_vec();
    if pts[t..].iter().all(|&(x, y)| interp(&base, x, q) == y) {
        Some(interp(&base, 0, q))
    } else {
        None
    }
}
fn shamir(v: u64, t: usize, n: usize, q: u64, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let poly: Vec<u64> = std::iter::once(v % q)
        .chain((1..t).map(|_| rng.gen_range(0..q)))
        .collect();
    (1..=n as u64)
        .map(|x| poly.iter().rev().fold(0u64, |acc, &a| (acc * x + a) % q))
        .collect()
}
fn s1_flat<L: PartyLevel>(y: &<L as MlDsaLevel>::S1Vec) -> Vec<u32> {
    (0..L::L).flat_map(|l| y.poly(l).coeffs.to_vec()).collect()
}

/// Outcome of a check: None = accepted; Some((kind, detail)) = rejected or aborted (detected).
type Detect = Option<(String, String)>;

/// Random-daBit link check of `words` (this party's Boolean shares, one word per entry) against the
/// arithmetic shares `arith` (one per word). daBits are allocated from the verified multi-party
/// bank (`gen::gen_bank`). Used only by the `--ncheck masked|dp` test variants. Order of the opened
/// residuals = order of `words`.
#[allow(clippy::too_many_arguments)]
async fn link_check(
    party: &Party,
    id: u32,
    me: u8,
    t: usize,
    n: usize,
    q: u64,
    peers: &[u32],
    words: &[Vec<BitShare>],
    arith: &[u64],
    width: usize,
    dab_round: u64,
    round_base: u64,
    seed: u64,
    stage: &mut Vec<String>,
    tag: &str,
) -> Result<Detect> {
    let nw = words.len();
    ensure!(
        arith.len() == nw && words.iter().all(|w| w.len() == width),
        "link_check: shape"
    );
    let nb = nw * width;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let _ = (seed, dab_round, peers, n);
    let (dab_bool, dab_ar) = alloc_dabits(&format!("{tag}_link"), me, nb)?; // VERIFIED daBit bank
    ensure!(
        dab_bool.len() == nb && dab_ar.len() == nb,
        "daBit allocation shape"
    );
    mark(stage, &format!("{tag}_dabit_bank_alloc"), t0, b0, party);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let e_sh: Vec<BitShare> = (0..nb)
        .map(|x| BitShare {
            x: me,
            value: words[x / width][x % width].value ^ dab_bool[x],
        })
        .collect();
    let e = match open_bits(party, round_base, &e_sh, t).await {
        Ok(v) => v,
        Err(err) => {
            mark(stage, &format!("{tag}_e_open"), t0, b0, party);
            return Ok(Some((
                "ABORT".into(),
                format!("stage={tag}_e_open reason=[{err:#}]"),
            )));
        }
    };
    mark(stage, &format!("{tag}_e_open"), t0, b0, party);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let resid: Vec<u32> = (0..nw)
        .map(|w| {
            let mut acc = 0u64;
            for i in 0..width {
                let x = w * width + i;
                let rq = dab_ar[x] as u64 % q;
                let bq = if e[x] == 1 { (1 + q - rq) % q } else { rq };
                acc = (acc + ((bq << i) % q)) % q;
            }
            ((arith[w] + q - acc) % q) as u32
        })
        .collect();
    let opened = match open_packed(party, id, t, &resid, round_base + 1).await? {
        Ok(o) => o,
        Err(e) => {
            mark(stage, &format!("{tag}_residual_open"), t0, b0, party);
            return Ok(Some((
                "ABORT".into(),
                format!("stage={tag}_residual_open reason=[{e}]"),
            )));
        }
    };
    mark(stage, &format!("{tag}_residual_open"), t0, b0, party);
    let bad: Vec<usize> = (0..nw).filter(|&w| opened[w] != 0).collect();
    if !bad.is_empty() {
        return Ok(Some((
            "REJECT".into(),
            format!("stage={tag}_link nonzero_residual_words={bad:?}"),
        )));
    }
    Ok(None)
}

/// Checked arithmetic opening of a vector of F_q shares with the existing dkg::open_coeffs_checked
/// (packed into polynomials; padding positions are zero at every party). Inner Err = detected.
async fn open_packed(
    party: &Party,
    id: u32,
    t: usize,
    mine: &[u32],
    round: u64,
) -> Result<std::result::Result<Vec<u64>, String>> {
    party.broadcast(round, &mine.to_vec()).await?;
    let got: HashMap<u32, Vec<u32>> = party.recv_from_all(round).await?;
    let m = mine.len();
    let npoly = m.div_ceil(N).max(1);
    let to_ps = |pid: u32, v: &[u32]| -> Result<PartyShare> {
        ensure!(v.len() == m, "packed opening: length from {pid}");
        let mut polys = vec![[0u32; N]; npoly];
        for (w, &x) in v.iter().enumerate() {
            polys[w / N][w % N] = x;
        }
        Ok(PartyShare {
            party_id: pid,
            polys,
        })
    };
    let mut shares = vec![to_ps(id, mine)?];
    for (&pid, v) in &got {
        shares.push(to_ps(pid, v)?);
    }
    shares.sort_by_key(|s| s.party_id);
    Ok(match open_coeffs_checked(&shares, t) {
        Ok(o) => Ok((0..m).map(|w| o[w / N][w % N] as u64).collect()),
        Err(e) => Err(format!("{e:?}")),
    })
}

/// A value of the nonce-check test variants that the nonce cheats change.
#[derive(Clone, Copy)]
enum VariantValue {
    /// `--ncheck masked`: the mask words a dealer deals in Boolean form.
    MaskWord,
    /// `--ncheck dp`: the words `sigma = g + b - 1` a dealer deals in Boolean form.
    Sigma,
}

/// Offers a value of the nonce-check test variants to the nonce step's fault injector (built
/// with the `fault-injection` feature only; otherwise nothing happens). The variants are test
/// code of this binary, not library steps; they take their faults from the same injector as
/// the measured nonce step: the mask words at `MaskBoolean`, the `sigma` words through
/// `NonceFaults::sigma_word` (only `n_maskmis` acts on them, as in the frozen harness; the
/// `NonceBits` edits of `n_qbit2`, `n_qbitm1` are for the nq check's bits, not these words).
fn variant_fault(value: VariantValue, id: u32, values: &mut [u64]) {
    #[cfg(feature = "fault-injection")]
    if let Some(injector) = fault_switches::nonce_if_built() {
        use talus_mpc::testing::{FaultInjector, FaultPoint, FaultTarget};
        match value {
            VariantValue::MaskWord => {
                injector.tamper(FaultPoint::MaskBoolean, id, FaultTarget::Field(values))
            }
            VariantValue::Sigma => injector.sigma_word(id, values),
        }
    }
    #[cfg(not(feature = "fault-injection"))]
    let _ = (value, id, values);
}

/// Masked nonce input check (alternative): per word (lane, dealer) the dealer's fresh full-field mask
/// R (both forms, independent coefficient streams, reserved for this check), link check, mask range
/// check, checked opening of beta = g + (b - 1) + R, then sigma = (beta - R) mod q and [sigma > 2b - 1].
#[allow(clippy::too_many_arguments)]
async fn nonce_check_masked(
    party: &Party,
    id: u32,
    me: u8,
    t: usize,
    n: usize,
    q: u64,
    bnd: u64,
    peers: &[u32],
    gsh: &[u64],
    kn: usize,
    seed: u64,
    stage: &mut Vec<String>,
) -> Result<Detect> {
    let idx = (id - 1) as usize;
    let nw = kn * n;
    // (i) masks for this party's own lanes
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut mrng = ChaCha20Rng::seed_from_u64(0x505_A5C0 ^ (seed << 24) ^ ((id as u64) << 8));
    let r_val: Vec<u64> = (0..kn).map(|_| mrng.gen_range(0..q)).collect();
    let mut r_word = r_val.clone();
    variant_fault(VariantValue::MaskWord, id, &mut r_word); // --cheat n_maskmis: the dealt word is not the mask
    let mut arng = ChaCha20Rng::seed_from_u64(mrng.gen());
    let mut brng = ChaCha20Rng::seed_from_u64(mrng.gen());
    let ar: Vec<Vec<u64>> = r_val
        .iter()
        .map(|&v| shamir(v, t, n, q, &mut arng))
        .collect();
    let bs = share_ints_for_test(&r_word, 23, t, n, &mut brng);
    let mk = |p: usize| Deal {
        bits: bs[p]
            .iter()
            .flat_map(|w| w.iter().map(|b| b.value))
            .collect(),
        arith: (0..kn).map(|j| ar[j][p] as u32).collect(),
    };
    for &j in peers {
        party.send_to(11, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Deal> = party
        .recv_round(11, peers)
        .await
        .context("recv nonce-check masks")?;
    deals.insert(id, mk(idx));
    let mut words: Vec<Vec<BitShare>> = Vec::with_capacity(nw);
    let mut marith: Vec<u64> = Vec::with_capacity(nw);
    for w in 0..nw {
        let (j, d) = (w / n, (w % n + 1) as u32);
        let dl = deals
            .get(&d)
            .ok_or_else(|| anyhow!("missing mask deal {d}"))?;
        ensure!(
            dl.bits.len() == 23 * kn && dl.arith.len() == kn,
            "mask deal {d} shape"
        );
        words.push(
            (0..23)
                .map(|i| BitShare {
                    x: me,
                    value: dl.bits[j * 23 + i],
                })
                .collect(),
        );
        marith.push(dl.arith[j] as u64 % q);
    }
    mark(stage, "nmask_deal", t0, b0, party);
    // (ii) link check of the masks
    if let Some(d) = link_check(
        party,
        id,
        me,
        t,
        n,
        q,
        peers,
        &words,
        &marith,
        23,
        12,
        600_000,
        0x505_DAB0 ^ seed,
        stage,
        "nlink",
    )
    .await?
    {
        return Ok(Some(d));
    }
    // (iii) mask range check
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let rtri: Vec<Vec<TripleShare>> = (0..nw)
        .map(|w| {
            deal_triples(
                RANGE_PER_WORD,
                t,
                n,
                &mut ChaCha20Rng::seed_from_u64(0x505_4A60 ^ (seed << 32) ^ w as u64),
            )
            .map(|mut v| v.swap_remove(idx))
        })
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let flags = bit_gt_batch(party, 800_000, &words, &vec![q - 1; nw], &rsl, t).await?;
    let fo = match open_bits(party, 900_000, &flags, t).await {
        Ok(v) => v,
        Err(err) => {
            return Ok(Some((
                "ABORT".into(),
                format!("stage=nmask_range_flags reason=[{err:#}]"),
            )))
        }
    };
    mark(stage, "nmask_range", t0, b0, party);
    let fl: Vec<(usize, usize)> = (0..nw)
        .filter(|&w| fo[w] == 1)
        .map(|w| (w / n, w % n + 1))
        .collect();
    if !fl.is_empty() {
        return Ok(Some((
            "REJECT".into(),
            format!("stage=nmask_range flagged={fl:?}"),
        )));
    }
    // (iv) checked opening of beta = g + (b - 1) + R
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let bsh: Vec<u32> = (0..nw)
        .map(|w| ((gsh[w] + bnd - 1 + marith[w]) % q) as u32)
        .collect();
    let beta = match open_packed(party, id, t, &bsh, 13).await? {
        Ok(v) => v,
        Err(e) => {
            mark(stage, "beta_open", t0, b0, party);
            return Ok(Some((
                "ABORT".into(),
                format!("stage=beta_open reason=[{e}]"),
            )));
        }
    };
    mark(stage, "beta_open", t0, b0, party);
    // (v) sigma and the range flag
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let stri: Vec<Vec<TripleShare>> = (0..nw)
        .map(|w| {
            deal_triples(
                161,
                t,
                n,
                &mut ChaCha20Rng::seed_from_u64(0x505_5160 ^ (seed << 32) ^ w as u64),
            )
            .map(|mut v| v.swap_remove(idx))
        })
        .collect::<Result<_>>()?;
    let ssl: Vec<&[TripleShare]> = stri.iter().map(|v| v.as_slice()).collect();
    let (sflag, _) = sigma_flags(party, 1_000_000, &words, &beta, q, 2 * bnd - 1, &ssl, t).await?;
    let so = match open_bits(party, 2_000_000, &sflag, t).await {
        Ok(v) => v,
        Err(err) => {
            return Ok(Some((
                "ABORT".into(),
                format!("stage=sigma_flags reason=[{err:#}]"),
            )))
        }
    };
    mark(stage, "sigma_range", t0, b0, party);
    let sf: Vec<(usize, usize)> = (0..nw)
        .filter(|&w| so[w] == 1)
        .map(|w| (w / n, w % n + 1))
        .collect();
    if !sf.is_empty() {
        return Ok(Some((
            "REJECT".into(),
            format!("stage=sigma_range flagged={sf:?}"),
        )));
    }
    Ok(None)
}

/// dry sizing on the SAME gadget code: (products per range word, products per conversion+BCC lane)
async fn q_sizes(gamma2: u64, beta: u64) -> Result<(usize, usize)> {
    Ok((
        masks::range_products_per_word()?,
        clearance::products_per_lane(gamma2, beta)?,
    ))
}
/// cleartext self-test of the SAME circuit code against independent FIPS functions (boundary + random values)
pub(super) async fn q_selftest<L: PartyLevel>() -> Result<()> {
    let q = 8380417u64;
    let gamma2 = L::GAMMA2 as u64;
    let beta = L::BETA as u64;
    let alpha = 2 * gamma2;
    let mut wv: Vec<u64> = vec![
        0,
        1,
        2,
        q - 1,
        q - 2,
        gamma2 - 1,
        gamma2,
        gamma2 + 1,
        gamma2 - beta - 1,
        gamma2 - beta,
        gamma2 - beta + 1,
        gamma2 + beta - 1,
        gamma2 + beta,
        gamma2 + beta + 1,
        gamma2 + beta + 2,
        alpha - 1,
        alpha,
        alpha + 1,
        15 * alpha + gamma2,
        16 * alpha - 1,
        16 * alpha,
        16 * alpha + 1,
        q - 1 - gamma2,
        q - gamma2,
        q - gamma2 + 1,
    ];
    for m in 1..16u64 {
        for d in [
            gamma2 - beta - 1,
            gamma2 - beta,
            gamma2 + beta,
            gamma2 + beta + 1,
        ] {
            wv.push(m * alpha + d);
            wv.push(m * alpha - d);
        }
    }
    let mut rng = ChaCha20Rng::seed_from_u64(0x618);
    for _ in 0..400 {
        wv.push(rng.gen_range(0..q));
    }
    wv.retain(|&w| w < q); // the domain of W is [0, q)
    let k = wv.len();
    let rv: Vec<u64> = (0..k)
        .map(|i| match i % 5 {
            0 => 0,
            1 => q - 1,
            2 => (q - wv[i]) % q,
            _ => rng.gen_range(0..q),
        })
        .collect();
    let bp: Vec<u64> = (0..k).map(|j| (wv[j] + rv[j]) % q).collect();
    let mut e = LaneCircuit::new(ClearMultiplier, k, 0);
    let rbits: Vec<Vec<u64>> = rv
        .iter()
        .map(|&r| (0..23).map(|i| (r >> i) & 1).collect())
        .collect();
    let d = decompose::convert(
        &mut e,
        &decompose::public_word(&bp),
        &decompose::shared_word(&rbits)?,
        gamma2,
    )
    .await?;
    let pass = clearance::lane_pass(&mut e, &d, gamma2, beta).await?;
    let (hb, x) = (&d.high, &d.low);
    let (mut bad, mut wrap) = (0usize, 0usize);
    for j in 0..k {
        let (w1, r0) = fips(wv[j], gamma2, q);
        let hv: u64 = (0..4).map(|i| hb[i].lane(j) << i).sum();
        let xv: u64 = (0..x.len()).map(|i| x[i].lane(j) << i).sum();
        let pv = pass.lane(j);
        let clear = r0.unsigned_abs() < gamma2 - beta;
        if xv as i64 != r0.rem_euclid(alpha as i64) {
            wrap += 1;
        } // FIPS corner r - r0 = q - 1 (informational)
        if hv != w1 || xv != wv[j] % alpha || (pv == 1) != clear || pv > 1 {
            bad += 1;
            println!(
                "MISMATCH w={} r={} hb={hv} w1={w1} x={xv} r0={r0} pass={pv} clear={clear}",
                wv[j], rv[j]
            );
        }
    }
    // comparator [v > q-1] and [v > c] on 23-bit words
    let mut cv: Vec<u64> = vec![
        0,
        1,
        q - 2,
        q - 1,
        q,
        q + 1,
        (1 << 23) - 1,
        (1 << 22),
        (1 << 22) - 1,
    ];
    for _ in 0..2000 {
        cv.push(rng.gen_range(0..(1u64 << 23)));
    }
    let mut cbad = 0usize;
    for &bound in &[
        q - 1,
        0u64,
        1,
        (1u64 << 23) - 2,
        (1u64 << 23) - 1,
        4_194_304,
        2 * gamma2,
    ] {
        let mut ec = LaneCircuit::new(ClearMultiplier, cv.len(), 0);
        let word: Word = (0..23)
            .map(|i| Wire::Shared(cv.iter().map(|&v| (v >> i) & 1).collect()))
            .collect();
        let f = ec.bit_gt(&word, bound).await?;
        for (j, &v) in cv.iter().enumerate() {
            if f.lane(j) != (v > bound) as u64 {
                cbad += 1;
            }
        }
    }
    let (pr, cc) = q_sizes(gamma2, beta).await?;
    println!("QSELFTEST conv_bcc_cases={k} mismatches={bad} wrap_region_x_eq_w_mod_alpha={wrap} comparator_cases={} comparator_mismatches={cbad} range_products_per_word={pr} conv_bcc_products_per_lane={cc} conv_rounds={}", cv.len() * 7, e.rounds());
    ensure!(bad == 0 && cbad == 0, "q self-test failed");
    Ok(())
}

/// The nonce range check (`--ncheck nq`) of the test path (`--ncheck-only`, `--kn` below
/// `L N`, `--qmask false`; the measured path runs it in `MemberSteps`), run by
/// `talus_mpc::protocol::nonce` on the verified F_q triples of the allocator, with a fresh
/// coefficient stream for the bit sharings (not the nonce stream). Returns the detection in the
/// binary's `Detect` form and, if the check accepted, the checked nonce. Lanes that do not cover
/// every coefficient run the test-only partial check (a build with the feature `fault-injection`
/// only).
#[allow(clippy::too_many_arguments)]
async fn nonce_range_check<L: PartyLevel>(
    net: &Net<'_>,
    id: u32,
    me: u8,
    t: usize,
    params: &NonceParams,
    lanes: &[usize],
    dealt: &DealtNonce,
    seed: u64,
    stage: &mut Vec<String>,
) -> Result<(Detect, Option<CheckedNonce>)> {
    let party = net.inner();
    let ctx = nonce_ctx::<L>(net, t, params, lanes)?;
    let mut bit_rng = private_rng(NONCE_BITS_SEED ^ (seed << 24) ^ ((id as u64) << 8));
    let rounds = NonceRounds::NETWORKED_RUN;
    let input = RangeCheckInput {
        params,
        lanes,
        dealt,
        rounds: &rounds,
    };
    let mut triples =
        |phase: &str, count: usize| alloc_qtriples(phase, me, count).map_err(|e| format!("{e:#}"));
    let (mut t0, mut b0) = (Instant::now(), party.bytes_sent());
    let mut stages = |name: &str| {
        mark(stage, name, t0, b0, party);
        (t0, b0) = (Instant::now(), party.bytes_sent());
    };
    let verdict = if lanes.len() == params.coefficients {
        nonce::range_check(ctx, &mut bit_rng, &input, &mut triples, &mut stages).await?
    } else {
        partial_range_check(ctx, &mut bit_rng, &input, &mut triples, &mut stages).await?
    };
    Ok(match verdict {
        Verdict::Accept(checked) => (None, Some(checked)),
        Verdict::Reject(r) => (Some((r.kind().to_string(), r.to_string())), None),
    })
}

/// TEST-ONLY: the range check on part of the coefficients (`--kn` below `L N`), which proves
/// nothing about the others (`nonce::range_check_partial`).
#[cfg(feature = "fault-injection")]
async fn partial_range_check(
    ctx: Ctx<'_, Net<'_>>,
    rng: &mut ChaCha20Rng,
    input: &RangeCheckInput<'_>,
    triples: &mut (dyn nonce::TripleSource + Send),
    stages: &mut (dyn FnMut(&str) + Send),
) -> Result<Verdict> {
    Ok(nonce::range_check_partial(ctx, rng, input, triples, stages).await?)
}

/// Without the test feature a partial range check does not exist (refused up front in
/// [`nonce_step`]).
#[cfg(not(feature = "fault-injection"))]
async fn partial_range_check(
    _: Ctx<'_, Net<'_>>,
    _: &mut ChaCha20Rng,
    _: &RangeCheckInput<'_>,
    _: &mut (dyn nonce::TripleSource + Send),
    _: &mut (dyn FnMut(&str) + Send),
) -> Result<Verdict> {
    bail!("{TEST_NONCE_CHECKS_ONLY_IN_TEST_BUILD}")
}

/// TEST-ONLY: the pooled share of a nonce that the test variants of the nonce check accepted;
/// they give no `CheckedNonce` (only the library's full range check does).
#[cfg(feature = "fault-injection")]
fn unchecked_nonce(dealt: &DealtNonce) -> Result<CheckedNonce> {
    Ok(CheckedNonce::unchecked_for_tests(dealt.pooled.clone()))
}

/// Without the test feature the test variants do not run (refused up front in [`nonce_step`]).
#[cfg(not(feature = "fault-injection"))]
fn unchecked_nonce(_: &DealtNonce) -> Result<CheckedNonce> {
    bail!("{TEST_NONCE_CHECKS_ONLY_IN_TEST_BUILD}")
}

/// The protocol context of the nonce step at the level `L`, with the nonce cheats when built with
/// them.
fn nonce_ctx<'a, L: PartyLevel>(
    net: &'a Net<'a>,
    t: usize,
    params: &NonceParams,
    lanes: &[usize],
) -> Result<Ctx<'a, Net<'a>>> {
    let ctx = protocol_ctx::<L>(net, t)?;
    #[cfg(feature = "fault-injection")]
    let ctx = ctx.with_faults(fault_switches::nonce(
        params,
        lanes,
        ctx.committee_size(),
        L::ALPHA,
    ));
    #[cfg(not(feature = "fault-injection"))]
    let _ = (params, lanes);
    Ok(ctx)
}

/// V5-style D/p nonce input check with the random-daBit link: the dealer deals the `width` Boolean
/// bits of sigma = g + b - 1 (`NonceParams::sigma_width`, 18 at n = 5); the link residual is
/// D = g + (b - 1) - sum 2^i \[beta_i\]_q; range flag [sigma > 2b - 1].
#[allow(clippy::too_many_arguments)]
async fn nonce_check_dp(
    party: &Party,
    id: u32,
    me: u8,
    t: usize,
    n: usize,
    q: u64,
    (bnd, width): (u64, usize),
    peers: &[u32],
    gsh: &[u64],
    my_lane_vals: &[u64],
    kn: usize,
    seed: u64,
    stage: &mut Vec<String>,
) -> Result<Detect> {
    let idx = (id - 1) as usize;
    let nw = kn * n;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut srng = ChaCha20Rng::seed_from_u64(0x505_D900 ^ (seed << 24) ^ ((id as u64) << 8));
    let mut sig: Vec<u64> = my_lane_vals
        .iter()
        .map(|&g| ((g + bnd - 1) % q) & ((1 << width) - 1))
        .collect();
    variant_fault(VariantValue::Sigma, id, &mut sig); // --cheat n_maskmis: the dealt word is not sigma
    let bs = share_ints_for_test(&sig, width, t, n, &mut srng);
    let mk = |p: usize| {
        bs[p]
            .iter()
            .flat_map(|w| w.iter().map(|b| b.value))
            .collect::<Vec<u8>>()
    };
    for &j in peers {
        party.send_to(11, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Vec<u8>> = party
        .recv_round(11, peers)
        .await
        .context("recv sigma bits")?;
    deals.insert(id, mk(idx));
    let mut words: Vec<Vec<BitShare>> = Vec::with_capacity(nw);
    for w in 0..nw {
        let (j, d) = (w / n, (w % n + 1) as u32);
        let dl = deals
            .get(&d)
            .ok_or_else(|| anyhow!("missing sigma deal {d}"))?;
        ensure!(dl.len() == width * kn, "sigma deal {d} shape");
        words.push(
            (0..width)
                .map(|i| BitShare {
                    x: me,
                    value: dl[j * width + i],
                })
                .collect(),
        );
    }
    mark(stage, "sigma_bits_deal", t0, b0, party);
    let shifted: Vec<u64> = gsh.iter().map(|&g| (g + bnd - 1) % q).collect();
    if let Some(d) = link_check(
        party,
        id,
        me,
        t,
        n,
        q,
        peers,
        &words,
        &shifted,
        width,
        12,
        600_000,
        0x505_DAB0 ^ seed,
        stage,
        "dlink",
    )
    .await?
    {
        return Ok(Some(d));
    }
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let rtri: Vec<Vec<TripleShare>> = (0..nw)
        .map(|w| alloc_triples(&format!("dp_range_w{w}"), me, 3 * width))
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let flags = bit_gt_batch(party, 800_000, &words, &vec![2 * bnd - 1; nw], &rsl, t).await?;
    let fo = match open_bits(party, 900_000, &flags, t).await {
        Ok(v) => v,
        Err(err) => {
            return Ok(Some((
                "ABORT".into(),
                format!("stage=dp_range_flags reason=[{err:#}]"),
            )))
        }
    };
    mark(stage, "dp_range", t0, b0, party);
    let fl: Vec<(usize, usize)> = (0..nw)
        .filter(|&w| fo[w] == 1)
        .map(|w| (w / n, w % n + 1))
        .collect();
    if !fl.is_empty() {
        return Ok(Some((
            "REJECT".into(),
            format!("stage=dp_range flagged={fl:?}"),
        )));
    }
    Ok(None)
}

/// TEST VARIANTS ONLY (the measured path generates its bank in `MemberSteps::generate_bank`):
/// generates the verified main bank on the live mesh with the exact counts of the test variant
/// (`protocol::allocator::sizing`: the variant's nonce check, coverage and masks) and installs
/// the allocator with its controls and the `--alloc-cheat` fixture; refill banks are generated
/// per mask round only if needed. The measurements of the generation.
async fn generate_main_bank<L: PartyLevel>(run: &Run<'_, L>) -> Result<Measures> {
    let (cli, party) = (run.cli, run.party);
    let (n, k) = (run.n, run.k);
    let check = bit_check();
    party.set_flight_delay_ms(cli.flight_delay_ms);
    let groups_start = party.send_groups();
    let (entry_id, attempt_id) = (cli.seed, cli.attempt);
    CALLER
        .set(Caller {
            entry: entry_id,
            attempt: attempt_id,
        })
        .map_err(|_| anyhow!("caller context already set"))?;
    ensure!(
        !cli.qmask || cli.ncheck == "nq",
        "--qmask requires --ncheck nq"
    );
    let nonce_check = if cli.ncheck == "nq" {
        NonceCheck::FieldRange
    } else {
        NonceCheck::TestVariant
    };
    let sizing = SizingInput {
        coordinates: k,
        checked_lanes: cli.kn,
        committee_size: n,
        threshold: run.t,
        nonce: &run.nparams,
        nonce_check,
        full_field_masks: cli.qmask,
        reserve_bits: cli.qres,
        gamma2: run.gamma2,
        beta: run.beta,
    };
    let plan = MainBank::plan(&sizing)?;
    let (n_gf, n_da, n_qx) = (plan.gf_triples, plan.dabits, plan.fq_triples);
    let (tg, bg, cg) = (Instant::now(), party.bytes_sent(), cpu_s());
    let cctx = format!("entry={entry_id}|attempt={attempt_id}|bank=b0|role=main");
    let request = BankRequest {
        gf_triples: n_gf,
        dabits: n_da,
        fq_triples: n_qx,
        buckets: plan.buckets,
        check,
        encoding: bank_encoding(),
        context: &cctx,
        first_round: MAIN_BANK_ROUND,
        chunk_bytes: cli.chunk_bytes,
    };
    let mut rng = private_rng(GEN_SEED ^ ((run.idx as u64 + 1) << 24) ^ MAIN_BANK_ROUND);
    let bank = bank::generate(
        bank_ctx::<L>(run.net, run.t, BankFaultScope::MainBank)?,
        &mut rng,
        &request,
    )
    .await?;
    add_hash_counts(&bank.report.hash_counts);
    let go_note = bank_note(&bank.report, &request);
    ensure!(
        bank.gf_triples.len() == n_gf && bank.dabits.len() == n_da && bank.fq_triples.len() == n_qx,
        "generated bank sizes"
    );
    let controls = install_allocator(run, bank, &plan)?;
    let gen_note = format!("main_bank[gf={n_gf},da={n_da}] {go_note} {controls} q_consumer_triples={n_qx} qsizes[range_per_word={},conv_bcc_per_lane={},reserve_bits={}]", plan.range_products_per_word, plan.products_per_lane, cli.qres);
    let measures = Measures {
        gen_ms: tg.elapsed().as_secs_f64() * 1e3,
        gen_bytes: party.bytes_sent() - bg,
        gen_cpu: cpu_s() - cg,
        gen_peak: peak_mb(),
        gen_note,
        cpu_after_gen: cpu_s(),
        groups_start,
        groups_after_gen: party.send_groups(),
        prep_ms: 0.0,
        prep_bytes: 0,
        groups_after_prep: 0,
    };
    Ok(measures)
}

/// TEST VARIANTS ONLY: builds the run's allocator from the main bank (the reserve split off with
/// `--qmask`), runs its controls and the `--alloc-cheat` fixture ([`allocator_controls`]) and
/// installs it. The controls' result-line field.
fn install_allocator<L: PartyLevel>(
    run: &Run<'_, L>,
    bank: bank::Bank,
    plan: &MainBank,
) -> Result<String> {
    let cli = run.cli;
    let mut planned = bank.fq_triples;
    let reserve = planned.split_off(planned.len() - plan.reserve_fq_triples);
    let mut banks = vec![allocator::Bank::new(bank.gf_triples, bank.dabits).with_fq(planned)];
    if cli.qmask {
        banks.push(allocator::Bank::new(vec![], vec![]).with_fq(reserve));
    }
    let mut al = Allocator::new(
        run.me,
        Caller {
            entry: cli.seed,
            attempt: cli.attempt,
        },
        banks,
    );
    if cli.qmask {
        al = al.with_reserve_bank(1);
    }
    let controls = allocator_controls(run, &mut al, plan)?;
    ALLOC
        .set(std::sync::Mutex::new(al))
        .map_err(|_| anyhow!("allocator already set"))?;
    Ok(controls)
}

/// Runs the allocator's local controls BEFORE any consumer message (no network) and applies the
/// `--alloc-cheat` fixture. The controls' result-line field. Both paths call it on their
/// allocator right after the main bank (the measured path from [`PartyHooks`]).
pub(super) fn allocator_controls<L: PartyLevel>(
    run: &Run<'_, L>,
    al: &mut Allocator,
    plan: &MainBank,
) -> Result<String> {
    let cli = run.cli;
    let controls = controls::run(al, plan.gf_triples, plan.fq_triples);
    ensure!(
        Fixture::SWITCHES.contains(&cli.alloc_cheat.as_str()),
        "unknown alloc_cheat {}",
        cli.alloc_cheat
    );
    if let Some(fixture) = Fixture::from_switch(
        &cli.alloc_cheat,
        plan.gf_triples,
        run.me,
        cli.attempt,
        run.n,
    ) {
        fixtures::apply(al, &fixture);
    }
    Ok(controls.to_string())
}

/// TEST VARIANTS ONLY (the measured path runs it in `MemberSteps::prepare`): steps 1 and 1b,
/// each member deals its own contribution to all of C (`protocol::nonce`), then the per-dealer
/// nonce input check on `kn` coefficient lanes, BEFORE any use of the nonce. This member's share
/// of the checked nonce, or `None` if the run ended (a detected nonce cheat, or
/// `--ncheck-only`). A build without the feature `fault-injection` refuses the checks that give
/// no `CheckedNonce` (`--kn` below `L N`, the test variants) before the mesh is set up, and again
/// here before the dealing.
async fn nonce_step<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
) -> Result<Option<S1<L>>> {
    let cli = run.cli;
    ensure!(
        ["masked", "dp", "nq"].contains(&cli.ncheck.as_str()),
        "--ncheck must be one of: nq (required by --profile os-model), masked, dp (test variants)"
    );
    let (t0, b0) = (Instant::now(), run.party.bytes_sent());
    let len = run.nparams.coefficients;
    ensure!(cli.kn >= 2 && cli.kn <= len, "kn out of range");
    require_checked_nonce::<L>(cli)?;
    let lanes_n = nonce::check_lanes(cli.kn, len)?;
    let mut rng = private_rng(NONCE_SEED ^ (cli.seed << 20) ^ run.id as u64);
    let mut my_vals = nonce::sample_contribution(&run.nparams, &mut rng);
    test_boundary_values(run, &lanes_n, &mut my_vals);
    let dealt = nonce::deal_contribution(
        nonce_ctx::<L>(run.net, run.t, &run.nparams, &lanes_n)?,
        &mut rng,
        &my_vals,
        NonceRounds::NETWORKED_RUN.contribution,
    )
    .await?;
    mark(stage, "nonce_deal", t0, b0, run.party);
    let Some(checked) = nonce_input_check(run, &lanes_n, &dealt, stage).await? else {
        return Ok(None);
    };
    // [W] = A [Y] uses the checked nonce, the same value the online part signs with
    Ok(Some(s1_of::<L, _>(checked.pooled())))
}

/// TEST profile fixture (not under `os-model`): boundary values of the nonce bound on the first
/// two checked lanes `lanes_n` of the contributions `values` of the last two parties (4 and 5 in
/// a committee of 5). The range check accepts them.
pub(super) fn test_boundary_values<L: PartyLevel>(
    run: &Run<'_, L>,
    lanes_n: &[usize],
    values: &mut [u64],
) {
    if os_randomness() {
        return;
    }
    let q = run.q;
    let cen = |v: i64| -> u64 { ((v % q as i64 + q as i64) % q as i64) as u64 };
    let bi = run.nparams.bound as i64;
    if run.id == run.roles.last {
        values[lanes_n[0]] = cen(-bi + 1);
        values[lanes_n[1]] = cen(bi);
    }
    if run.id == run.roles.second_last {
        values[lanes_n[0]] = cen(bi);
        values[lanes_n[1]] = cen(-bi + 1);
    }
}

/// Step 1b: the nonce input check of `--ncheck` (the range check `nq`, or a test variant). The
/// checked nonce if the run goes on; a detection is printed, checked against the expected
/// outcome of the cheat, and ends the run, as does `--ncheck-only`.
async fn nonce_input_check<L: PartyLevel>(
    run: &Run<'_, L>,
    lanes_n: &[usize],
    dealt: &DealtNonce,
    stage: &mut Vec<String>,
) -> Result<Option<CheckedNonce>> {
    let (cli, party) = (run.cli, run.party);
    let (id, me, t, n, q) = (run.id, run.me, run.t, run.n, run.q);
    let bnd = run.nparams.bound;
    let cheat = cli.cheat.as_str();
    let gsh: Vec<u64> = (0..cli.kn * n)
        .map(|w| dealt.by_dealer[w % n][lanes_n[w / n]] as u64 % q)
        .collect();
    let my_lane_vals: Vec<u64> = lanes_n.iter().map(|&c| dealt.contribution[c]).collect();
    let tn = Instant::now();
    let bn = party.bytes_sent();
    let (outcome, checked) = if cli.ncheck == "nq" {
        nonce_range_check::<L>(
            run.net,
            id,
            me,
            t,
            &run.nparams,
            lanes_n,
            dealt,
            cli.seed,
            stage,
        )
        .await?
    } else if cli.ncheck == "masked" {
        (
            nonce_check_masked(
                party, id, me, t, n, q, bnd, &run.peers, &gsh, cli.kn, cli.seed, stage,
            )
            .await?,
            None,
        )
    } else {
        (
            nonce_check_dp(
                party,
                id,
                me,
                t,
                n,
                q,
                (bnd, run.nparams.sigma_width()),
                &run.peers,
                &gsh,
                &my_lane_vals,
                cli.kn,
                cli.seed,
                stage,
            )
            .await?,
            None,
        )
    };
    let ncheck_ms = tn.elapsed().as_secs_f64() * 1e3;
    let ncheck_bytes = party.bytes_sent() - bn;
    if let Some((kind, detail)) = outcome {
        report_nonce_detection(run, &kind, &detail, (ncheck_ms, ncheck_bytes), stage)?;
        return Ok(None);
    }
    ensure!(!cheat.starts_with("n_"), "nonce cheat {cheat} was accepted");
    if cli.ncheck_only {
        println!("V505 PARTY {id} cheat={cheat} ncheck={} kn={} NONCE-ACCEPT ncheck_ms={ncheck_ms:.1} ncheck_bytes={ncheck_bytes} {}", cli.ncheck, cli.kn, stage.join(" "));
        return Ok(None);
    }
    // the test variants give no CheckedNonce (only the library's full range check does)
    let checked = match checked {
        Some(checked) => checked,
        None => unchecked_nonce(dealt)?,
    };
    Ok(Some(checked))
}

/// TEST VARIANTS ONLY: step 2, `[W] = A [Y]` on the pooled share (only after the nonce check;
/// `protocol::masked_opening`). This party's shares of the commitment's coordinates.
fn commitment_share<L: PartyLevel>(
    run: &Run<'_, L>,
    pooled: &S1<L>,
    stage: &mut Vec<String>,
) -> Vec<u64> {
    let (t0, b0) = (Instant::now(), run.party.bytes_sent());
    let a = L::expand_a(&run.pk.rho);
    let w_sh: Vec<u64> = masked_opening::commitment_share::<L>(&a, pooled, &run.lanes);
    mark(stage, "aw", t0, b0, run.party);
    w_sh
}

/// TEST VARIANTS ONLY: step 3, the test masks (`--mask-mode five` or `dabit2`, with
/// `--qmask false`), whose Boolean words are not used, since their GF(2^8) conversion is not in
/// this binary (only the values). The full-field masks of `--qmask` run only on the measured
/// path (`MemberSteps`). `None` if a test variant ended the run.
async fn mask_step<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
) -> Result<Option<Vec<u64>>> {
    ensure!(!run.cli.qmask, "{PARTIAL_CHECK_NEEDS_TEST_MASKS}");
    if run.cli.mask_mode == "five" {
        return five_masks(run, stage).await;
    }
    ensure!(run.cli.mask_mode == "dabit2", "--mask-mode five | dabit2");
    Ok(Some(dabit2_masks(run, stage).await?))
}

/// The dealt masks of `--mask-mode five`: per lane and dealer the Boolean word and the
/// arithmetic share, and the arithmetic mask values.
struct FiveDeal {
    width: usize,
    r_bits: Vec<Vec<Vec<BitShare>>>,
    a_w: Vec<Vec<u64>>,
    r_ar: Vec<u64>,
}

/// `--mask-mode five` (test variant): fresh privately sampled masks with independent arithmetic
/// and Boolean dealing (step 3), the mask-link check (3b) and the range check of every dealt
/// Boolean word (4). The mask values, or `None` if a check ended the run.
async fn five_masks<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
) -> Result<Option<Vec<u64>>> {
    let deal = five_mask_deal(run, stage).await?;
    if !five_link_check(run, &deal, stage).await? {
        return Ok(None);
    }
    if !five_range_check(run, &deal.r_bits, stage).await? {
        return Ok(None);
    }
    Ok(Some(deal.r_ar))
}

/// A dealer's mask words of `--mask-mode five`: the word width, the arithmetic shares
/// `[lane][party]` and the Boolean shares `[party][lane][bit]`.
type MaskShares = (usize, Vec<Vec<u64>>, Vec<Vec<Vec<BitShare>>>);

/// Step 3 of `--mask-mode five`: this dealer's mask words, with the mask cheats of the fixture.
/// The word width, the arithmetic shares `[lane][party]` and the Boolean shares
/// `[party][lane][bit]`.
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
fn five_mask_shares<L: PartyLevel>(run: &Run<'_, L>) -> Result<MaskShares> {
    let cli = run.cli;
    let (id, t, n, k, q, alpha) = (run.id, run.t, run.n, run.k, run.q, run.alpha);
    let cheat = cli.cheat.as_str();
    let width: usize = if cli.v5width { 19 } else { 23 };
    let bound: u64 = if cli.v5width { alpha } else { q };
    let mut mrng = ChaCha20Rng::seed_from_u64(0x505_3A5C ^ (cli.seed << 24) ^ ((id as u64) << 8));
    let mut r_val: Vec<u64> = (0..k).map(|_| mrng.gen_range(0..bound)).collect();
    let mut r_word = r_val.clone(); // the Boolean word dealt
    let (last, second_last) = (id == run.roles.last, id == run.roles.second_last);
    if last && cheat == "link" {
        r_word[0] = (r_val[0] + alpha) % q;
    }
    if last && cheat == "alias" {
        r_val[0] = mrng.gen_range(0..8191);
        r_word[0] = r_val[0] + q;
    }
    if second_last && cheat == "cancel" {
        r_val[0] = (r_val[0] + 12_345) % q; // arithmetic value shifted, Boolean word unchanged
    }
    if last && cheat == "cancel" {
        r_val[0] = (r_val[0] + q - 12_345) % q;
    }
    let mut arng = ChaCha20Rng::seed_from_u64(mrng.gen()); // arithmetic coefficients
    let mut brng = ChaCha20Rng::seed_from_u64(mrng.gen()); // Boolean coefficients, independent stream
    let mut ar: Vec<Vec<u64>> = (0..k)
        .map(|j| shamir(r_val[j], t, n, q, &mut arng))
        .collect(); // [lane][party]
    if cheat == "cancelpoly" && (second_last || last) {
        for p in 0..n {
            let x = (p + 1) as u64;
            let e = 777 * x % q * x % q * x % q; // degree-3 error, opposite signs at the last two dealers
            ar[0][p] = if second_last {
                (ar[0][p] + e) % q
            } else {
                (ar[0][p] + q - e) % q
            };
        }
    }
    if last && cheat == "badarith" {
        ar[0][0] = (ar[0][0] + 1) % q; // party 1's arithmetic share off the polynomial
    }
    let mut bs = share_ints_for_test(&r_word, width, t, n, &mut brng); // [party][lane][bit]
    if last && cheat == "nonbit" {
        let s = talus_mpc::boolean::bshare(2, t, n, &mut brng)?; // proper sharing of the non-bit value 2
        for p in 0..n {
            bs[p][0][0] = s[p];
        }
    }
    if last && cheat == "badpoly" {
        bs[0][0][0].value ^= 1; // party 1's Boolean share off the polynomial
    }
    Ok((width, ar, bs))
}

/// Step 3 of `--mask-mode five`: every dealer sends each party its shares; this party's Boolean
/// words and arithmetic shares per lane and dealer, and the mask values.
async fn five_mask_deal<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
) -> Result<FiveDeal> {
    let party = run.party;
    let (id, idx, me, n, k, q) = (run.id, run.idx, run.me, run.n, run.k, run.q);
    let peers = run.peers.clone();
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let (width, ar, bs) = five_mask_shares(run)?;
    let mk = |p: usize| Deal {
        bits: bs[p]
            .iter()
            .flat_map(|w| w.iter().map(|b| b.value))
            .collect(),
        arith: (0..k).map(|j| ar[j][p] as u32).collect(),
    };
    for &j in &peers {
        party.send_to(2, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Deal> = party
        .recv_round(2, &peers)
        .await
        .context("recv mask deals")?;
    deals.insert(id, mk(idx));
    let mut r_bits: Vec<Vec<Vec<BitShare>>> = vec![Vec::with_capacity(n); k]; // [lane][dealer][bit]
    let mut a_w: Vec<Vec<u64>> = vec![Vec::with_capacity(n); k]; // [lane][dealer] arithmetic share
    for d in 1..=n as u32 {
        let dl = deals.get(&d).ok_or_else(|| anyhow!("missing deal {d}"))?;
        ensure!(
            dl.bits.len() == width * k && dl.arith.len() == k,
            "deal {d} shape"
        );
        for j in 0..k {
            r_bits[j].push(
                (0..width)
                    .map(|i| BitShare {
                        x: me,
                        value: dl.bits[j * width + i],
                    })
                    .collect(),
            );
            a_w[j].push(dl.arith[j] as u64 % q);
        }
    }
    let r_ar: Vec<u64> = a_w
        .iter()
        .map(|v| v.iter().fold(0u64, |s, &x| (s + x) % q))
        .collect();
    mark(stage, "mask_deal", t0, b0, party);
    Ok(FiveDeal {
        width,
        r_bits,
        a_w,
        r_ar,
    })
}

/// Step 3b of `--mask-mode five`, the mask-link check. daBits from a TEST-ONLY dealer, the first
/// party (seeded; it knows every daBit). This is the --mask-mode five branch; --profile os-model
/// requires --qmask and --mask-mode dabit2, never reaches it, and takes its daBits from the
/// verified bank the parties generate over the mesh. `true` if the run goes on; a detection is
/// printed and checked against the cheat (and ends the run), as does `--v5width`.
async fn five_link_check<L: PartyLevel>(
    run: &Run<'_, L>,
    deal: &FiveDeal,
    stage: &mut Vec<String>,
) -> Result<bool> {
    let nb = run.k * run.n * deal.width; // order: lane, dealer, bit
    let (dab_bool, dab_ar) = five_test_dabits(run, nb, stage).await?;
    let Some(e) = five_open_e(run, deal, &dab_bool, stage).await? else {
        return Ok(false);
    };
    let Some(opened) = five_residuals(run, deal, &dab_ar, &e, stage).await? else {
        return Ok(false);
    };
    five_link_verdict(run, deal.width, &opened, stage)
}

/// The TEST-ONLY daBits of the link check, dealt by the first party: this party's binary and F_q
/// shares.
async fn five_test_dabits<L: PartyLevel>(
    run: &Run<'_, L>,
    nb: usize,
    stage: &mut Vec<String>,
) -> Result<(Vec<u8>, Vec<u32>)> {
    let (cli, party) = (run.cli, run.party);
    let (id, t, n, q) = (run.id, run.t, run.n, run.q);
    let peers = run.peers.clone();
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let dealer = run.roles.first;
    let (dab_bool, dab_ar): (Vec<u8>, Vec<u32>) = if id == dealer {
        let mut drng = ChaCha20Rng::seed_from_u64(0x505_DAB1 ^ cli.seed);
        let rb: Vec<u64> = (0..nb).map(|_| drng.gen_range(0..2u64)).collect();
        let bsh = share_ints_for_test(&rb, 1, t, n, &mut drng); // [party][bit][1]
        let ash: Vec<Vec<u64>> = rb.iter().map(|&r| shamir(r, t, n, q, &mut drng)).collect(); // [bit][party]
        let pack = |p: usize| DaDeal {
            bits: bsh[p].iter().map(|w| w[0].value).collect(),
            arith: ash.iter().map(|v| v[p] as u32).collect(),
        };
        for &j in &peers {
            party.send_to(4, j, &pack((j - 1) as usize)).await?;
        }
        let mine = pack((dealer - 1) as usize);
        (mine.bits, mine.arith)
    } else {
        let got: HashMap<u32, DaDeal> = party
            .recv_round(4, &[dealer])
            .await
            .context("recv daBits")?;
        let dd = got
            .into_iter()
            .next()
            .ok_or_else(|| anyhow!("no daBit deal"))?
            .1;
        (dd.bits, dd.arith)
    };
    ensure!(
        dab_bool.len() == nb && dab_ar.len() == nb,
        "daBit deal shape"
    );
    mark(stage, "dabit_test_deal", t0, b0, party);
    Ok((dab_bool, dab_ar))
}

/// The opening of `e = r XOR daBit` of every dealt bit. The opened bits, or `None` if the opening
/// failed as the cheat expects (`nonbit`, `badpoly`, `badpoint`; printed, the run ends).
async fn five_open_e<L: PartyLevel>(
    run: &Run<'_, L>,
    deal: &FiveDeal,
    dab_bool: &[u8],
    stage: &mut Vec<String>,
) -> Result<Option<Vec<u8>>> {
    let (cli, party) = (run.cli, run.party);
    let (id, me, t, n, k) = (run.id, run.me, run.t, run.n, run.k);
    let (width, r_bits) = (deal.width, &deal.r_bits);
    let cheat = cli.cheat.as_str();
    let nb = k * n * width;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let e_sh: Vec<BitShare> = (0..nb)
        .map(|w| {
            let (j, d, i) = (w / (n * width), (w / width) % n, w % width);
            BitShare {
                x: me,
                value: r_bits[j][d][i].value ^ dab_bool[w],
            }
        })
        .collect();
    let e_res = if id == run.roles.last && cheat == "badpoint" {
        let claimed = run.roles.second_last as u8; // another party's point
        let wire: Vec<WireBit> = e_sh
            .iter()
            .map(|s| WireBit {
                x: claimed,
                value: s.value,
            })
            .collect();
        party.broadcast(300_000, &wire).await?;
        let _: HashMap<u32, Vec<WireBit>> = party.recv_from_all(300_000).await?;
        Err(anyhow!("this party sent a wrong declared point"))
    } else {
        open_bits(party, 300_000, &e_sh, t).await
    };
    mark(stage, "e_open", t0, b0, party);
    match e_res {
        Ok(v) => Ok(Some(v)),
        Err(err) => {
            println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-ABORT stage=e_open reason=[{err:#}] {}", stage.join(" "));
            if ["nonbit", "badpoly", "badpoint"].contains(&cheat) {
                Ok(None)
            } else {
                Err(err)
            }
        }
    }
}

/// The residuals `a_w - sum_i 2^i [r_i]_q` per lane and dealer, opened with the degree check.
/// The opened residuals, or `None` if the opening failed as the cheat expects (`badarith`,
/// `cancelpoly`; printed, the run ends).
#[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
async fn five_residuals<L: PartyLevel>(
    run: &Run<'_, L>,
    deal: &FiveDeal,
    dab_ar: &[u32],
    e: &[u8],
    stage: &mut Vec<String>,
) -> Result<Option<Vec<[u32; N]>>> {
    let (cli, party) = (run.cli, run.party);
    let (id, t, n, k, q) = (run.id, run.t, run.n, run.k, run.q);
    let (width, a_w) = (deal.width, &deal.a_w);
    let cheat = cli.cheat.as_str();
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut resid: Vec<u32> = Vec::with_capacity(k * n);
    for j in 0..k {
        for d in 0..n {
            let mut acc = 0u64;
            for i in 0..width {
                let w = (j * n + d) * width + i;
                let rq = dab_ar[w] as u64 % q;
                let bq = if e[w] == 1 { (1 + q - rq) % q } else { rq };
                acc = (acc + ((bq << i) % q)) % q;
            }
            resid.push(((a_w[j][d] + q - acc) % q) as u32);
        }
    }
    party.broadcast(400_000, &resid).await?;
    let got: HashMap<u32, Vec<u32>> = party.recv_from_all(400_000).await?;
    let npoly = (k * n).div_ceil(N);
    let to_ps = |pid: u32, v: &[u32]| -> Result<PartyShare> {
        ensure!(v.len() == k * n, "residual length from {pid}");
        let mut polys = vec![[0u32; N]; npoly];
        for (w, &x) in v.iter().enumerate() {
            polys[w / N][w % N] = x;
        }
        Ok(PartyShare {
            party_id: pid,
            polys,
        })
    };
    let mut shares = vec![to_ps(id, &resid)?];
    for (&pid, v) in &got {
        shares.push(to_ps(pid, v)?);
    }
    shares.sort_by_key(|s| s.party_id);
    let opened = open_coeffs_checked(&shares, t);
    mark(stage, "residual_open", t0, b0, party);
    match opened {
        Ok(o) => Ok(Some(o)),
        Err(err) => {
            println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-ABORT stage=residual_open reason=[{err:?}] {}", stage.join(" "));
            if ["badarith", "cancelpoly"].contains(&cheat) {
                Ok(None)
            } else {
                Err(anyhow!("{err:?}"))
            }
        }
    }
}

/// The verdict of the link check on the opened residuals: nonzero residuals are printed and
/// must be the cheat's (`link`, `cancel`), and end the run; `--v5width` ends the run after an
/// honest link check. `true` if the run goes on.
fn five_link_verdict<L: PartyLevel>(
    run: &Run<'_, L>,
    width: usize,
    opened: &[[u32; N]],
    stage: &[String],
) -> Result<bool> {
    let cli = run.cli;
    let (id, n, k) = (run.id, run.n, run.k);
    let cheat = cli.cheat.as_str();
    let bad_words: Vec<(usize, usize)> = (0..k * n)
        .filter(|&w| opened[w / N][w % N] != 0)
        .map(|w| (w / n, w % n + 1))
        .collect();
    if !bad_words.is_empty() {
        println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-REJECT nonzero residual (lane, dealer) = {bad_words:?} {}", stage.join(" "));
        let (last, second_last) = (run.roles.last as usize, run.roles.second_last as usize);
        let expect: Vec<(usize, usize)> = match cheat {
            "link" => vec![(0, last)],
            "cancel" => vec![(0, second_last), (0, last)],
            _ => vec![],
        };
        if !expect.is_empty() && bad_words == expect {
            return Ok(false);
        }
        bail!("unexpected residuals {bad_words:?}");
    }
    ensure!(
        ["none", "alias"].contains(&cheat),
        "cheat {cheat} passed the link check"
    );
    if cli.v5width {
        println!(
            "V505 PARTY {id} cheat=none k={k} width=19 LINK-PASS {}",
            stage.join(" ")
        );
        return Ok(false);
    }
    Ok(true)
}

/// Step 4 of `--mask-mode five`: the range check of every dealt Boolean word (lane-major,
/// dealer-minor). `true` if the run goes on; a flagged word is printed and must be the `alias`
/// cheat's (the run ends).
async fn five_range_check<L: PartyLevel>(
    run: &Run<'_, L>,
    r_bits: &[Vec<Vec<BitShare>>],
    stage: &mut Vec<String>,
) -> Result<bool> {
    let (cli, party) = (run.cli, run.party);
    let (id, idx, t, n, k, q) = (run.id, run.idx, run.t, run.n, run.k, run.q);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let words: Vec<Vec<BitShare>> = r_bits.iter().flat_map(|l| l.iter().cloned()).collect();
    let rtri: Vec<Vec<TripleShare>> = (0..words.len())
        .map(|w| {
            deal_triples(
                RANGE_PER_WORD,
                t,
                n,
                &mut ChaCha20Rng::seed_from_u64(0x505_4A6E ^ (cli.seed << 32) ^ w as u64),
            )
            .map(|mut v| v.swap_remove(idx))
        })
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let flags = bit_gt_batch(party, 100_000, &words, &vec![q - 1; words.len()], &rsl, t).await?;
    let flag_open = open_bits(party, 200_000, &flags, t).await?;
    mark(stage, "range", t0, b0, party);
    let flagged: Vec<(usize, usize)> = flag_open
        .iter()
        .enumerate()
        .filter(|(_, &f)| f == 1)
        .map(|(w, _)| (w / n, w % n + 1))
        .collect();
    if !flagged.is_empty() {
        println!(
            "V505 PARTY {id} cheat={} k={k} RANGE-ABORT flagged (lane, dealer) = {flagged:?} {}",
            cli.cheat,
            stage.join(" ")
        );
        if cli.cheat == "alias" && flagged == vec![(0usize, run.roles.last as usize)] {
            return Ok(false);
        }
        bail!("unexpected range flags {flagged:?}");
    }
    ensure!(
        cli.cheat != "alias",
        "alias cheat was not flagged by the range check"
    );
    Ok(true)
}

/// Width of a daBit-direct mask word (`--mask-mode dabit2`).
const DABIT2_WIDTH: usize = 23;
/// Mask rounds after which `--mask-mode dabit2` gives up (a TEST bound, not a protocol cap).
const DABIT2_ROUND_STOP: u64 = 8;

/// What the selection of `--mask-mode dabit2` has chosen so far.
struct Dabit2Selection {
    bits: Vec<Option<Vec<BitShare>>>,
    values: Vec<u64>,
    pending: Vec<usize>,
    raw: usize,
    rejected: usize,
    unused_valid: usize,
}

/// `--mask-mode dabit2` (test variant), step 3': daBit-direct masks: two candidates of 23 TEST
/// daBits per pending coordinate, one batched range stage, first valid candidate by the PUBLIC
/// flags; refill only coordinates where both fail. Rejected and unused candidates are discarded
/// and never reach B'. The round bound is a TEST bound, not a protocol cap. The mask values.
async fn dabit2_masks<L: PartyLevel>(
    run: &Run<'_, L>,
    stage: &mut Vec<String>,
) -> Result<Vec<u64>> {
    let (cli, k) = (run.cli, run.k);
    ensure!(
        !cli.v5width && cli.cheat == "none",
        "dabit2: honest offline run only"
    );
    let width = DABIT2_WIDTH;
    let mut sel = Dabit2Selection {
        bits: vec![None; k],
        values: vec![0; k],
        pending: (0..k).collect(),
        raw: 0,
        rejected: 0,
        unused_valid: 0,
    };
    let mut round = 0u64;
    while !sel.pending.is_empty() {
        ensure!(
            round < DABIT2_ROUND_STOP,
            "dabit2: refill rounds exceeded the TEST bound"
        );
        dabit2_round(run, round, &mut sel, stage).await?;
        round += 1;
    }
    let raw = sel.raw;
    stage.push(format!("dmask_raw_candidates={raw} dmask_rejected={} dmask_unused_valid={} dmask_rounds={round} dmask_dabits={} dmask_range_triples={}", sel.rejected, sel.unused_valid, raw * width, raw * RANGE_PER_WORD));
    if cli.refill_branch_test {
        refill_branch_test(run, round, stage).await?;
    }
    let _selected: Vec<Vec<Vec<BitShare>>> = sel
        .bits
        .into_iter()
        .map(|w| vec![w.expect("selected")])
        .collect();
    Ok(sel.values)
}

/// One mask round of `--mask-mode dabit2`: from round 1 on, a fresh validated refill bank bound
/// to THIS round (bank id = round; never an earlier spare); the candidates' range check; the
/// first valid candidate of each pending coordinate.
async fn dabit2_round<L: PartyLevel>(
    run: &Run<'_, L>,
    round: u64,
    sel: &mut Dabit2Selection,
    stage: &mut Vec<String>,
) -> Result<()> {
    let (cli, party) = (run.cli, run.party);
    let (idx, me, t, q) = (run.idx, run.me, run.t, run.q);
    let width = DABIT2_WIDTH;
    let nc = 2 * sel.pending.len();
    let nb = nc * width;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    if round >= 1 {
        let (gf, da, note) = refill_bank::<L>(
            run.net,
            t,
            idx,
            cli.seed,
            cli.attempt,
            round,
            sel.pending.len(),
            cli.chunk_bytes,
        )
        .await?;
        alloc_add_bank(round as usize, gf, da)?;
        stage.push(format!("refill_bank_r{round}=[{note}]"));
    }
    let (dab_bool, dab_ar) = alloc_dabits_b(round as usize, &format!("dmask_r{round}"), me, nb)?; // VERIFIED daBit bank
    ensure!(
        dab_bool.len() == nb && dab_ar.len() == nb,
        "mask daBit allocation shape"
    );
    mark(
        stage,
        &format!("dmask_dabit_bank_alloc_r{round}"),
        t0,
        b0,
        party,
    );
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let words: Vec<Vec<BitShare>> = (0..nc)
        .map(|c| {
            (0..width)
                .map(|i| BitShare {
                    x: me,
                    value: dab_bool[c * width + i],
                })
                .collect()
        })
        .collect();
    let rtri: Vec<Vec<TripleShare>> = (0..nc)
        .map(|c| {
            alloc_triples_b(
                round as usize,
                &format!("dmask_range_r{round}_c{c}"),
                me,
                RANGE_PER_WORD,
            )
        })
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let base = 7_000_000 + round * 1_000_000;
    let flags = bit_gt_batch(party, base, &words, &vec![q - 1; nc], &rsl, t).await?;
    let fo = open_bits(party, base + 500_000, &flags, t).await?;
    mark(stage, &format!("dmask_range_r{round}"), t0, b0, party);
    sel.raw += nc;
    let mut next = Vec::new();
    for (pi, &j) in sel.pending.iter().enumerate() {
        let (c0, c1) = (2 * pi, 2 * pi + 1);
        sel.rejected += (fo[c0] == 1) as usize + (fo[c1] == 1) as usize;
        if fo[c0] == 0 && fo[c1] == 0 {
            sel.unused_valid += 1;
        }
        let pick = if fo[c0] == 0 {
            Some(c0)
        } else if fo[c1] == 0 {
            Some(c1)
        } else {
            None
        };
        match pick {
            Some(c) => {
                sel.bits[j] = Some(words[c].clone());
                sel.values[j] = (0..width).fold(0u64, |a, i| {
                    (a + ((dab_ar[c * width + i] as u64 % q) << i) % q) % q
                });
            }
            None => next.push(j),
        }
    }
    sel.pending = next;
    Ok(())
}

/// BRANCH TEST (not an occurrence in the honest entry): enter the refill routine directly for
/// ONE pending coordinate in the next unused round `rb`. No public flag is altered; the selected
/// masks are untouched. After the selection, a TEST exposure (outside the protocol) opens both
/// forms of both candidates and checks their link and flags.
async fn refill_branch_test<L: PartyLevel>(
    run: &Run<'_, L>,
    rb: u64,
    stage: &mut Vec<String>,
) -> Result<()> {
    let (cli, party) = (run.cli, run.party);
    let (id, idx, me, t, q) = (run.id, run.idx, run.me, run.t, run.q);
    let width = DABIT2_WIDTH;
    let nc = 2usize;
    let nb = nc * width;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let (gf, da, note) = refill_bank::<L>(
        run.net,
        t,
        idx,
        cli.seed,
        cli.attempt,
        rb,
        1,
        cli.chunk_bytes,
    )
    .await?;
    alloc_add_bank(rb as usize, gf, da)?;
    mark(stage, &format!("branch_refill_bank_r{rb}"), t0, b0, party);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let (dab_bool, dab_ar) = alloc_dabits_b(rb as usize, &format!("dmask_r{rb}"), me, nb)?; // consumed after the bank's VALID
    let words: Vec<Vec<BitShare>> = (0..nc)
        .map(|c| {
            (0..width)
                .map(|i| BitShare {
                    x: me,
                    value: dab_bool[c * width + i],
                })
                .collect()
        })
        .collect();
    let rtri: Vec<Vec<TripleShare>> = (0..nc)
        .map(|c| {
            alloc_triples_b(
                rb as usize,
                &format!("dmask_range_r{rb}_c{c}"),
                me,
                RANGE_PER_WORD,
            )
        })
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let base = 7_000_000 + rb * 1_000_000;
    let flags = bit_gt_batch(party, base, &words, &vec![q - 1; nc], &rsl, t).await?;
    let fo = open_bits(party, base + 500_000, &flags, t).await?;
    let pick = if fo[0] == 0 {
        Some(0)
    } else if fo[1] == 0 {
        Some(1)
    } else {
        None
    };
    mark(
        stage,
        &format!("branch_refill_range_select_r{rb}"),
        t0,
        b0,
        party,
    );
    // reuse/stale checks on the fresh bank (existing allocator rules)
    let reuse_refused = alloc_dabits_b(rb as usize, &format!("dmask_r{rb}"), me, 1).is_err();
    // post-use TEST exposure (outside the protocol): open both forms of both candidates; check linkage and flags
    let flat: Vec<BitShare> = words.iter().flatten().cloned().collect();
    let bits_open = open_bits(party, base + 600_000, &flat, t).await?;
    party.broadcast(base + 700_000, &dab_ar).await?;
    let got: HashMap<u32, Vec<u32>> = party.recv_from_all(base + 700_000).await?;
    let mut linked = true;
    for i in 0..nb {
        let mut pts = vec![(id as u64, dab_ar[i] as u64 % q)];
        for (&pid, v) in &got {
            pts.push((pid as u64, v[i] as u64 % q));
        }
        let v = open_checked(pts, t, q)
            .ok_or_else(|| anyhow!("refill q form not on one polynomial"))?;
        if v != bits_open[i] as u64 {
            linked = false;
        }
    }
    let vals: Vec<u64> = (0..nc)
        .map(|c| {
            (0..width)
                .map(|i| (bits_open[c * width + i] as u64) << i)
                .sum()
        })
        .collect();
    let flags_ok = (0..nc).all(|c| (fo[c] == 1) == (vals[c] > q - 1));
    stage.push(format!("REFILL_BRANCH_TEST round={rb} flags={fo:?} pick={pick:?} linked={linked} flags_ok={flags_ok} reuse_refused={reuse_refused} note=[{note}]"));
    Ok(())
}

/// Step 5: open B' with the degree check (`protocol::masked_opening`).
async fn open_bprime<L: PartyLevel>(
    run: &Run<'_, L>,
    w_sh: &[u64],
    r_ar: &[u64],
    stage: &mut Vec<String>,
) -> Result<Vec<u64>> {
    let (t0, b0) = (Instant::now(), run.party.bytes_sent());
    let bp = masked_opening::open_masked_commitment(
        protocol_ctx::<L>(run.net, run.t)?,
        w_sh,
        r_ar,
        MASKED_OPENING_ROUND,
    )
    .await?;
    mark(stage, "open_bprime", t0, b0, run.party);
    Ok(bp)
}

/// What the `--prefix` fixture compares with FIPS 204: this party's GF(2^8) shares of the bits
/// of `w1`, placeholders for the low bits, pass bits and aggregate of the GF(2^8) test path (zero
/// shares), the opened accept bit, and the fixture's F_q exposure of the low bits and the pass
/// bits.
struct Converted {
    ws: Vec<ShareInt>,
    xs: Vec<ShareInt>,
    passes: Vec<BitShare>,
    agg: BitShare,
    accept: u8,
    q_expose: Option<(Vec<u64>, Vec<u8>, u8)>,
}

impl Converted {
    /// The fixture's view of the library preprocessing's result `prepared`, with the F_q
    /// exposure `q_expose` of the low bits and pass bits.
    fn from_prepared<L: PartyLevel>(
        run: &Run<'_, L>,
        prepared: &Prepared,
        q_expose: Option<(Vec<u64>, Vec<u8>, u8)>,
    ) -> Self {
        let zero = BitShare {
            x: run.me,
            value: 0,
        };
        let share = |value: u8| BitShare { x: run.me, value };
        let ws: Vec<ShareInt> = prepared
            .w1_bits()
            .iter()
            .map(|lane| lane.iter().map(|&bit| share(bit)).collect())
            .collect();
        let k = run.k;
        let low_bits = decompose::low_bits(run.gamma2).expect("the level's gamma2");
        Converted {
            ws,
            xs: vec![vec![zero; low_bits]; k],
            passes: vec![zero; k],
            agg: zero,
            accept: u8::from(prepared.accept()),
            q_expose,
        }
    }
}

/// The error of a test variant at step 6: the GF(2^8) bit-gate conversion of the test masks is
/// not part of this binary; the conversion runs only on the measured path's F_q masks.
const TEST_MASKS_STOP_BEFORE_THE_CONVERSION: &str =
    "the conversion runs only on F_q masks: run with --qmask";

/// `--prefix` only: opens the low bits and the pass bits that `hooks` kept in F_q (TEST exposure
/// after the consumers, [`prefix_q_exposure`]).
pub(super) async fn cleared_exposure<L: PartyLevel>(
    hooks: &PartyHooks<'_, '_, L>,
    accept: bool,
) -> Result<(Vec<u64>, Vec<u8>, u8)> {
    let cleared = hooks.state().cleared.take();
    let (low, pass) = cleared.ok_or_else(|| anyhow!("no decomposition for the prefix fixture"))?;
    prefix_q_exposure(hooks.run, &low, &pass, u64::from(accept)).await
}

/// `--prefix` only: the fixture's view of the library preprocessing's result `prepared` with the
/// F_q exposure `q_expose` ([`Converted::from_prepared`]), compared with FIPS 204 and printed
/// ([`prefix_exposure`]).
#[allow(clippy::too_many_arguments)]
pub(super) async fn prefix_fixture<L: PartyLevel>(
    run: &Run<'_, L>,
    prepared: &Prepared,
    q_expose: Option<(Vec<u64>, Vec<u8>, u8)>,
    measures: &Measures,
    nonce: &Nonce<L>,
    member: &MemberSteps<'_, L, Net<'_>>,
    stage: &mut Vec<String>,
) -> Result<()> {
    let allocator = member.allocator()?;
    let converted = Converted::from_prepared(run, prepared, q_expose);
    prefix_exposure(run, measures, nonce, &converted, allocator, stage).await
}

/// TEST exposure AFTER the consumers (prefix fixture only): `x` and the pass bits opened in F_q.
async fn prefix_q_exposure<L: PartyLevel>(
    run: &Run<'_, L>,
    xq: &[Wire],
    pass: &Wire,
    acc_open: u64,
) -> Result<(Vec<u64>, Vec<u8>, u8)> {
    let k = run.k;
    let lx = xq.len();
    let mut sh: Vec<u32> = vec![];
    for j in 0..k {
        for b in xq.iter() {
            sh.push(b.lane(j) as u32);
        }
        sh.push(pass.lane(j) as u32);
    }
    let o = open_packed(run.party, run.id, run.t, &sh, 1_480_000_000)
        .await?
        .map_err(|e| anyhow!("q test exposure: {e}"))?;
    let xvals: Vec<u64> = (0..k)
        .map(|j| (0..lx).map(|i| o[j * (lx + 1) + i] << i).sum())
        .collect();
    let pvals: Vec<u8> = (0..k).map(|j| o[j * (lx + 1) + lx] as u8).collect();
    Ok((xvals, pvals, acc_open as u8))
}

/// PREFIX/COMPONENT integration only (`--prefix`): no row, no commitment, no signature.
/// Permitted TEST exposure AFTER the consumers: nonce contributions (to recompute FIPS) and the
/// conversion/BCC output shares, compared with FIPS 204 `Decompose` of `A y`; prints the `V589`
/// line.
async fn prefix_exposure<L: PartyLevel>(
    run: &Run<'_, L>,
    measures: &Measures,
    nonce: &Nonce<L>,
    conv: &Converted,
    allocator: &std::sync::Mutex<Allocator>,
    stage: &mut Vec<String>,
) -> Result<()> {
    let a = &nonce.a;
    let my_contrib = nonce
        .my_contrib
        .as_ref()
        .ok_or_else(|| anyhow!("no dealt contribution"))?;
    let (cli, party) = (run.cli, run.party);
    let (id, k) = (run.id, run.k);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut mine_bits: Vec<u8> = vec![];
    for j in 0..k {
        for b in conv.ws[j].iter() {
            mine_bits.push(b.value);
        }
        for b in conv.xs[j].iter() {
            mine_bits.push(b.value);
        }
        mine_bits.push(conv.passes[j].value);
    }
    mine_bits.push(conv.agg.value);
    let rv = (s1_flat::<L>(my_contrib), mine_bits.clone());
    party.broadcast(7_000_000_000_001, &rv).await?;
    let mut rr: HashMap<u32, (Vec<u32>, Vec<u8>)> = party.recv_from_all(7_000_000_000_001).await?;
    rr.insert(id, rv);
    let check = prefix_check(run, a, conv, &rr)?;
    mark(stage, "prefix_test_exposure", t0, b0, party);
    let al = allocator.lock().expect("allocator lock poisoned");
    println!("X_DIAG {}", check.x_diag.join(" "));
    let m = measures;
    println!("V589 PARTY {id} PREFIX k={k} kn={} gate={} seed={} accept_bit={} accept_open={} accept_expected={} w1_vs_fips_mismatches={} x_vs_r_mod_alpha_mismatches={} x_vs_r0_mod_alpha_mismatches={} bcc_pass_mismatches={} alloc=[{}] gen_ms={:.1} gen_bytes={} gen_cpu_s={:.2} gen_peak_MB={:.1} consumer_cpu_s={:.2} consumer_prep_ms={:.1} consumer_prep_bytes={} setup_ms={:.1} {} {} ALLOC_LOG=[{}]",
        cli.kn, cli.gate, cli.seed, conv.accept, check.acc_open, check.acc_expect, check.w1_bad, check.x_mod_alpha_bad, check.x_r0_bad, check.pass_bad, al.summary(), m.gen_ms, m.gen_bytes, m.gen_cpu, m.gen_peak, cpu_s() - m.cpu_after_gen, m.prep_ms, m.prep_bytes, run.setup_ms, m.gen_note, stage.join(" "), al.log().join(" "));
    Ok(())
}

/// The prefix fixture's comparison with FIPS 204.
struct PrefixCheck {
    w1_bad: usize,
    x_mod_alpha_bad: usize,
    x_r0_bad: usize,
    pass_bad: usize,
    acc_expect: u8,
    acc_open: u8,
    x_diag: Vec<String>,
}

/// Recomputes `y` from the revealed contributions `rr` and compares the opened outputs of the
/// conversion with FIPS 204 `Decompose` of `A y`, coordinate by coordinate.
fn prefix_check<L: PartyLevel>(
    run: &Run<'_, L>,
    a: &<L as MlDsaLevel>::AMatrix,
    conv: &Converted,
    rr: &HashMap<u32, (Vec<u32>, Vec<u8>)>,
) -> Result<PrefixCheck> {
    let (n, t, k, q, gamma2, beta, alpha) =
        (run.n, run.t, run.k, run.q, run.gamma2, run.beta, run.alpha);
    let (ws, xs, q_expose) = (&conv.ws, &conv.xs, &conv.q_expose);
    let len = L::L * N;
    let mut y = L::s1_zero();
    for c in 0..len {
        let s: u64 = rr.values().map(|r| r.0[c] as u64).sum::<u64>() % q;
        y.poly_mut(c / N).coeffs[c % N] = s as u32;
    }
    let wy = L::mat_vec_mul(a, &y);
    let open_at = |pos: usize| -> Result<u8> {
        let sh: Vec<BitShare> = (1..=n as u32)
            .map(|p| BitShare {
                x: p as u8,
                value: rr[&p].1[pos],
            })
            .collect();
        talus_mpc::cef_and::bopen_checked(&sh, t).map_err(|e| anyhow!("{e:?}"))
    };
    let (lw, lx) = (ws[0].len(), xs[0].len());
    let (mut w1_bad, mut x_mod_alpha_bad, mut x_r0_bad, mut pass_bad) = (0, 0, 0, 0);
    let mut acc_expect = 1u8;
    let mut x_diag: Vec<String> = vec![];
    for j in 0..k {
        let base = j * (lw + lx + 1);
        let wv: u64 = (0..lw)
            .map(|i| Ok((open_at(base + i)? as u64) << i))
            .sum::<Result<u64>>()?;
        let xv: u64 = if let Some(qx) = q_expose {
            qx.0[j]
        } else {
            (0..lx)
                .map(|i| Ok((open_at(base + lw + i)? as u64) << i))
                .sum::<Result<u64>>()?
        };
        let pv = if let Some(qx) = q_expose {
            qx.1[j]
        } else {
            open_at(base + lw + lx)?
        };
        let (i, c) = run.coords[j];
        let wc = wy.poly(i).coeffs[c] as u64 % q;
        let (w1, r0) = fips(wc, gamma2, q);
        if wv != w1 {
            w1_bad += 1;
        }
        if xv != wc % alpha {
            x_mod_alpha_bad += 1;
        }
        if xv as i64 != r0.rem_euclid(alpha as i64) {
            x_r0_bad += 1;
            x_diag.push(format!("(poly={i},coef={c},r={wc},w1={w1},r0={r0},x={xv},r_mod_alpha={},w1*alpha+r0={},q-1={})", wc % alpha, w1 as i64 * alpha as i64 + r0, q - 1));
        }
        let clear = r0.unsigned_abs() < gamma2 - beta;
        if (pv == 1) != clear {
            pass_bad += 1;
        }
        if !clear {
            acc_expect = 0;
        }
    }
    let acc_open = if let Some(qx) = q_expose {
        qx.2
    } else {
        open_at(k * (lw + lx + 1))?
    };
    Ok(PrefixCheck {
        w1_bad,
        x_mod_alpha_bad,
        x_r0_bad,
        pass_bad,
        acc_expect,
        acc_open,
        x_diag,
    })
}

/// Step 11, TEST-ONLY golden diagnostic, AFTER all exposure (outside protocol timing): reveal
/// contributions, recompute FIPS HighBits(A y) and compare with the Round-1 decoded word.
/// Disabled under the os-model profile.
pub(super) async fn golden_diagnostic<L: PartyLevel>(
    run: &Run<'_, L>,
    nonce: &Nonce<L>,
    round1_w1: Option<&<L as MlDsaLevel>::S2Vec>,
) -> Result<String> {
    if os_randomness() {
        return Ok(String::from("golden=disabled-in-os-model"));
    }
    let (party, id, k, q) = (run.party, run.id, run.k, run.q);
    let my_contrib = nonce
        .my_contrib
        .as_ref()
        .ok_or_else(|| anyhow!("no dealt contribution"))?;
    let mine = Reveal {
        contribution: s1_flat::<L>(my_contrib),
        pooled: s1_flat::<L>(&nonce.pooled),
    };
    party.broadcast(5_000_000_040, &mine).await?;
    let mut rev: HashMap<u32, Reveal> = party.recv_from_all(5_000_000_040).await?;
    rev.insert(id, mine);
    let len = L::L * N;
    let mut y = L::s1_zero();
    for c in 0..len {
        let s: u64 = rev.values().map(|r| r.contribution[c] as u64).sum::<u64>() % q;
        y.poly_mut(c / N).coeffs[c % N] = s as u32;
    }
    let wy = L::mat_vec_mul(&nonce.a, &y);
    let golden = match round1_w1 {
        Some(w1) => {
            let bad = (0..k)
                .filter(|&c| {
                    w1.poly(c / N).coeffs[c % N] as u64
                        != fips(wy.poly(c / N).coeffs[c % N] as u64, run.gamma2, q).0
                })
                .count();
            format!("w1_vs_fips_mismatches={bad}")
        }
        None => "w1_vs_fips=not-decoded".into(),
    };
    Ok(golden)
}

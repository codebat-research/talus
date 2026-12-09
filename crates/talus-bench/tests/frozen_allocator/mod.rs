//! The frozen harness's allocator, its refill rule, its fresh F_q fallback and the main bank's
//! sizing, copied verbatim for the equivalence test.
//!
//! The seven blocks between the `BEGIN`/`END` markers are byte-for-byte copies (line endings
//! aside) of `src/bin/e2e_v651_tags.rs`, taken by line range: the allocator (`BankS` ...
//! `alloc_seal`; block 1), the refill rule (`REFILL_G`, `REFILL_O`, `refill_bank`; 2), the
//! fresh F_q fallback (`QBANK`, `QFRESH`, `q_take`; 3), the head of the sizing in `main`
//! (`qsz`, `q_res_n`; 4), the sizing of the main bank (5), the allocator's construction, its
//! local controls and the `--alloc-cheat` fixtures (6), and the constants `BCC_N`,
//! `RANGE_PER_WORD` (7). The test `frozen_copy_is_verbatim` in `allocator_equivalence.rs` checks
//! that each block still occurs in the frozen file, so this module runs the frozen code and
//! nothing else.
//!
//! What is not copied is replaced by test shims, outside the blocks:
//! * `Party`: the code only passes it on;
//! * `gen::gen_bank` and `gen::q_bank`: they record their arguments and return dealt material of
//!   the requested sizes (the generation itself is compared in `bank_equivalence.rs`);
//! * `q_sizes`: the library's counts (their equivalence is shown by the masks and decomposition
//!   suites);
//! * the wrappers, which bind the variables `main` defines before blocks 4-6 and return what the
//!   test compares.

#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments, clippy::all)]

use std::sync::Mutex;

use anyhow::{anyhow, ensure, Result};
use talus_bench::net_and::TripleShare;
use talus_mpc::boolean::BitShare;

// ---- shims ----

/// The frozen code passes the party on to the bank generation only.
pub struct Party;

/// One call of the bank generation: (GF triples, daBits, first round, chunk bytes, chunk
/// cheat, context, bucket parameters, F_q triples).
pub type GenCall = (usize, usize, u64, usize, String, String, Option<(usize, usize)>, usize);
/// One call of the fresh F_q bank: (triples, first round, context).
pub type QBankCall = (usize, u64, String);

pub static GEN_CALLS: Mutex<Vec<GenCall>> = Mutex::new(Vec::new());
pub static QBANK_CALLS: Mutex<Vec<QBankCall>> = Mutex::new(Vec::new());

pub struct GenOut {
    pub gf: Vec<(u8, u8, u8)>,
    pub da: Vec<(u8, u32)>,
    pub q: Vec<(u32, u32, u32)>,
    pub note: String,
}

pub mod gen {
    use super::*;

    /// Records the call; returns material of the requested sizes.
    #[allow(clippy::too_many_arguments)]
    pub async fn gen_bank(_party: &Party, _me: usize, mgf: usize, mda: usize, round0: u64, chunk: usize, ccheat: &str, cctx: &str, bitp: Option<(usize, usize)>, extra_q: usize) -> Result<GenOut> {
        GEN_CALLS.lock().unwrap().push((mgf, mda, round0, chunk, ccheat.to_string(), cctx.to_string(), bitp, extra_q));
        let gf = (0..mgf).map(|i| (i as u8, 1, 1)).collect();
        let da = (0..mda).map(|i| ((i % 2) as u8, i as u32)).collect();
        let q = (0..extra_q).map(|i| (i as u32, 1, 1)).collect();
        Ok(GenOut { gf, da, q, note: format!("note{round0}") })
    }

    /// Records the call; returns `m` F_q triples numbered from 1 000 000.
    pub async fn q_bank(_party: &Party, _idx: usize, m: usize, round0: u64, cctx: &str) -> Result<(Vec<(u32, u32, u32)>, String)> {
        QBANK_CALLS.lock().unwrap().push((m, round0, cctx.to_string()));
        Ok(((0..m).map(|i| (1_000_000 + i as u32, 2, 2)).collect(), format!("qnote{round0}")))
    }
}

/// The library's counts (range products per mask word, products per lane).
async fn q_sizes(gamma2: u64, beta: u64) -> Result<(usize, usize)> {
    let range = talus_mpc::protocol::masks::range_products_per_word().map_err(|e| anyhow!("{e}"))?;
    let lane = talus_mpc::protocol::clearance::products_per_lane(gamma2, beta).map_err(|e| anyhow!("{e}"))?;
    Ok((range, lane))
}

/// The arguments of `main` that the sizing reads.
pub struct Cli {
    pub qmask: bool,
    pub qres: usize,
    pub kn: usize,
    pub ncheck: String,
    pub alloc_cheat: String,
}

// ---- the frozen code ----

// BEGIN FROZEN BLOCK 1
struct BankS { gf: Vec<(u8, u8, u8)>, da: Vec<(u8, u32)>, cgf: Vec<bool>, cda: Vec<bool>, gf_next: usize, da_next: usize, q: Vec<(u32, u32, u32)>, cq: Vec<bool>, q_next: usize }
impl BankS {
    fn new(gf: Vec<(u8, u8, u8)>, da: Vec<(u8, u32)>) -> Self { let (a, b) = (gf.len(), da.len()); BankS { gf, da, cgf: vec![false; a], cda: vec![false; b], gf_next: 0, da_next: 0, q: vec![], cq: vec![], q_next: 0 } }
    fn with_q(mut self, q: Vec<(u32, u32, u32)>) -> Self { self.cq = vec![false; q.len()]; self.q = q; self }
    fn take_gf(&mut self, i: usize) -> Result<(u8, u8, u8)> { ensure!(i < self.gf.len(), "index {i} outside bank"); ensure!(!self.cgf[i], "allocator: GF index {i} reused"); self.cgf[i] = true; Ok(self.gf[i]) }
}
struct Alloc { me: u8, entry: u64, attempt: u64, banks: Vec<BankS>, phases: std::collections::HashSet<String>, sealed: bool, frozen: bool, log: Vec<String> }
static ALLOC: std::sync::OnceLock<std::sync::Mutex<Alloc>> = std::sync::OnceLock::new();
static CALLER: std::sync::OnceLock<(u64, u64)> = std::sync::OnceLock::new(); // (entry, attempt) as seen by the consumer code
impl Alloc {
    fn key(&self, bank: usize, phase: &str) -> String { format!("{}|{}|b{}|{}", self.entry, self.attempt, bank, phase) }
    fn pre(&self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8) -> Result<String> {
        ensure!(!self.sealed, "allocator: sealed (entry already bound to the ledger); allocation refused");
        ensure!(entry == self.entry && attempt == self.attempt, "allocator: context (entry {entry}, attempt {attempt}) != current ({}, {}): stale attempt or context mismatch refused", self.entry, self.attempt);
        ensure!(point == self.me, "allocator: point {point} != own point {}", self.me);
        ensure!(bank < self.banks.len(), "allocator: bank {bank} absent");
        let k = self.key(bank, phase); ensure!(!self.phases.contains(&k), "allocator: phase {k} already allocated (replay refused)");
        Ok(k)
    }
    fn triples(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<TripleShare>> {
        let k = self.pre(entry, attempt, bank, phase, point)?;
        let b = &mut self.banks[bank];
        ensure!(b.gf_next + count <= b.gf.len(), "allocator: GF shortage in bank {bank} ({} requested, {} left)", count, b.gf.len() - b.gf_next);
        self.phases.insert(k.clone());
        let lo = b.gf_next; b.gf_next += count;
        let mut out = Vec::with_capacity(count);
        for i in lo..lo + count { let (a, bb, c) = b.take_gf(i)?;
            out.push(TripleShare { a: BitShare { x: point, value: a }, b: BitShare { x: point, value: bb }, c: BitShare { x: point, value: c } }); }
        self.log.push(format!("{k}:gf[{lo}..{})", lo + count));
        Ok(out)
    }
    fn dabits(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>)> {
        let k = self.pre(entry, attempt, bank, phase, point)?;
        let b = &mut self.banks[bank];
        ensure!(b.da_next + count <= b.da.len(), "allocator: daBit shortage in bank {bank} ({} requested, {} left)", count, b.da.len() - b.da_next);
        self.phases.insert(k.clone());
        let lo = b.da_next; b.da_next += count;
        let mut bo = Vec::with_capacity(count); let mut ar = Vec::with_capacity(count);
        for i in lo..lo + count { ensure!(!b.cda[i], "allocator: daBit index {i} reused"); b.cda[i] = true; bo.push(b.da[i].0); ar.push(b.da[i].1); }
        self.log.push(format!("{k}:da[{lo}..{})", lo + count));
        Ok((bo, ar))
    }
    fn qtriples(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> {
        let k = self.pre(entry, attempt, bank, phase, point)?;
        let b = &mut self.banks[bank];
        ensure!(b.q_next + count <= b.q.len(), "allocator: F_q triple shortage in bank {bank} ({} requested, {} left)", count, b.q.len() - b.q_next);
        self.phases.insert(k.clone());
        let lo = b.q_next; b.q_next += count;
        let mut out = Vec::with_capacity(count);
        for i in lo..lo + count { ensure!(!b.cq[i], "allocator: F_q triple index {i} reused"); b.cq[i] = true; out.push(b.q[i]); }
        self.log.push(format!("{k}:q[{lo}..{})", lo + count));
        Ok(out)
    }
    fn write(&mut self, bank: usize, i: usize) -> Result<()> { ensure!(!self.frozen, "allocator: late write refused"); self.banks[bank].gf[i].0 ^= 1; Ok(()) }
    fn summary(&self) -> String {
        let bs: Vec<String> = self.banks.iter().enumerate().map(|(i, b)| format!("b{i}:gf={}/{},da={}/{},q={}/{}", b.gf_next, b.gf.len(), b.da_next, b.da.len(), b.q_next, b.q.len())).collect();
        format!("entry={} attempt={} phases={} {}", self.entry, self.attempt, self.phases.len(), bs.join(","))
    }
}
fn caller() -> (u64, u64) { *CALLER.get().expect("caller context") }
fn alloc_triples_b(bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<TripleShare>> { let (e, a) = caller(); ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap().triples(e, a, bank, phase, point, count) }
fn alloc_dabits_b(bank: usize, phase: &str, point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>)> { let (e, a) = caller(); ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap().dabits(e, a, bank, phase, point, count) }
fn alloc_triples(phase: &str, point: u8, count: usize) -> Result<Vec<TripleShare>> { alloc_triples_b(0, phase, point, count) }
fn alloc_qtriples_b(bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> { let (e, a) = caller(); ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap().qtriples(e, a, bank, phase, point, count) }
fn alloc_add_qbank(q: Vec<(u32, u32, u32)>) -> Result<usize> { let mut al = ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap(); ensure!(!al.sealed, "q fallback bank after seal"); al.banks.push(BankS::new(vec![], vec![]).with_q(q)); Ok(al.banks.len() - 1) }
fn alloc_qtriples(phase: &str, point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> { let (e, a) = caller(); ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap().qtriples(e, a, 0, phase, point, count) }
fn alloc_dabits(phase: &str, point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>)> { alloc_dabits_b(0, phase, point, count) }
/// a fresh validated refill bank, bound to its mask round (bank id == round); earlier spares are never reused
fn alloc_add_bank(bank: usize, gf: Vec<(u8, u8, u8)>, da: Vec<(u8, u32)>) -> Result<()> {
    let mut al = ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap();
    ensure!(!al.sealed && bank == al.banks.len(), "refill bank {bank} out of order or after seal"); al.banks.push(BankS::new(gf, da)); Ok(())
}
/// binds the consumed banks to this entry/attempt and seals the allocator BEFORE the ConsumedLedger consumes the entry
fn alloc_seal(entry: u64, attempt: u64) -> Result<String> {
    let mut al = ALLOC.get().ok_or_else(|| anyhow!("no allocator"))?.lock().unwrap();
    ensure!(entry == al.entry && attempt == al.attempt, "seal: entry/attempt mismatch"); al.sealed = true; Ok(al.summary())
}
// END FROZEN BLOCK 1

// BEGIN FROZEN BLOCK 2
/// refill rule: ONE independent bit batch per pending coordinate (M = 46 = 2 candidates x 23 bits, g = 206, O = 69;
/// exact 3 max_k f_M(k) < 2^-216, maximiser k = 7150), each with its own factory instances (2 x 69 GF range triples,
/// 2 x 46 q triples), coins and VALID. Every batch and coin counts as an attempted instance. Bank id = round.
pub const REFILL_G: usize = 206;
pub const REFILL_O: usize = 69;
async fn refill_bank(party: &Party, idx: usize, entry: u64, attempt: u64, round: u64, pending: usize, chunk: usize) -> Result<(Vec<(u8, u8, u8)>, Vec<(u8, u32)>, String)> {
    let (mut gf, mut da, mut notes) = (vec![], vec![], vec![]);
    for j in 0..pending {
        let base = 8_100_000_000_000 + round * 1_000_000_000 + j as u64 * 10_000_000;
        let cctx = format!("entry={entry}|attempt={attempt}|bank=b{round}|role=refill|coord_slot={j}");
        let go = gen::gen_bank(party, idx, 2 * RANGE_PER_WORD, 46, base, chunk, "none", &cctx, Some((REFILL_G, REFILL_O)), 0).await?;
        ensure!(go.gf.len() == 2 * RANGE_PER_WORD && go.da.len() == 46, "refill batch sizes");
        gf.extend(go.gf); da.extend(go.da); notes.push(go.note);
    }
    Ok((gf, da, format!("batches={pending} {}", notes.join(" ; "))))
}
// END FROZEN BLOCK 2

// BEGIN FROZEN BLOCK 3
static QBANK: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static QFRESH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// typed F_q triple slice; on a reserve shortage, a fresh verified bank is generated (lazy fallback, no cap)
async fn q_take(party: &Party, idx: usize, me: u8, phase: &str, count: usize, reserve: bool, notes: &mut Vec<String>) -> Result<Vec<(u32, u32, u32)>> {
    use std::sync::atomic::Ordering::SeqCst;
    if count == 0 { return Ok(vec![]); }
    if !reserve { return alloc_qtriples_b(0, phase, me, count); } // planned phase: main bank, exact sizing
    let b = QBANK.load(SeqCst); // the typed reserve bank, or the latest fresh fallback bank
    match alloc_qtriples_b(b, phase, me, count) {
        Ok(v) => return Ok(v),
        Err(e) if format!("{e}").contains("F_q triple shortage") => {}
        Err(e) => return Err(e),
    }
    let n = QFRESH.fetch_add(1, SeqCst);
    let (e_id, a_id) = caller();
    let m = count + 1024;
    let (qv, note) = gen::q_bank(party, idx, m, 8_300_000_000_000 + n as u64 * 1_000_000_000, &format!("entry={e_id}|attempt={a_id}|bank=qfresh{n}|role=fallback")).await?;
    let bi = alloc_add_qbank(qv)?;
    QBANK.store(bi, SeqCst);
    notes.push(format!("qfallback{n}=[{note},for={phase}]"));
    alloc_qtriples_b(bi, phase, me, count)
}
// END FROZEN BLOCK 3

// BEGIN FROZEN BLOCK 7
const BCC_N: usize = 137;
const RANGE_PER_WORD: usize = 69;
// END FROZEN BLOCK 7

// ---- wrappers ----

/// Blocks 4 and 5: (qsz, q_res_n, n_da, n_gf, n_qx, bitp) for `cli`, `n`, `k`.
pub async fn sizing(cli: &Cli, n: usize, k: usize, gamma2: u64, beta: u64) -> Result<((usize, usize), usize, usize, usize, usize, Option<(usize, usize)>)> {
// BEGIN FROZEN BLOCK 4
    let qsz: (usize, usize) = if cli.qmask { q_sizes(gamma2, beta).await? } else { (0, 0) };
    let q_res_n: usize = if cli.qmask && cli.qres > 0 { 2 * cli.qres + 2 * (2 * 23 * 2 + 2 * qsz.0) } else { 0 };
// END FROZEN BLOCK 4
    let (n_da, n_gf, n_qx, bitp) = {
// BEGIN FROZEN BLOCK 5
        let nw = cli.kn * n;
        let nq_mode = cli.ncheck == "nq";
        let n_da = if nq_mode { 2 * k * 23 } else { nw * 18 + 2 * k * 23 };
        let n_gf = if nq_mode { 0 } else { nw * 54 } + 2 * k * RANGE_PER_WORD + k * (242 + BCC_N) + (k.max(2) - 1);
        let n_qx = if nq_mode { nw * 18 + nw * 16 } else { 0 };
        let bitp = if nq_mode { Some((17usize, 3 * n_da / 2)) } else { None };
        let (n_da, n_gf, n_qx, bitp) = if cli.qmask {
            let nbits = 2 * k * 23;
            (4 * k, 0usize, n_qx + 2 * nbits + 2 * k * qsz.0 + k * qsz.1 + (k.max(2) - 1) + 4 * k + q_res_n, Some((23usize, 3 * (4 * k) / 2)))
        } else { (n_da, n_gf, n_qx, bitp) };
// END FROZEN BLOCK 5
    (n_da, n_gf, n_qx, bitp)
    };
    Ok((qsz, q_res_n, n_da, n_gf, n_qx, bitp))
}

/// The frozen allocator, for the test (its type and methods are private to this module).
pub struct Frozen(Alloc);

impl Frozen {
    /// `Alloc::triples`, as (a, b, c) values; every share is at `point`.
    pub fn gf(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<(u8, u8, u8)>, String> {
        let shares = self.0.triples(entry, attempt, bank, phase, point, count).map_err(|e| e.to_string())?;
        assert!(shares.iter().all(|t| t.a.x == point && t.b.x == point && t.c.x == point));
        Ok(shares.iter().map(|t| (t.a.value, t.b.value, t.c.value)).collect())
    }

    /// `Alloc::dabits`.
    pub fn dabits(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>), String> {
        self.0.dabits(entry, attempt, bank, phase, point, count).map_err(|e| e.to_string())
    }

    /// `Alloc::qtriples`.
    pub fn fq(&mut self, entry: u64, attempt: u64, bank: usize, phase: &str, point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>, String> {
        self.0.qtriples(entry, attempt, bank, phase, point, count).map_err(|e| e.to_string())
    }

    /// `Alloc::summary`.
    pub fn summary(&self) -> String {
        self.0.summary()
    }

    /// The allocation log.
    pub fn log(&self) -> Vec<String> {
        self.0.log.clone()
    }
}

/// Block 6: the allocator built from `go`, the twelve control results, with the fixture of
/// `cli.alloc_cheat` applied.
#[allow(clippy::too_many_arguments)]
pub fn setup(cli: &Cli, go: GenOut, q_res_n: usize, me: u8, entry_id: u64, attempt_id: u64, n_gf: usize, n_qx: usize) -> Result<(Frozen, [bool; 12])> {
// BEGIN FROZEN BLOCK 6
        let mut al = Alloc { me, entry: entry_id, attempt: attempt_id, banks: { let mut qv = go.q; let resv = if cli.qmask { qv.split_off(qv.len() - q_res_n) } else { vec![] }; let mut bs = vec![BankS::new(go.gf, go.da).with_q(qv)]; if cli.qmask { bs.push(BankS::new(vec![], vec![]).with_q(resv)); QBANK.store(1, std::sync::atomic::Ordering::SeqCst); } bs }, phases: Default::default(), sealed: false, frozen: true, log: vec![] };
        // local controls BEFORE any consumer message (no network)
        let c1 = al.triples(entry_id, attempt_id, 0, "ctl_probe", me, 0).is_ok() && al.triples(entry_id, attempt_id, 0, "ctl_probe", me, 0).is_err();
        let c2 = al.triples(entry_id, attempt_id, 0, "ctl_short", me, n_gf + 1).is_err();
        let c3 = al.dabits(entry_id, attempt_id, 0, "ctl_point", me.wrapping_add(1), 1).is_err();
        let c4 = { let mut s = BankS::new(vec![(0, 0, 0)], vec![]); s.take_gf(0).is_ok() && s.take_gf(0).is_err() };
        let c5 = al.write(0, 0).is_err();
        let c6 = al.triples(entry_id, attempt_id.wrapping_sub(1), 0, "ctl_stale", me, 1).is_err();
        let c7 = al.triples(entry_id ^ 1, attempt_id, 0, "ctl_ctx", me, 1).is_err();
        let c8 = al.triples(entry_id, attempt_id, 9, "ctl_bank", me, 1).is_err();
        // F_q triple slice controls (no network): replay, shortage, wrong entry/attempt, wrong point
        let q1 = al.qtriples(entry_id, attempt_id, 0, "ctl_qprobe", me, 0).is_ok() && al.qtriples(entry_id, attempt_id, 0, "ctl_qprobe", me, 0).is_err();
        let q2 = al.qtriples(entry_id, attempt_id, 0, "ctl_qshort", me, n_qx + 1).is_err();
        let q3 = al.qtriples(entry_id ^ 1, attempt_id, 0, "ctl_qctx", me, 1).is_err() && al.qtriples(entry_id, attempt_id.wrapping_sub(1), 0, "ctl_qstale", me, 1).is_err();
        let q4 = al.qtriples(entry_id, attempt_id, 0, "ctl_qpoint", me.wrapping_add(1), 1).is_err();
        match cli.alloc_cheat.as_str() {
            "short" => { let b = &mut al.banks[0]; b.gf.truncate(n_gf - 1); b.cgf.truncate(n_gf - 1); }
            "replay" => { let kk = al.key(0, "dp_range_w0"); al.phases.insert(kk); let kq = al.key(0, "nq_bitness"); al.phases.insert(kq); }
            "qshort" => { let b = &mut al.banks[0]; b.q.truncate(b.q.len().saturating_sub(1)); b.cq.truncate(b.q.len()); }
            "point" => { al.me = (me % 5) + 1; }
            "stale" => { al.attempt = attempt_id + 1; } // the consumer's (entry, attempt) is now stale
            "none" => {}
            o => anyhow::bail!("unknown alloc_cheat {o}"),
        }
// END FROZEN BLOCK 6
    Ok((Frozen(al), [c1, c2, c3, c4, c5, c6, c7, c8, q1, q2, q3, q4]))
}

/// Installs the process's allocator for `(entry, attempt)` with a main bank of `planned` F_q
/// triples and a reserve bank of `reserve` (once per process), as `main` builds it with
/// `--qmask`.
pub fn install(me: u8, entry: u64, attempt: u64, planned: Vec<(u32, u32, u32)>, reserve: Vec<(u32, u32, u32)>) {
    let banks = vec![BankS::new(vec![], vec![]).with_q(planned), BankS::new(vec![], vec![]).with_q(reserve)];
    let al = Alloc { me, entry, attempt, banks, phases: Default::default(), sealed: false, frozen: true, log: vec![] };
    QBANK.store(1, std::sync::atomic::Ordering::SeqCst);
    CALLER.set((entry, attempt)).expect("caller set once");
    ALLOC.set(Mutex::new(al)).map_err(|_| ()).expect("allocator set once");
}

/// Block 3 for one request: the triples or the error text, and the notes.
pub async fn take(me: u8, phase: &str, count: usize, reserve: bool) -> (Result<Vec<(u32, u32, u32)>, String>, Vec<String>) {
    let mut notes = Vec::new();
    let r = q_take(&Party, 0, me, phase, count, reserve, &mut notes).await.map_err(|e| format!("{e:#}"));
    (r, notes)
}

/// Block 1's `alloc_add_bank` on the installed allocator.
pub fn add_bank(bank: usize, gf: Vec<(u8, u8, u8)>, da: Vec<(u8, u32)>) -> Result<(), String> {
    alloc_add_bank(bank, gf, da).map_err(|e| e.to_string())
}

/// Block 1's `alloc_seal` on the installed allocator.
pub fn seal(entry: u64, attempt: u64) -> Result<String, String> {
    alloc_seal(entry, attempt).map_err(|e| e.to_string())
}

/// Block 1's `alloc_triples` on the installed allocator, as values.
pub fn gf(phase: &str, point: u8, count: usize) -> Result<Vec<(u8, u8, u8)>, String> {
    let shares = alloc_triples(phase, point, count).map_err(|e| e.to_string())?;
    Ok(shares.iter().map(|t| (t.a.value, t.b.value, t.c.value)).collect())
}

/// The installed allocator's summary and log.
pub fn installed() -> (String, Vec<String>) {
    let al = ALLOC.get().expect("installed").lock().unwrap();
    (al.summary(), al.log.clone())
}

/// Block 2.
pub async fn refill(entry: u64, attempt: u64, round: u64, pending: usize, chunk: usize) -> Result<(Vec<(u8, u8, u8)>, Vec<(u8, u32)>, String)> {
    refill_bank(&Party, 0, entry, attempt, round, pending, chunk).await
}

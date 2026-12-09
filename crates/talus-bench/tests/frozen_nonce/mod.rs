//! The frozen harness's nonce dealing and range check, copied verbatim for the equivalence
//! test.
//!
//! The five blocks between the `BEGIN`/`END` markers are byte-for-byte copies (line endings
//! aside) of `src/bin/e2e_v651_tags.rs`: the helpers `shamir` ... `Detect` (block 1),
//! `open_packed` (block 2), `beaver_q` (block 3), `nonce_check_nq` (block 4) and the nonce
//! part of `main`, steps 1 and 1b up to the range check (block 5). The test
//! `frozen_copy_is_verbatim` in `nonce_equivalence.rs` checks that each block still occurs in
//! the frozen file, so this module runs the frozen code and nothing else.
//!
//! What is not copied is replaced by test shims, outside the blocks:
//! * `Party` ([`shim::Party`]): the mesh methods the code calls (`send_to`, `recv_round`,
//!   `broadcast`, `recv_from_all`, `bytes_sent`) over an in-process endpoint, with bincode 1
//!   payloads as on the mesh, and a record of every payload sent;
//! * `e4_os()` and `e4_rng_or()`: the deterministic test profile (the archived seeds);
//! * `alloc_qtriples`: the allocator, here a per-thread pool of trusted-dealer triples that
//!   records the phases asked for;
//! * `Cli` and the wrapper [`frozen_nonce`], which binds the variables `main` defines before
//!   block 5 and calls `nonce_check_nq` as `main` does for `--ncheck nq`.

#![allow(dead_code, unused_imports, unused_variables, unused_mut, clippy::all)]

pub mod shim;

use std::cell::RefCell;
use std::collections::HashMap;
use std::time::Instant;

use anyhow::{anyhow, ensure, Context, Result};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};

pub use shim::Party;

/// Test shim: the deterministic test profile.
fn e4_os() -> bool {
    false
}

/// Test shim: the private stream of the deterministic test profile.
fn e4_rng_or(test_seed: u64) -> ChaCha20Rng {
    ChaCha20Rng::seed_from_u64(test_seed)
}

thread_local! {
    /// Test shim: this thread's (party's) F_q triples and the phases asked for.
    static POOL: RefCell<(Vec<(u32, u32, u32)>, Vec<(String, usize)>)> = RefCell::new((Vec::new(), Vec::new()));
}

/// Test shim: hand this thread's party `triples` for its next run.
pub fn set_triples(triples: Vec<(u32, u32, u32)>) {
    POOL.with(|p| *p.borrow_mut() = (triples, Vec::new()));
}

/// Test shim: the phases asked for (name, count), in order.
pub fn phases() -> Vec<(String, usize)> {
    POOL.with(|p| p.borrow().1.clone())
}

/// Test shim for the allocator: the next `count` triples of this thread's pool.
fn alloc_qtriples(phase: &str, _point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> {
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        ensure!(count <= p.0.len(), "allocator: F_q triple shortage ({count} requested, {} left)", p.0.len());
        p.1.push((phase.to_string(), count));
        Ok(p.0.drain(..count).collect())
    })
}

/// Test shim: the command-line fields the nonce step reads.
pub struct Cli {
    pub ncheck: String,
    pub cheat: String,
    pub kn: usize,
    pub seed: u64,
}

/// What the frozen nonce step produced at one party.
pub struct FrozenOut {
    /// This party's share of the pooled nonce (coefficient order).
    pub pooled: Vec<u32>,
    /// This party's contribution as dealt.
    pub contribution: Vec<u32>,
    /// The stage marks (`name_ms=.. name_bytes=..`).
    pub stage: Vec<String>,
    /// The range check's detection (`None`: accepted).
    pub outcome: Detect,
}

/// Steps 1 and 1b of the frozen `main` at party `party.my_id()` of a committee of `n` with
/// threshold `t`, then `nonce_check_nq` (the `--ncheck nq` branch).
pub async fn frozen_nonce(party: &Party, cli: &Cli, n: usize, t: usize) -> Result<FrozenOut> {
    let id = party.my_id();
    let idx = (id - 1) as usize;
    let me = id as u8;
    let q = Q as u64;
    let all: Vec<u32> = (1..=n as u32).collect();
    let peers: Vec<u32> = all.iter().copied().filter(|&j| j != id).collect();
    let mut stage: Vec<String> = Vec::new();
// BEGIN FROZEN BLOCK 5
    // 1. nonce: each member deals its own contribution to all of C (law of deal_own_contribution).
    ensure!(["masked", "dp", "nq"].contains(&cli.ncheck.as_str()), "--ncheck must be one of: nq (required by --profile os-model), masked, dp (test variants)");
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let cheat = cli.cheat.as_str();
    let bnd = (MlDsa65::GAMMA1 / n as u32) as u64;
    let len = MlDsa65::L * N;
    ensure!(cli.kn >= 2 && cli.kn <= len, "kn out of range");
    let lanes_n: Vec<usize> = (0..cli.kn).map(|j| (j * 61 + 7) % len).collect();
    let mut rng = e4_rng_or(0x505_0000 ^ (cli.seed << 20) ^ id as u64);
    let cen = |v: i64| -> u64 { ((v % q as i64 + q as i64) % q as i64) as u64 };
    let bi = bnd as i64;
    let mut my_vals: Vec<u64> = (0..len).map(|_| cen(rng.gen_range(0..2 * bnd) as i64 - (bi - 1))).collect();
    if id == 5 && !e4_os() {
        my_vals[lanes_n[0]] = cen(-bi + 1);
        my_vals[lanes_n[1]] = cen(bi);
    }
    if id == 4 && !e4_os() {
        my_vals[lanes_n[0]] = cen(bi);
        my_vals[lanes_n[1]] = cen(-bi + 1);
    }
    match (id, cheat) {
        (5, "n_lo") => my_vals[lanes_n[0]] = cen(-bi),
        (5, "n_hi") => my_vals[lanes_n[0]] = cen(bi + 1),
        (5, "n_wrap") => {
            my_vals[lanes_n[0]] = (q + 1) / 2;
            my_vals[lanes_n[1]] = q - 1;
        }
        (4, "n_cancel") => my_vals[lanes_n[0]] = cen(bi + 1000),
        (5, "n_cancel") => my_vals[lanes_n[0]] = cen(-bi - 999),
        _ => {}
    }
    let mut nsh: Vec<Vec<u64>> = my_vals.iter().map(|&v| shamir(v, t, n, q, &mut rng)).collect(); // [coef][party]
    if id == 5 && cheat == "n_badshare" {
        nsh[lanes_n[0]][0] = (nsh[lanes_n[0]][0] + 1) % q; // party 1's share off the polynomial
    }
    if cheat == "n_cancelpoly" && (id == 4 || id == 5) {
        let c = lanes_n[0];
        for p in 0..n {
            let x = (p + 1) as u64;
            let e = 777 * x % q * x % q * x % q;
            nsh[c][p] = if id == 4 { (nsh[c][p] + e) % q } else { (nsh[c][p] + q - e) % q };
        }
    }
    for &j in &peers {
        party.send_to(10, j, &(0..len).map(|c| nsh[c][(j - 1) as usize] as u32).collect::<Vec<u32>>()).await?;
    }
    let mut gin: HashMap<u32, Vec<u32>> = party.recv_round(10, &peers).await.context("recv nonce shares")?;
    gin.insert(id, (0..len).map(|c| nsh[c][idx] as u32).collect());
    ensure!(gin.values().all(|v| v.len() == len), "nonce share length");
    let mut pooled = MlDsa65::s1_zero();
    for c in 0..len {
        let s: u64 = (1..=n as u32).map(|d| gin[&d][c] as u64).sum::<u64>() % q;
        pooled.poly_mut(c / N).coeffs[c % N] = s as u32;
    }
    let mut my_contrib = MlDsa65::s1_zero();
    for c in 0..len {
        my_contrib.poly_mut(c / N).coeffs[c % N] = my_vals[c] as u32;
    }
    mark(&mut stage, "nonce_deal", t0, b0, &party);

    // 1b. per-dealer nonce input check on kn coefficient lanes, BEFORE any use of the nonce
    let gsh: Vec<u64> = (0..cli.kn * n).map(|w| gin[&((w % n + 1) as u32)][lanes_n[w / n]] as u64 % q).collect();
    let my_lane_vals: Vec<u64> = lanes_n.iter().map(|&c| my_vals[c]).collect();
    let tn = Instant::now();
    let bn = party.bytes_sent();
// END FROZEN BLOCK 5
    let outcome = nonce_check_nq(&party, id, me, t, n, q, bnd, &peers, &gsh, &my_lane_vals, cli.kn, cli.seed, cheat, &mut stage).await?;
    Ok(FrozenOut { pooled: s1_flat(&pooled), contribution: s1_flat(&my_contrib), stage, outcome })
}

// BEGIN FROZEN BLOCK 1
fn shamir(v: u64, t: usize, n: usize, q: u64, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let poly: Vec<u64> = std::iter::once(v % q).chain((1..t).map(|_| rng.gen_range(0..q))).collect();
    (1..=n as u64).map(|x| poly.iter().rev().fold(0u64, |acc, &a| (acc * x + a) % q)).collect()
}
fn s1_flat(y: &<MlDsa65 as MlDsaLevel>::S1Vec) -> Vec<u32> {
    (0..MlDsa65::L).flat_map(|l| y.poly(l).coeffs.to_vec()).collect()
}
fn mark(stage: &mut Vec<String>, name: &str, t0: Instant, b0: u64, party: &Party) {
    stage.push(format!("{name}_ms={:.1} {name}_bytes={}", t0.elapsed().as_secs_f64() * 1e3, party.bytes_sent() - b0));
}
async fn barrier(party: &Party, round: u64) -> Result<()> {
    party.broadcast(round, &0u8).await?;
    let _: HashMap<u32, u8> = party.recv_from_all(round).await?;
    Ok(())
}

/// Outcome of a check: None = accepted; Some((kind, detail)) = rejected or aborted (detected).
type Detect = Option<(String, String)>;
// END FROZEN BLOCK 1

// BEGIN FROZEN BLOCK 2
/// Checked arithmetic opening of a vector of F_q shares with the existing dkg::open_coeffs_checked
/// (packed into polynomials; padding positions are zero at every party). Inner Err = detected.
async fn open_packed(party: &Party, id: u32, t: usize, mine: &[u32], round: u64) -> Result<std::result::Result<Vec<u64>, String>> {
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
        Ok(PartyShare { party_id: pid, polys })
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
// END FROZEN BLOCK 2

// BEGIN FROZEN BLOCK 3
/// one batch of F_q Beaver products x*y with allocated VERIFIED F_q triples; d and e opened by ONE checked
/// degree opening (open_packed). Inner Err = detected inconsistency.
async fn beaver_q(party: &Party, id: u32, t: usize, q: u64, xs: &[u64], ys: &[u64], tri: &[(u32, u32, u32)], round: u64) -> Result<std::result::Result<Vec<u64>, String>> {
    let m = xs.len();
    ensure!(ys.len() == m && tri.len() == m, "beaver_q: shape");
    let mut de: Vec<u32> = Vec::with_capacity(2 * m);
    for j in 0..m { de.push(((xs[j] + q - tri[j].0 as u64) % q) as u32); }
    for j in 0..m { de.push(((ys[j] + q - tri[j].1 as u64) % q) as u32); }
    let o = match open_packed(party, id, t, &de, round).await? { Ok(o) => o, Err(e) => return Ok(Err(e)) };
    Ok(Ok((0..m).map(|j| {
        let (a, b, c) = (tri[j].0 as u64, tri[j].1 as u64, tri[j].2 as u64);
        let (d, e) = (o[j] % q, o[m + j] % q);
        (c + e * a % q + d * b % q + d * e % q) % q
    }).collect()))
}
// END FROZEN BLOCK 3

// BEGIN FROZEN BLOCK 4
/// native-F_q nonce input check. Order: deal -> bitness (d,e) -> ALL residuals
/// b^2 - b and D opened exactly -> reject non-bits / nonzero D -> 16-product prefix comparator -> flag opened.
#[allow(clippy::too_many_arguments)]
async fn nonce_check_nq(
    party: &Party,
    id: u32,
    me: u8,
    t: usize,
    n: usize,
    q: u64,
    bnd: u64,
    peers: &[u32],
    gsh: &[u64],
    my_lane_vals: &[u64],
    kn: usize,
    seed: u64,
    cheat: &str,
    stage: &mut Vec<String>,
) -> Result<Detect> {
    let idx = (id - 1) as usize;
    let nw = kn * n;
    let width = 18usize;
    let nb = nw * width;
    let c_pub = 2 * bnd - 1;
    let cb: Vec<u64> = (0..width).map(|i| (c_pub >> i) & 1).collect();
    ensure!(cb[0] == 1 && c_pub < (1 << width), "comparator constant shape");
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    // fresh, independent coefficient stream for the bit sharings (not the nonce stream)
    let mut srng = e4_rng_or(0x616_B170 ^ (seed << 24) ^ ((id as u64) << 8));
    let mut sig: Vec<u64> = my_lane_vals.iter().map(|&g| ((g + bnd - 1) % q) & ((1 << width) - 1)).collect();
    if id == 5 && cheat == "n_maskmis" {
        sig[0] ^= 1; // dealt bit word differs from the dealt nonce
    }
    let mut bv: Vec<Vec<u64>> = sig.iter().map(|&s| (0..width).map(|i| (s >> i) & 1).collect()).collect();
    if id == 5 && cheat == "n_qbit2" {
        // lane 1 (sigma = 2b-1): bits 3,4 = (0,1) -> (2,0); the weighted sum (and so D) is unchanged
        ensure!(bv[1][3] == 0 && bv[1][4] == 1, "n_qbit2 fixture pattern");
        bv[1][3] = 2; bv[1][4] = 0;
    }
    if id == 5 && cheat == "n_qbitm1" {
        // lane 1: bits 0,1 = (1,0) -> (q-1, 1); weighted sum unchanged mod q
        ensure!(bv[1][0] == 1 && bv[1][1] == 0, "n_qbitm1 fixture pattern");
        bv[1][0] = q - 1; bv[1][1] = 1;
    }
    let own: Vec<Vec<u64>> = bv.iter().flat_map(|w| w.iter().map(|&v| shamir(v, t, n, q, &mut srng)).collect::<Vec<_>>()).collect(); // [own bit][party]
    for &j in peers {
        party.send_to(11, j, &own.iter().map(|s| s[(j - 1) as usize] as u32).collect::<Vec<u32>>()).await?;
    }
    let mut deals: HashMap<u32, Vec<u32>> = party.recv_round(11, peers).await.context("recv F_q sigma bits")?;
    deals.insert(id, own.iter().map(|s| s[idx] as u32).collect());
    let mut bsh: Vec<u64> = vec![0; nb];
    for w in 0..nw {
        let (j, d) = (w / n, (w % n + 1) as u32);
        let dl = deals.get(&d).ok_or_else(|| anyhow!("missing F_q sigma bits from {d}"))?;
        ensure!(dl.len() == width * kn, "F_q sigma bits from {d}: shape");
        for i in 0..width {
            let v = dl[j * width + i] as u64;
            ensure!(v < q, "F_q sigma bit share from {d}: not canonical");
            bsh[w * width + i] = v;
        }
    }
    mark(stage, "nq_bits_deal", t0, b0, party);
    // bitness products: ALL inputs fixed above; triples allocated once before emission
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let tb = alloc_qtriples("nq_bitness", me, nb)?;
    let sq = match beaver_q(party, id, t, q, &bsh, &bsh, &tb, 800_000).await? {
        Ok(v) => v,
        Err(e) => { mark(stage, "nq_bitness_de_open", t0, b0, party); return Ok(Some(("ABORT".into(), format!("stage=nq_bitness_de_open reason=[{e}]")))); }
    };
    mark(stage, "nq_bitness_de_open", t0, b0, party);
    // exact openings of every residual b^2 - b and every link residual D, one checked opening (one send group)
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut res: Vec<u32> = (0..nb).map(|x| ((sq[x] + q - bsh[x]) % q) as u32).collect();
    for w in 0..nw {
        let shifted = (gsh[w] + bnd - 1) % q;
        let mut acc = 0u64;
        for i in 0..width { acc = (acc + (bsh[w * width + i] << i) % q) % q; }
        res.push(((shifted + q - acc) % q) as u32);
    }
    let opened = match open_packed(party, id, t, &res, 800_001).await? {
        Ok(o) => o,
        Err(e) => { mark(stage, "nq_resid_open", t0, b0, party); return Ok(Some(("ABORT".into(), format!("stage=nq_resid_open reason=[{e}]")))); }
    };
    mark(stage, "nq_resid_open", t0, b0, party);
    let nonbit: Vec<usize> = (0..nw).filter(|&w| (0..width).any(|i| opened[w * width + i] != 0)).collect();
    if !nonbit.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=nq_bitness nonbit_words={nonbit:?}"))));
    }
    let bad: Vec<usize> = (0..nw).filter(|&w| opened[nb + w] != 0).collect();
    if !bad.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=nq_link nonzero_residual_words={bad:?}"))));
    }
    // range flag [sigma > c] on CHECKED 0/1 inputs: eq_j linear; P_i = prod_{j>i} eq_j; flag = sum_{c_i=0} (P_i - P_{i-1})
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let eq = |w: usize, j: usize| -> u64 { let b = bsh[w * width + j]; if cb[j] == 1 { b } else { (1 + q - b) % q } };
    let mut pfx: Vec<Vec<u64>> = vec![vec![0; nw]; width]; // pfx[i][w] = P_i
    for w in 0..nw { pfx[width - 2][w] = eq(w, width - 1); }
    let mut nprod = 0usize;
    for i in (0..width - 2).rev() {
        let tr = alloc_qtriples(&format!("nq_cmp_p{i}"), me, nw)?;
        let xs: Vec<u64> = pfx[i + 1].clone();
        let ys: Vec<u64> = (0..nw).map(|w| eq(w, i + 1)).collect();
        pfx[i] = match beaver_q(party, id, t, q, &xs, &ys, &tr, 800_010 + (width - 2 - i) as u64).await? {
            Ok(v) => v,
            Err(e) => { mark(stage, "nq_range", t0, b0, party); return Ok(Some(("ABORT".into(), format!("stage=nq_range_p{i} reason=[{e}]")))); }
        };
        nprod += 1;
    }
    let flags: Vec<u32> = (0..nw).map(|w| {
        let mut f = 0u64;
        for i in 1..width { if cb[i] == 0 { f = (f + pfx[i][w] + q - pfx[i - 1][w]) % q; } }
        f as u32
    }).collect();
    let fo = match open_packed(party, id, t, &flags, 800_040).await? {
        Ok(o) => o,
        Err(e) => { mark(stage, "nq_range", t0, b0, party); return Ok(Some(("ABORT".into(), format!("stage=nq_flag_open reason=[{e}]")))); }
    };
    mark(stage, &format!("nq_range[products_per_word={nprod}]"), t0, b0, party);
    ensure!(fo.iter().all(|&f| f <= 1), "comparator output not Boolean on checked bits");
    let fl: Vec<(usize, usize)> = (0..nw).filter(|&w| fo[w] == 1).map(|w| (w / n, w % n + 1)).collect();
    if !fl.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=nq_range flagged={fl:?}"))));
    }
    Ok(None)
}
// END FROZEN BLOCK 4

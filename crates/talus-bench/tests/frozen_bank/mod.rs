//! The frozen harness's bank generation, copied verbatim for the equivalence test.
//!
//! The three blocks between the `BEGIN`/`END` markers are byte-for-byte copies (line endings
//! aside) of `src/bin/e2e_v651_tags.rs`: the generator `mod gen` (fields, dealing, king
//! multiplication, coins, the triple factory, the chunked flight, `q_bank` and `gen_bank`) in two
//! blocks, and the profile helpers of the os-model encoding (`e4_shake` ... `E4Manifest`). The
//! test `frozen_copy_is_verbatim` in `bank_equivalence.rs` checks that each block still occurs in
//! the frozen file, so this module runs the frozen code and nothing else.
//!
//! Block 3 is in `helpers.rs`, which the test includes at its crate root (the generator calls
//! those helpers as `crate::...`). What is not copied is replaced by test shims, outside the
//! blocks:
//! * `Party` ([`shim::Party`]): the four mesh methods the generator calls (`send_to`,
//!   `recv_from_all`, `flight_group`, `bytes_sent`, `my_id`) over an in-process endpoint, with
//!   bincode 1 payloads as on the mesh, and a record of every payload sent;
//! * the bit-check switch `bitcheck()`, which the frozen file reads from a process-wide
//!   `OnceLock` set from the command line: here a lock the test sets per run;
//! * `e4_os()` and `e4_rng_or()`: the profile switch, set per run, and the private random stream,
//!   which is always the archived deterministic seed (in both encodings), so that the frozen code
//!   and the library draw the same values;
//! * the constants `NP`, `TD`, `KC` and the tables of `v584/consts.rs` (included from the frozen
//!   tree).

#![allow(dead_code, unused_imports, clippy::all, static_mut_refs, unused_unsafe)]

pub mod shim;


/// Test shim: the bit-check mode and test fault of the next run (the frozen file reads them
/// from a `OnceLock` set from the command line).
pub static BITCHECK_MODE: std::sync::Mutex<(String, String)> = std::sync::Mutex::new((String::new(), String::new()));

#[allow(non_snake_case)]
pub mod gen {
use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};
use anyhow::{anyhow, ensure, Result};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha3::{Digest, Sha3_256};
use serde::{Deserialize, Serialize};
use super::shim::Party;
use talus_core::params::Q;
use talus_core::ring::{mod_add, mod_mul, mod_sub};
include!("../../src/bin/v584/consts.rs");
const NP: usize = 5;
const TD: usize = 2;
const KC: usize = 3;
// BEGIN FROZEN BLOCK 1
pub trait Fld: Copy + PartialEq + std::fmt::Debug {
    fn zero() -> Self; fn one() -> Self;
    fn add(self, o: Self) -> Self; fn sub(self, o: Self) -> Self; fn mul(self, o: Self) -> Self;
    fn c(i: u64) -> Self; fn rnd(r: &mut ChaCha20Rng) -> Self; fn ebytes() -> usize;
    fn ser(&self) -> Vec<u8>; fn de(b: &[u8]) -> Result<Self>;
    fn pw(self, mut e: u128) -> Self { let mut r = Self::one(); let mut x = self; while e > 0 { if e & 1 == 1 { r = r.mul(x); } x = x.mul(x); e >>= 1; } r }
    fn inv_public(self) -> Self;
}
#[derive(Copy, Clone, PartialEq, Debug)] pub struct G8(u8);
fn gmul(mut a: u8, mut b: u8) -> u8 { let mut p = 0u8; for _ in 0..8 { p ^= a & 0u8.wrapping_sub(b & 1); let hi = 0u8.wrapping_sub(a >> 7); a = (a << 1) ^ (0x1b & hi); b >>= 1; } p }
impl Fld for G8 {
    fn zero() -> Self { G8(0) } fn one() -> Self { G8(1) }
    fn add(self, o: Self) -> Self { G8(self.0 ^ o.0) } fn sub(self, o: Self) -> Self { G8(self.0 ^ o.0) } fn mul(self, o: Self) -> Self { G8(gmul(self.0, o.0)) }
    fn c(i: u64) -> Self { G8(i as u8) } fn rnd(r: &mut ChaCha20Rng) -> Self { G8(r.gen()) } fn ebytes() -> usize { 1 }
    fn ser(&self) -> Vec<u8> { vec![self.0] } fn de(b: &[u8]) -> Result<Self> { ensure!(b.len() == 1, "len"); Ok(G8(b[0])) }
    fn inv_public(self) -> Self { self.pw(254) }
}
#[derive(Copy, Clone, PartialEq, Debug)] pub struct Fq(u32);
impl Fld for Fq {
    fn zero() -> Self { Fq(0) } fn one() -> Self { Fq(1) }
    fn add(self, o: Self) -> Self { Fq(mod_add(self.0, o.0)) } fn sub(self, o: Self) -> Self { Fq(mod_sub(self.0, o.0)) } fn mul(self, o: Self) -> Self { Fq(mod_mul(self.0, o.0)) }
    fn c(i: u64) -> Self { Fq((i % Q as u64) as u32) } fn rnd(r: &mut ChaCha20Rng) -> Self { Fq(r.gen_range(0..Q)) } fn ebytes() -> usize { 4 }
    fn ser(&self) -> Vec<u8> { self.0.to_le_bytes().to_vec() }
    fn de(b: &[u8]) -> Result<Self> { ensure!(b.len() == 4, "len"); let v = u32::from_le_bytes(b.try_into()?); ensure!(v < Q, "noncanonical"); Ok(Fq(v)) }
    fn inv_public(self) -> Self { self.pw((Q - 2) as u128) }
}
#[derive(Copy, Clone, PartialEq, Debug)] pub struct Kq([u32; 11]);
impl Fld for Kq {
    fn zero() -> Self { Kq([0; 11]) } fn one() -> Self { let mut o = [0; 11]; o[0] = 1; Kq(o) }
    fn add(self, o: Self) -> Self { let mut c = [0; 11]; for i in 0..11 { c[i] = mod_add(self.0[i], o.0[i]); } Kq(c) }
    fn sub(self, o: Self) -> Self { let mut c = [0; 11]; for i in 0..11 { c[i] = mod_sub(self.0[i], o.0[i]); } Kq(c) }
    fn mul(self, o: Self) -> Self { let mut d = [0u32; 21]; for i in 0..11 { for j in 0..11 { d[i + j] = mod_add(d[i + j], mod_mul(self.0[i], o.0[j])); } }
        let mut c = [0u32; 11]; for i in 0..11 { let hi = if i + 11 < 21 { d[i + 11] } else { 0 }; c[i] = mod_add(d[i], mod_mul(2, hi)); } Kq(c) }
    fn c(i: u64) -> Self { let mut o = [0; 11]; o[0] = (i % Q as u64) as u32; Kq(o) }
    fn rnd(r: &mut ChaCha20Rng) -> Self { let mut o = [0; 11]; for x in o.iter_mut() { *x = r.gen_range(0..Q); } Kq(o) } fn ebytes() -> usize { 44 }
    fn ser(&self) -> Vec<u8> { self.0.iter().flat_map(|v| v.to_le_bytes()).collect() }
    fn de(b: &[u8]) -> Result<Self> { ensure!(b.len() == 44, "len"); let mut a = [0u32; 11]; for i in 0..11 { let v = u32::from_le_bytes(b[4 * i..4 * i + 4].try_into()?); ensure!(v < Q, "noncanonical"); a[i] = v; } Ok(Kq(a)) }
    fn inv_public(self) -> Self { let mut e = [0u64; 5]; e[0] = 1; for _ in 0..11 { let mut carry: u128 = 0; for l in e.iter_mut() { let v = (*l as u128) * (Q as u128) + carry; *l = v as u64; carry = v >> 64; } }
        let mut borrow = 2u64; for l in e.iter_mut() { let (v, o) = l.overflowing_sub(borrow); *l = v; borrow = o as u64; }
        let mut r = Self::one(); let mut x = self; for l in e.iter() { for bit in 0..64 { if (l >> bit) & 1 == 1 { r = r.mul(x); } x = x.mul(x); } } r }
}
#[derive(Copy, Clone, PartialEq, Debug)] pub struct Kp([u64; 4]);
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
unsafe fn clmul_hw(a: u64, b: u64) -> (u64, u64) { use std::arch::x86_64::*; let r = _mm_clmulepi64_si128(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64), 0x00); (_mm_cvtsi128_si64(r) as u64, _mm_cvtsi128_si64(_mm_unpackhi_epi64(r, r)) as u64) }
// Non-x86_64 targets have no PCLMULQDQ; `HW` stays false there, and this keeps `m256` compiling.
#[cfg(not(target_arch = "x86_64"))]
unsafe fn clmul_hw(a: u64, b: u64) -> (u64, u64) { clmul_soft(a, b) }
fn clmul_soft(a: u64, b: u64) -> (u64, u64) { let (mut lo, mut hi) = (0u64, 0u64); for i in 0..64 { let m = 0u64.wrapping_sub((b >> i) & 1); lo ^= (a << i) & m; hi ^= if i == 0 { 0 } else { (a >> (64 - i)) & m }; } (lo, hi) }
static mut HW: bool = false;
fn m256(a: &[u64; 4], b: &[u64; 4]) -> [u64; 8] { let mut r = [0u64; 8]; for i in 0..4 { for j in 0..4 { let (lo, hi) = unsafe { if HW { clmul_hw(a[i], b[j]) } else { clmul_soft(a[i], b[j]) } }; r[i + j] ^= lo; r[i + j + 1] ^= hi; } } r }
fn shr240(c: &[u64; 8]) -> [u64; 4] { let mut o = [0u64; 4]; for i in 0..4 { o[i] = (c[3 + i] >> 48) | (c[4 + i] << 16); } o }
fn conv(v: &[u64; 4], m: &[[u64; 4]; 240]) -> [u64; 4] { let mut o = [0u64; 4]; for j in 0..240 { let p = ((v[0] & m[j][0]).count_ones() ^ (v[1] & m[j][1]).count_ones() ^ (v[2] & m[j][2]).count_ones() ^ (v[3] & m[j][3]).count_ones()) as u64 & 1; o[j / 64] |= p << (j % 64); } o }
static mut EMB8: [[u64; 4]; 8] = [[0; 4]; 8];
fn emb_byte(b: u8) -> Kp { let mut o = [0u64; 4]; for bit in 0..8 { let m = 0u64.wrapping_sub(((b >> bit) & 1) as u64); let e = unsafe { EMB8[bit] }; for l in 0..4 { o[l] ^= e[l] & m; } } Kp(o) }
impl Fld for Kp {
    fn zero() -> Self { Kp([0; 4]) } fn one() -> Self { emb_byte(1) }
    fn add(self, o: Self) -> Self { Kp([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2], self.0[3] ^ o.0[3]]) } fn sub(self, o: Self) -> Self { self.add(o) }
    fn mul(self, o: Self) -> Self { let c = m256(&self.0, &o.0); let q = shr240(&m256(&shr240(&c), &MU)); let t = m256(&q, &F_LOW); let mut r = [c[0] ^ t[0], c[1] ^ t[1], c[2] ^ t[2], c[3] ^ t[3]]; r[3] &= (1u64 << 48) - 1; Kp(r) }
    fn c(i: u64) -> Self { emb_byte(i as u8) }
    fn rnd(r: &mut ChaCha20Rng) -> Self { Kp([r.gen(), r.gen(), r.gen(), r.gen::<u64>() & ((1u64 << 48) - 1)]) } fn ebytes() -> usize { 30 }
    fn ser(&self) -> Vec<u8> { let t = conv(&self.0, &PT); let mut v: Vec<u8> = t.iter().flat_map(|w| w.to_le_bytes()).collect(); v.truncate(30); v }
    fn de(b: &[u8]) -> Result<Self> { ensure!(b.len() == 30, "len"); let mut x = [0u8; 32]; x[..30].copy_from_slice(b); let t: [u64; 4] = [0, 1, 2, 3].map(|i| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap())); Ok(Kp(conv(&t, &TP))) }
    fn inv_public(self) -> Self { let mut r = Self::one(); let mut x = self; for _ in 1..240 { x = x.mul(x); r = r.mul(x); } r }
}
// ------------- per-party machinery -------------
fn ev<F: Fld>(cf: &[F], x: F) -> F { let mut a = F::zero(); for c in cf.iter().rev() { a = a.mul(x).add(*c); } a }
fn poly<F: Fld>(r: &mut ChaCha20Rng, s: F, deg: usize) -> Vec<F> { let mut cf = vec![s]; for _ in 0..deg { cf.push(F::rnd(r)); } cf }
fn lag_at<F: Fld>(nodes: &[F], x0: F) -> Vec<F> { (0..nodes.len()).map(|i| { let (mut num, mut den) = (F::one(), F::one()); for j in 0..nodes.len() { if i != j { num = num.mul(x0.sub(nodes[j])); den = den.mul(nodes[i].sub(nodes[j])); } } num.mul(den.inv_public()) }).collect() }
fn recon<F: Fld>(sh: &[F; NP], deg: usize) -> Option<F> {
    let nodes: Vec<F> = (1..=NP as u64).map(F::c).collect(); let l0 = lag_at(&nodes[..deg + 1], F::zero());
    let v = (0..=deg).fold(F::zero(), |a, i| a.add(l0[i].mul(sh[i])));
    for idx in deg + 1..NP { let lx = lag_at(&nodes[..deg + 1], nodes[idx]); if (0..=deg).fold(F::zero(), |a, i| a.add(lx[i].mul(sh[i]))) != sh[idx] { return None; } }
    Some(v)
}
fn encv<F: Fld>(v: &[F]) -> Vec<u8> { v.iter().flat_map(|x| x.ser()).collect() }
fn decv<F: Fld>(b: &[u8]) -> Result<Vec<F>> { ensure!(b.len() % F::ebytes() == 0, "vector length"); b.chunks(F::ebytes()).map(F::de).collect() }
struct Net<'a> { party: &'a Party, cctx: String, round: u64, flights: u64, delay: u64, stage_bytes: Vec<(String, u64, f64, u64)>, t_stage: Instant, b_stage: u64, f_stage: u64, shuffle_input: Option<Vec<u8>> }
impl<'a> Net<'a> {
    async fn flight_send(&mut self, per_peer: HashMap<u32, Vec<u8>>) -> Result<()> {
        self.round += 1; self.flights += 1;
        if self.delay > 0 { tokio::time::sleep(Duration::from_millis(self.delay)).await; } // one concurrent delay per flight (all peers)
        for (to, msg) in per_peer { self.party.send_to(self.round, to, &msg).await?; }
        Ok(())
    }
    async fn flight_recv(&mut self) -> Result<HashMap<u32, Vec<u8>>> { self.party.recv_from_all::<Vec<u8>>(self.round).await }
    fn mark(&mut self, name: &str) { let b = self.party.bytes_sent(); self.stage_bytes.push((name.into(), b - self.b_stage, self.t_stage.elapsed().as_secs_f64(), self.flights - self.f_stage)); self.b_stage = b; self.t_stage = Instant::now(); self.f_stage = self.flights; }
}
// one dealing flight: base RAND (nb_r batches), base DOUBLERAND (nb_d), K RAND (1 batch), K DOUBLERAND (nk_d)
struct Bank<B: Fld, K: Fld> { rb: Vec<B>, db: Vec<(B, B)>, rk: Vec<K>, dk: Vec<(K, K)> }
fn extract<F: Fld>(recv: &[Vec<F>], nbatch: usize, per: usize) -> Vec<Vec<F>> { // recv[i] = values from dealer i (in batch order, `per` per batch)
    let mut out = vec![];
    for bidx in 0..nbatch { for j in 0..=TD { let mut acc = vec![F::zero(); per]; for i in 0..NP { let w = F::c(i as u64 + 1).pw(j as u128); for p in 0..per { acc[p] = acc[p].add(w.mul(recv[i][bidx * per + p])); } } out.push(acc); } }
    out
}
async fn deal_flight<B: Fld, K: Fld>(net: &mut Net<'_>, me: usize, rg: &mut ChaCha20Rng, nb_r: usize, nb_d: usize, nk_d: usize) -> Result<Bank<B, K>> {
    // my dealings: for each batch, one sharing (RAND) or one (deg t, deg 2t) pair of the same secret (DOUBLERAND)
    let mut mine: Vec<Vec<u8>> = vec![vec![]; NP]; // evaluation bytes per recipient (index = recipient - 1)
    let push_b = |mine: &mut Vec<Vec<u8>>, cf: &[B]| { for x in 0..NP { mine[x].extend(ev(cf, B::c(x as u64 + 1)).ser()); } };
    for _ in 0..nb_r { let s = B::rnd(rg); let cf = poly(rg, s, TD); push_b(&mut mine, &cf); }
    for _ in 0..nb_d { let s = B::rnd(rg); let c1 = poly(rg, s, TD); let c2 = poly(rg, s, 2 * TD); push_b(&mut mine, &c1); push_b(&mut mine, &c2); }
    let push_k = |mine: &mut Vec<Vec<u8>>, cf: &[K]| { for x in 0..NP { mine[x].extend(ev(cf, K::c(x as u64 + 1)).ser()); } };
    { let s = K::rnd(rg); let cf = poly(rg, s, TD); push_k(&mut mine, &cf); }
    for _ in 0..nk_d { let s = K::rnd(rg); let c1 = poly(rg, s, TD); let c2 = poly(rg, s, 2 * TD); push_k(&mut mine, &c1); push_k(&mut mine, &c2); }
    let own = mine[me].clone();
    let per_peer: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, mine[x].clone())).collect();
    net.flight_send(per_peer).await?;
    let mut got = net.flight_recv().await?; got.insert((me + 1) as u32, own);
    let bb = (nb_r + 2 * nb_d) * B::ebytes(); let kb = (1 + 2 * nk_d) * K::ebytes();
    let mut rb = vec![]; let mut db1 = vec![]; let mut db2 = vec![]; let mut rk = vec![]; let mut dk1 = vec![]; let mut dk2 = vec![];
    for i in 0..NP { let v = got.get(&((i + 1) as u32)).ok_or_else(|| anyhow!("missing dealing"))?; ensure!(v.len() == bb + kb, "dealing length");
        let bv: Vec<B> = decv(&v[..bb])?; let kv: Vec<K> = decv(&v[bb..])?;
        rb.push(bv[..nb_r].to_vec()); db1.push((0..nb_d).map(|j| bv[nb_r + 2 * j]).collect::<Vec<B>>()); db2.push((0..nb_d).map(|j| bv[nb_r + 2 * j + 1]).collect::<Vec<B>>());
        rk.push(vec![kv[0]]); dk1.push((0..nk_d).map(|j| kv[1 + 2 * j]).collect::<Vec<K>>()); dk2.push((0..nk_d).map(|j| kv[2 + 2 * j]).collect::<Vec<K>>()); }
    let rbo: Vec<B> = extract(&rb, nb_r, 1).into_iter().map(|v| v[0]).collect();
    let d1: Vec<B> = extract(&db1, nb_d, 1).into_iter().map(|v| v[0]).collect(); let d2: Vec<B> = extract(&db2, nb_d, 1).into_iter().map(|v| v[0]).collect();
    let rko: Vec<K> = extract(&rk, 1, 1).into_iter().map(|v| v[0]).collect();
    let k1: Vec<K> = extract(&dk1, nk_d, 1).into_iter().map(|v| v[0]).collect(); let k2: Vec<K> = extract(&dk2, nk_d, 1).into_iter().map(|v| v[0]).collect();
    Ok(Bank { rb: rbo, db: d1.into_iter().zip(d2).collect(), rk: rko, dk: k1.into_iter().zip(k2).collect() })
}
// one king flight pair for a group of independent multiplication calls; inputs are MY shares only
async fn king_flights<F: Fld>(net: &mut Net<'_>, me: usize, rg: &mut ChaCha20Rng, kc: &mut usize, calls: &[(Vec<F>, Vec<F>)], pairs: &mut Vec<(F, F)>, err_first_king: bool) -> Result<Vec<F>> {
    let nc = calls.len();
    let mut kings = vec![0usize; nc]; let mut rr = vec![]; let mut tosend: Vec<Vec<F>> = vec![vec![]; NP]; let mut mine_e2 = vec![F::zero(); nc];
    for (j, (xs, ys)) in calls.iter().enumerate() {
        let (rt, r2t) = pairs.pop().ok_or_else(|| anyhow!("double pairs exhausted"))?; rr.push(rt);
        let king = *kc % NP; *kc += 1; kings[j] = king;
        let mut e2 = r2t; for (a, b) in xs.iter().zip(ys.iter()) { e2 = e2.add(a.mul(*b)); }
        if king == me { mine_e2[j] = e2; } else { tosend[king].push(e2); }
    }
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, encv(&tosend[x]))).collect();
    net.flight_send(pp).await?; let got = net.flight_recv().await?;
    // as king: reconstruct e for my calls, deal fresh degree-t sharings
    let mut ptr = vec![0usize; NP]; let gotv: HashMap<u32, Vec<F>> = got.into_iter().map(|(k, v)| decv::<F>(&v).map(|d| (k, d))).collect::<Result<_>>()?;
    let mut reply: Vec<Vec<F>> = vec![vec![]; NP]; let mut my_et = vec![F::zero(); nc]; let mut first = true;
    for j in 0..nc { if kings[j] != me { continue; }
        let mut sh = [F::zero(); NP];
        for x in 0..NP { sh[x] = if x == me { mine_e2[j] } else { let v = &gotv[&((x + 1) as u32)]; let e = v[ptr[x]]; ptr[x] += 1; e }; }
        let mut e = recon(&sh, 2 * TD).ok_or_else(|| anyhow!("degree-2t"))?;
        if err_first_king && first { e = e.add(F::c(5)); } first = false;
        let cf = poly(rg, e, TD); for x in 0..NP { let v = ev(&cf, F::c(x as u64 + 1)); if x == me { my_et[j] = v; } else { reply[x].push(v); } }
    }
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, encv(&reply[x]))).collect();
    net.flight_send(pp).await?; let got = net.flight_recv().await?;
    let gotv: HashMap<u32, Vec<F>> = got.into_iter().map(|(k, v)| decv::<F>(&v).map(|d| (k, d))).collect::<Result<_>>()?;
    let mut ptr = vec![0usize; NP]; let mut out = vec![];
    for j in 0..nc { let k = kings[j]; let et = if k == me { my_et[j] } else { let v = &gotv[&((k + 1) as u32)]; let e = v[ptr[k]]; ptr[k] += 1; e }; out.push(et.sub(rr[j])); }
    Ok(out)
}
// commit-then-open TEST coin with the freeze rule; returns the coin and the (commitments, seeds) for the manifest
async fn coin<K: Fld>(net: &mut Net<'_>, rg: &mut ChaCha20Rng, ctx: &str, frozen: bool, log: &mut Vec<u8>) -> Result<K> {
    ensure!(frozen, "commit before freeze refused");
    let seed: [u8; 32] = rg.gen();
    let me_id = net.party.my_id(); let cc = net.cctx.clone();
    if crate::e4_os() {
        // os-model: the paper's context encodings (H = H' = SHAKE256, 32-byte outputs)
        let ctx_b = crate::e4_ctx32_2(b"TALUS-v1-coin-context-derivation\x00", &cc, ctx);
        let comm = |sender: u32, s: &[u8]| -> Result<Vec<u8>> {
            ensure!(s.len() == 32, "coin opening length");
            let mut inp = Vec::with_capacity(90);
            inp.extend_from_slice(b"TALUS-coin-commitment\x00");
            inp.extend_from_slice(&ctx_b);
            inp.extend_from_slice(&sender.to_le_bytes());
            inp.extend_from_slice(s);
            ensure!(inp.len() == 90, "coin commitment input length");
            crate::e4_count(&crate::E4Q_COM);
            Ok(crate::e4_shake(&inp, 32))
        };
        let com = comm(me_id, &seed)?;
        let all: HashMap<u32, Vec<u8>> = (1..=NP as u32).filter(|&x| x != me_id).map(|x| (x, com.clone())).collect();
        net.flight_send(all).await?; let mut coms = net.flight_recv().await?; coms.insert(me_id, com);
        ensure!(coms.len() == NP && coms.values().all(|c| c.len() == 32), "all five 32-byte commitments required before reveal");
        let all: HashMap<u32, Vec<u8>> = (1..=NP as u32).filter(|&x| x != me_id).map(|x| (x, seed.to_vec())).collect();
        net.flight_send(all).await?; let mut seeds = net.flight_recv().await?; seeds.insert(me_id, seed.to_vec());
        let mut inp = Vec::with_capacity(213);
        inp.extend_from_slice(b"TALUS-coin-expansion\x00");
        inp.extend_from_slice(&ctx_b);
        for i in 1..=NP as u32 {
            let s = seeds.get(&i).ok_or_else(|| anyhow!("missing coin opening from {i}"))?;
            ensure!(comm(i, s)? == coms[&i], "opening does not match commitment");
            log.extend_from_slice(&coms[&i]); log.extend_from_slice(s); inp.extend_from_slice(s);
        }
        ensure!(inp.len() == 213, "coin expansion input length");
        if ctx == "dabit|shuffle" { net.shuffle_input = Some(inp.clone()); }
        crate::e4_count(&crate::E4Q_EXP);
        let mut rd = crate::e4_xof(&inp);
        if K::ebytes() == 30 { let mut b = [0u8; 30]; sha3::digest::XofReader::read(&mut rd, &mut b); return K::de(&b); }
        let mut vals: Vec<u8> = vec![]; let mut cnt = 0;
        while cnt < 11 {
            let mut t3 = [0u8; 3]; sha3::digest::XofReader::read(&mut rd, &mut t3);
            let v = u32::from_be_bytes([0, t3[0], t3[1], t3[2]]) & ((1 << 23) - 1);
            if v < Q { vals.extend(v.to_le_bytes()); cnt += 1; }
        }
        return K::de(&vals);
    }
    let com_of = |sender: u32, s: &[u8]| -> Vec<u8> { let mut h = Sha3_256::new(); h.update(b"v593|coin-com|"); h.update((cc.len() as u64).to_le_bytes()); h.update(cc.as_bytes()); h.update((ctx.len() as u64).to_le_bytes()); h.update(ctx.as_bytes()); h.update(sender.to_le_bytes()); h.update(s); h.finalize().to_vec() };
    let com = com_of(me_id, &seed);
    let all: HashMap<u32, Vec<u8>> = (1..=NP as u32).filter(|&x| x != net.party.my_id()).map(|x| (x, com.clone())).collect();
    net.flight_send(all).await?; let mut coms = net.flight_recv().await?; coms.insert(net.party.my_id(), com);
    ensure!(coms.len() == NP, "all five commitments required before reveal");
    let all: HashMap<u32, Vec<u8>> = (1..=NP as u32).filter(|&x| x != net.party.my_id()).map(|x| (x, seed.to_vec())).collect();
    net.flight_send(all).await?; let mut seeds = net.flight_recv().await?; seeds.insert(net.party.my_id(), seed.to_vec());
    let mut h = Sha3_256::new(); h.update(b"v593|coin-expand|"); h.update((net.cctx.len() as u64).to_le_bytes()); h.update(net.cctx.as_bytes()); h.update((ctx.len() as u64).to_le_bytes()); h.update(ctx.as_bytes());
    for i in 1..=NP as u32 { let s = &seeds[&i]; let c = com_of(i, s);
        ensure!(c == coms[&i], "opening does not match commitment"); log.extend_from_slice(&coms[&i]); log.extend_from_slice(s); h.update(s); }
    let base = h.finalize();
    let mut stream: Vec<u8> = vec![]; let mut ctr = 0u32;
    let mut more = |st: &mut Vec<u8>| { let mut hh = Sha3_256::new(); hh.update(base); hh.update(ctr.to_be_bytes()); ctr += 1; st.extend_from_slice(&hh.finalize()); };
    if K::ebytes() == 30 { while stream.len() < 30 { more(&mut stream); } return K::de(&stream[..30]); } // 30 tower bytes: uniform over all 240 bits
    let mut vals: Vec<u8> = vec![]; let mut off = 0; let mut cnt = 0;
    while cnt < 11 { if off + 3 > stream.len() { more(&mut stream); continue; } let v = u32::from_be_bytes([0, stream[off], stream[off + 1], stream[off + 2]]) & ((1 << 23) - 1); off += 3; if v < Q { vals.extend(v.to_le_bytes()); cnt += 1; } }
    K::de(&vals)
}
fn layers(m: usize) -> usize { let (mut r, mut l) = (0, m); while l > KC { l = (l + KC - 1) / KC; r += 1; } r }

// ======================= Triple factory (multi-party, verified) =======================
async fn factory<B: Fld, K: Fld>(net: &mut Net<'_>, me: usize, m: usize, tag: &str, emb: &dyn Fn(B) -> K, rg: &mut ChaCha20Rng) -> Result<(Vec<B>, Vec<B>, Vec<B>, bool, String)> {
    let bank_id = format!("{}|bank|{tag}|{m}", net.cctx);
    let nb_r = (2 * m + 2) / 3; let nb_d = (m + 2) / 3;
    let lay = layers(m); let kcalls = lay * 2 * (KC - 1) + 2 * KC; let nk_d = (kcalls + 2) / 3;
    let bank: Bank<B, K> = deal_flight(net, me, rg, nb_r, nb_d, nk_d).await?;
    let mut rb = bank.rb; let mut db = bank.db; let mut rk = bank.rk; let mut dk = bank.dk;
    let xs: Vec<B> = (0..m).map(|_| rb.pop().unwrap()).collect(); let ys: Vec<B> = (0..m).map(|_| rb.pop().unwrap()).collect();
    let mut kc = 0usize;
    let calls: Vec<(Vec<B>, Vec<B>)> = (0..m).map(|j| (vec![xs[j]], vec![ys[j]])).collect();
    let zs = king_flights(net, me, rg, &mut kc, &calls, &mut db, false).await?;
    let unused = rb.len() + db.len();
    let kx: Vec<K> = xs.iter().map(|v| emb(*v)).collect(); let ky: Vec<K> = ys.iter().map(|v| emb(*v)).collect(); let kz: Vec<K> = zs.iter().map(|v| emb(*v)).collect();
    let mut log: Vec<u8> = vec![];
    let r: K = coin(net, rg, &format!("{bank_id}|delin"), true, &mut log).await?;
    let mut rp = vec![K::one()]; for _ in 1..m { let l = *rp.last().unwrap(); rp.push(l.mul(r)); }
    let mut a: Vec<K> = (0..m).map(|j| rp[j].mul(kx[j])).collect(); let mut b = ky.clone();
    let mut c = (0..m).fold(K::zero(), |acc, j| acc.add(rp[j].mul(kz[j])));
    let nodes: Vec<K> = (1..=(2 * KC + 1) as u64).map(K::c).collect(); let mut lyr = 0;
    while a.len() > KC {
        lyr += 1; while a.len() % KC != 0 { a.push(K::zero()); b.push(K::zero()); }
        let l = a.len() / KC;
        let mut grp: Vec<(Vec<K>, Vec<K>)> = (0..KC - 1).map(|i| (a[i * l..(i + 1) * l].to_vec(), b[i * l..(i + 1) * l].to_vec())).collect();
        for node in KC..2 * KC - 1 { let ln = lag_at(&nodes[..KC], nodes[node]);
            let fv: Vec<K> = (0..l).map(|j| (0..KC).fold(K::zero(), |acc, i| acc.add(ln[i].mul(a[i * l + j])))).collect();
            let gv: Vec<K> = (0..l).map(|j| (0..KC).fold(K::zero(), |acc, i| acc.add(ln[i].mul(b[i * l + j])))).collect(); grp.push((fv, gv)); }
        let outs = king_flights(net, me, rg, &mut kc, &grp, &mut dk, false).await?;
        let mut cs = vec![outs[0], outs[1]]; let mut acc = c; for ci in cs.iter() { acc = acc.sub(*ci); } cs.push(acc); cs.push(outs[2]); cs.push(outs[3]);
        let rr: K = coin(net, rg, &format!("{bank_id}|round{lyr}"), true, &mut log).await?;
        ensure!(!nodes[..KC].contains(&rr), "node abort");
        let lr = lag_at(&nodes[..KC], rr); let lh = lag_at(&nodes[..2 * KC - 1], rr);
        let na: Vec<K> = (0..l).map(|j| (0..KC).fold(K::zero(), |acc, i| acc.add(lr[i].mul(a[i * l + j])))).collect();
        let nb: Vec<K> = (0..l).map(|j| (0..KC).fold(K::zero(), |acc, i| acc.add(lr[i].mul(b[i * l + j])))).collect();
        c = (0..2 * KC - 1).fold(K::zero(), |acc, i| acc.add(lh[i].mul(cs[i]))); a = na; b = nb;
    }
    while a.len() < KC { a.push(K::zero()); b.push(K::zero()); }
    let x0 = rk.pop().unwrap(); let y0 = rk.pop().unwrap();
    let mut tx = vec![x0]; tx.extend_from_slice(&a); let mut ty = vec![y0]; ty.extend_from_slice(&b);
    let mut grp: Vec<(Vec<K>, Vec<K>)> = vec![(vec![x0], vec![y0])];
    for i in 0..KC - 1 { grp.push((vec![a[i]], vec![b[i]])); }
    for node in KC + 1..2 * KC + 1 { let ln = lag_at(&nodes[..KC + 1], nodes[node]); grp.push((vec![(0..=KC).fold(K::zero(), |acc, i| acc.add(ln[i].mul(tx[i])))], vec![(0..=KC).fold(K::zero(), |acc, i| acc.add(ln[i].mul(ty[i])))])); }
    let outs = king_flights(net, me, rg, &mut kc, &grp, &mut dk, false).await?;
    let mut tz = vec![outs[0]]; let mut acc = c; for i in 0..KC - 1 { tz.push(outs[1 + i]); acc = acc.sub(outs[1 + i]); } tz.push(acc); for i in 0..KC { tz.push(outs[KC + i]); }
    let rf: K = coin(net, rg, &format!("{bank_id}|final"), true, &mut log).await?;
    ensure!(!nodes[..KC + 1].contains(&rf), "node abort");
    let lf = lag_at(&nodes[..KC + 1], rf); let lh = lag_at(&nodes[..2 * KC + 1], rf);
    let fa = (0..=KC).fold(K::zero(), |acc, i| acc.add(lf[i].mul(tx[i]))); let fb = (0..=KC).fold(K::zero(), |acc, i| acc.add(lf[i].mul(ty[i])));
    let fc = (0..2 * KC + 1).fold(K::zero(), |acc, i| acc.add(lh[i].mul(tz[i])));
    let mine = encv(&[fa, fb, fc]);
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, mine.clone())).collect();
    net.flight_send(pp).await?; let mut got = net.flight_recv().await?; got.insert((me + 1) as u32, mine);
    let mut shs = [[K::zero(); NP]; 3];
    for x in 0..NP { let v: Vec<K> = decv(&got[&((x + 1) as u32)])?; for t in 0..3 { shs[t][x] = v[t]; } }
    let vals: Vec<Option<K>> = shs.iter().map(|s| recon(s, TD)).collect();
    let accept = vals.iter().all(|v| v.is_some()) && vals[0].unwrap().mul(vals[1].unwrap()) == vals[2].unwrap();
    let manifest = { let mut h = crate::E4Manifest::new(); h.update(bank_id.as_bytes()); h.update(&log); if accept { for v in vals.iter() { h.update(v.unwrap().ser()); } } h.finish(&bank_id) };
    let vmsg = if accept { manifest.clone() } else { vec![] };
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, vmsg.clone())).collect();
    net.flight_send(pp).await?; let mut vin = net.flight_recv().await?; vin.insert((me + 1) as u32, vmsg);
    let used = vin.values().all(|v| *v == manifest);
    Ok((xs, ys, zs, used, format!("{tag}:m={m},layers={lyr},unused_random={unused}")))
}
// allocated triple bank: each index consumed BEFORE its first d/e emission; reuse refused
struct TBank<F: Fld> { a: Vec<F>, b: Vec<F>, c: Vec<F>, consumed: HashSet<usize>, next: usize, ctx: String }
impl<F: Fld> TBank<F> {
    fn take(&mut self) -> Result<(usize, F, F, F)> { let i = self.next; ensure!(i < self.a.len(), "bank {} exhausted", self.ctx); ensure!(self.consumed.insert(i), "triple {i} already consumed"); self.next += 1; Ok((i, self.a[i], self.b[i], self.c[i])) }
    fn reuse(&mut self, i: usize) -> Result<()> { ensure!(!self.consumed.contains(&i), "triple {i} reuse refused"); self.consumed.insert(i); Ok(()) }
}
async fn beaver<F: Fld>(net: &mut Net<'_>, me: usize, xs: &[F], ys: &[F], bank: &mut TBank<F>) -> Result<Vec<F>> {
    let mut tri = vec![]; for _ in xs { tri.push(bank.take()?); } // consume before emission
    let mut de = vec![]; for (j, (x, y)) in xs.iter().zip(ys.iter()).enumerate() { de.push(x.sub(tri[j].1)); de.push(y.sub(tri[j].2)); }
    let mine = encv(&de);
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, mine.clone())).collect();
    net.flight_send(pp).await?; let mut got = net.flight_recv().await?; got.insert((me + 1) as u32, mine);
    let parts: Vec<Vec<F>> = (0..NP).map(|x| decv::<F>(&got[&((x + 1) as u32)])).collect::<Result<_>>()?;
    let mut out = vec![];
    for j in 0..xs.len() {
        let mut sd = [F::zero(); NP]; let mut se = [F::zero(); NP];
        for x in 0..NP { sd[x] = parts[x][2 * j]; se[x] = parts[x][2 * j + 1]; }
        let d = recon(&sd, TD).ok_or_else(|| anyhow!("checked opening of d failed"))?; let e = recon(&se, TD).ok_or_else(|| anyhow!("checked opening of e failed"))?;
        let (_, a, b, c) = tri[j]; out.push(c.add(e.mul(a)).add(d.mul(b)).add(d.mul(e)));
    }
    Ok(out)
}
fn perm(seed: &[u8], s: usize, r: usize) -> Vec<usize> {
    let mut h = Sha3_256::new(); h.update(b"perm|"); h.update(seed); h.update((s as u64).to_le_bytes()); let k: [u8; 32] = h.finalize().into();
    let mut g = ChaCha20Rng::from_seed(k); let mut p: Vec<usize> = (0..r).collect();
    for i in (1..r).rev() { let j = g.gen_range(0..=i); p.swap(i, j); } p
}

pub fn init() {
    #[cfg(target_arch = "x86_64")]
    unsafe { HW = std::is_x86_feature_detected!("pclmulqdq"); }
    unsafe { for bit in 0..8 { let mut t = [0u64; 4]; t[0] = 1u64 << bit; EMB8[bit] = conv(&t, &TP); } }
}
// END FROZEN BLOCK 1
/// Test shim for the frozen `bitcheck()`.
fn bitcheck() -> (String, String) { super::BITCHECK_MODE.lock().unwrap().clone() }
// BEGIN FROZEN BLOCK 2
/// a fresh verified F_q triple bank of m triples (independent factory instances, own coins + VALID), bound to
/// its own context; used only as the lazy fallback when a typed reserve is exhausted (no retry cap).
pub async fn q_bank(party: &Party, me: usize, m: usize, round0: u64, cctx: &str) -> Result<(Vec<(u32, u32, u32)>, String)> {
    let mut nett = Net { party, cctx: cctx.to_string(), round: round0, flights: 0, delay: 0, stage_bytes: vec![], t_stage: Instant::now(), b_stage: 0, f_stage: 0, shuffle_input: None };
    let net = &mut nett;
    let mut rg = crate::e4_rng_or(0x618 ^ ((me as u64 + 1) << 24) ^ round0);
    let (mut out, mut lo, mut ni) = (Vec::with_capacity(m), 0usize, 0usize);
    while lo < m { let mm = FCH.min(m - lo);
        let (a, b, c, used, _) = factory::<Fq, Kq>(net, me, mm, &format!("qfresh{ni}"), &|b: Fq| { let mut o = [0u32; 11]; o[0] = b.0; Kq(o) }, &mut rg).await?;
        ensure!(used, "fresh q bank instance {ni} not usable (VALID incomplete)");
        for i in 0..mm { out.push((a[i].0, b[i].0, c[i].0)); } ni += 1; lo += mm; }
    Ok((out, format!("qfresh[m={m},instances={ni},flights={}]", net.flights)))
}
/// TEST sizing: the factory runs as independent verified instances of at most FCH triples (each its own coins + VALID).
pub const FCH: usize = 131_072;
#[derive(Serialize)]
struct ChunkRef<'b> { ctx: [u8; 32], idx: u32, n: u32, off: u64, total: u64, data: &'b [u8] }
#[derive(Deserialize)]
struct Chunk { ctx: [u8; 32], idx: u32, n: u32, off: u64, total: u64, data: Vec<u8> }
/// ONE logical flight sent as canonical chunks (immutable phase context, index, count, offset, declared total). The
/// whole logical message is assembled and length-checked before the caller uses any of it. Chunks are frames of the
/// same flight, not extra dependency rounds.
async fn chunked_flight(net: &mut Net<'_>, phase: &str, sends: &[(u32, &[u8])], max_total: usize, chunk: usize, cheat: &str, frames: &mut usize) -> Result<HashMap<u32, Vec<u8>>> {
    let ctx: [u8; 32] = { let mut h = Sha3_256::new(); h.update(b"v593|chunk|"); h.update(net.cctx.as_bytes()); h.update(b"|"); h.update(phase.as_bytes()); h.update(net.round.to_le_bytes()); h.finalize().into() };
    let nch = ((max_total + chunk - 1) / chunk).max(1);
    net.flights += 1; let base = net.round + 1; net.round += nch as u64;
    net.party.flight_group(base, base + nch as u64 - 1).await; // ONE send group (one delay) for all chunks
    let me = net.party.my_id();
    for c in 0..nch {
        for &(to, data) in sends {
            ensure!(data.len() <= max_total, "own logical message exceeds the public bound");
            let lo = (c * chunk).min(data.len()); let hi = ((c + 1) * chunk).min(data.len());
            let (mut off, mut sl) = (lo as u64, &data[lo..hi]);
            if cheat == "dup" && me == 1 && c == 1 { off = 0; sl = &data[..chunk.min(data.len())]; } // chunk 0 re-sent at index 1
            if cheat == "trunc" && me == 1 && c == nch - 1 && !sl.is_empty() { sl = &sl[..sl.len() - 1]; } // last byte dropped
            net.party.send_to(base + c as u64, to, &ChunkRef { ctx, idx: c as u32, n: nch as u32, off, total: data.len() as u64, data: sl }).await?;
            *frames += 1;
        }
    }
    let mut acc: HashMap<u32, Vec<u8>> = HashMap::new(); let mut tot: HashMap<u32, u64> = HashMap::new();
    for c in 0..nch {
        let got: HashMap<u32, Chunk> = net.party.recv_from_all(base + c as u64).await?;
        for (from, ch) in got {
            ensure!(ch.ctx == ctx && ch.idx == c as u32 && ch.n == nch as u32, "chunk {c} from {from}: context/index/count mismatch");
            let t0 = *tot.entry(from).or_insert(ch.total);
            ensure!(t0 == ch.total && (ch.total as usize) <= max_total, "chunk {c} from {from}: declared total changed or exceeds the public bound");
            let a = acc.entry(from).or_default();
            ensure!(ch.off == a.len() as u64, "chunk {c} from {from}: offset {} != expected {} (duplicate or gap)", ch.off, a.len());
            a.extend_from_slice(&ch.data);
        }
    }
    for (from, a) in acc.iter() { ensure!(a.len() as u64 == tot[from], "logical message from {from}: assembled {} B != declared {} B (truncated)", a.len(), tot[from]); }
    Ok(acc)
}
pub struct GenOut { pub gf: Vec<(u8, u8, u8)>, pub da: Vec<(u8, u32)>, pub q: Vec<(u32, u32, u32)>, pub note: String }
/// Generates, on the live mesh, this party's shares of a verified GF(2^8) triple bank (mgf) and a verified daBit bank
/// (mda): factory instances -> bucket bit generator (g = 15, O = 1.5M, 3 suppliers, packed canonical claims,
/// VALID) -> q-side XOR through the q bank. Flat storage and chunked messages.
pub async fn gen_bank(party: &Party, me: usize, mgf: usize, mda: usize, round0: u64, chunk: usize, ccheat: &str, cctx: &str, bitp: Option<(usize, usize)>, extra_q: usize) -> Result<GenOut> {
    let mut nett = Net { party, cctx: cctx.to_string(), round: round0, flights: 0, delay: 0, stage_bytes: vec![], t_stage: Instant::now(), b_stage: 0, f_stage: 0, shuffle_input: None };
    let net = &mut nett;
    let mut rg = crate::e4_rng_or(0x590 ^ ((me as u64 + 1) << 24) ^ round0); // OS-seeded in os-model
    let mut frames = 0usize;
    net.t_stage = Instant::now(); net.b_stage = net.party.bytes_sent(); net.f_stage = net.flights;
    // ---- triple banks: independent verified factory instances, no exposure ----
    let mq = 2 * mda + extra_q; // XOR triples first, then the exported consumer F_q triples
    let (mut qa, mut qb, mut qc) = (vec![], vec![], vec![]); let (mut nq, mut lo) = (0usize, 0usize);
    while lo < mq { let m = FCH.min(mq - lo);
        let (a, b, c, used, _) = factory::<Fq, Kq>(net, me, m, &format!("qbank{nq}"), &|b: Fq| { let mut o = [0u32; 11]; o[0] = b.0; Kq(o) }, &mut rg).await?;
        ensure!(used, "q factory instance {nq} not usable (VALID incomplete)"); qa.extend(a); qb.extend(b); qc.extend(c); nq += 1; lo += m; }
    net.mark("factory_q");
    let (mut ga, mut gb, mut gc) = (vec![], vec![], vec![]); let (mut ng, mut lo) = (0usize, 0usize);
    while lo < mgf { let m = FCH.min(mgf - lo);
        let (a, b, c, used, _) = factory::<G8, Kp>(net, me, m, &format!("gfbank{ng}"), &|b: G8| emb_byte(b.0), &mut rg).await?;
        ensure!(used, "GF factory instance {ng} not usable (VALID incomplete)"); ga.extend(a); gb.extend(b); gc.extend(c); ng += 1; lo += m; }
    net.mark("factory_gf");
    let mut qbank = TBank { a: qa, b: qb, c: qc, consumed: HashSet::new(), next: 0, ctx: "qbank".into() };
    // ---- linked-bit dealing by 3 fixed suppliers (parties 1,2,3); flat coefficient storage ----
    let (g, o) = bitp.unwrap_or((15usize, 3 * mda / 2)); let r = o + g * mda; let sup = [0usize, 1, 2];
    let si_me = sup.iter().position(|&s| s == me);
    let mut qcf: Vec<u32> = vec![]; let mut gcf: Vec<u8> = vec![];
    let mut out: Vec<Vec<u8>> = vec![vec![]; NP];
    if si_me.is_some() {
        qcf.reserve_exact(3 * r); gcf.reserve_exact(3 * r); for x in 0..NP { out[x].reserve_exact(5 * r); }
        let xq: Vec<Fq> = (0..NP).map(|x| Fq::c(x as u64 + 1)).collect(); let xg: Vec<G8> = (0..NP).map(|x| G8::c(x as u64 + 1)).collect();
        for _ in 0..r {
            let bit: u8 = rg.gen::<u8>() & 1;
            let pq = poly(&mut rg, Fq(bit as u32), TD); let pg = poly(&mut rg, G8(bit), TD);
            for x in 0..NP { out[x].extend(ev(&pq, xq[x]).ser()); out[x].extend(ev(&pg, xg[x]).ser()); }
            for t2 in 0..3 { qcf.push(pq[t2].0); gcf.push(pg[t2].0); }
        }
    }
    let own = std::mem::take(&mut out[me]);
    let mut got = { let sends: Vec<(u32, &[u8])> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, out[x].as_slice())).collect();
        chunked_flight(net, "dabit|dealing", &sends, 5 * r, chunk, "none", &mut frames).await? };
    drop(out);
    got.insert((me + 1) as u32, own);
    let mut stv: Vec<Vec<u8>> = vec![];
    for &s in sup.iter() { let v = got.remove(&((s + 1) as u32)).ok_or_else(|| anyhow!("no dealing from supplier {}", s + 1))?;
        ensure!(v.len() == r * 5, "raw dealing length from supplier {}", s + 1);
        for i in 0..r { Fq::de(&v[5 * i..5 * i + 4])?; } // canonical F_q shares before storage
        stv.push(v); }
    drop(got);
    let qv = |si: usize, i: usize| Fq(u32::from_le_bytes(stv[si][5 * i..5 * i + 4].try_into().unwrap()));
    let gv = |si: usize, i: usize| G8(stv[si][5 * i + 4]);
    let frozen = true; // FREEZE: raw shares stored; no correction after this point
    net.mark("bit_dealing");
    let mut log = vec![];
    let cb: Kp = coin(net, &mut rg, "dabit|shuffle", frozen, &mut log).await?; let seed = cb.ser();
    net.mark("bit_coin");
    let os_perms = if crate::e4_os() {
        Some(crate::e4_public_permutations(net.shuffle_input.as_ref().ok_or_else(|| anyhow!("missing shuffle expansion stream"))?, sup.len(), r))
    } else { None };
    // ---- claims: canonical packed encoding ----
    let ctxh: [u8; 32] = { let mut hh = Sha3_256::new(); hh.update(b"v593|dabit|shuffle|ctx|"); hh.update(net.cctx.as_bytes()); hh.update(&seed); hh.finalize().into() };
    let nw = mda * (g - 1); let dbytes = (nw + 7) / 8;
    let (bmode, bfault) = bitcheck();
    let resid_in_claims = bmode != "agg";
    let cver: u8 = if resid_in_claims { 1 } else { 2 };
    let header = |s: usize, ctx: &[u8; 32]| -> Vec<u8> { let mut h = b"V588".to_vec(); h.push(cver); h.push(1); h.push(2); h.extend((mda as u32).to_le_bytes()); h.push(g as u8); h.extend((o as u32).to_le_bytes()); h.push(s as u8); h.extend_from_slice(ctx); h };
    let hlen = header(0, &ctxh).len();
    let clen = hlen + o * 15 + if resid_in_claims { nw * 10 } else { 0 } + dbytes;
    let mut mine: Vec<u8> = vec![];
    if let Some(si) = si_me {
        let p = match &os_perms { Some(ps) => ps[si].clone(), None => perm(&seed, si, r) };
        mine.reserve_exact(clen);
        mine.extend(header(si, &ctxh));
        for &i in p[..o].iter() { for t2 in 0..3 { mine.extend(qcf[3 * i + t2].to_le_bytes()); } for t2 in 0..3 { mine.push(gcf[3 * i + t2]); } }
        let mut dbits = vec![0u8; dbytes]; let mut k = 0usize;
        for bk in 0..mda { let base = o + bk * g; let ri = p[base];
            for w in 1..g { let wi = p[base + w];
                let mut d = ((qcf[3 * ri] & 1) ^ (qcf[3 * wi] & 1)) as u8;
                if bfault == "badd" && me == 0 && k == 0 { d ^= 1; } // TEST fault: one wrong public d (invalid constant relation)
                let f = if d == 1 { Fq(Q - 1) } else { Fq(1) };
                if resid_in_claims {
                    let lq1 = Fq(qcf[3 * ri + 1]).sub(f.mul(Fq(qcf[3 * wi + 1]))); let lq2 = Fq(qcf[3 * ri + 2]).sub(f.mul(Fq(qcf[3 * wi + 2])));
                    mine.extend(lq1.0.to_le_bytes()); mine.extend(lq2.0.to_le_bytes()); mine.push(gcf[3 * ri + 1] ^ gcf[3 * wi + 1]); mine.push(gcf[3 * ri + 2] ^ gcf[3 * wi + 2]);
                }
                dbits[k / 8] |= d << (k % 8); k += 1; } }
        mine.extend_from_slice(&dbits);
        ensure!(mine.len() == clen, "own claim length");
    }
    drop(qcf); drop(gcf);
    let mut gotc = { let sends: Vec<(u32, &[u8])> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, mine.as_slice())).collect();
        chunked_flight(net, "dabit|claims", &sends, clen, chunk, ccheat, &mut frames).await? };
    gotc.insert((me + 1) as u32, mine);
    // ---- strict parse + own-point checks (BEFORE consuming any material) ----
    let xme_q = Fq::c(me as u64 + 1); let xme_g = G8::c(me as u64 + 1);
    let mut reject: Option<String> = None; let mut manifest = crate::E4Manifest::new(); manifest.update(&log);
    let mut retained: Vec<Vec<usize>> = vec![];
    let mut dsup: Vec<Vec<u8>> = vec![vec![]; sup.len()]; let mut perms: Vec<Vec<usize>> = vec![];
    let mut old_reject: Option<String> = None;
    for (si, &s) in sup.iter().enumerate() {
        let cl = gotc.remove(&((s + 1) as u32)).ok_or_else(|| anyhow!("no claim from supplier {}", s + 1))?; manifest.update(&cl);
        let p = match &os_perms { Some(ps) => ps[si].clone(), None => perm(&seed, si, r) };
        retained.push((0..mda).map(|bk| p[o + bk * g]).collect());
        perms.push(p.clone());
        if cl.len() != clen { reject.get_or_insert(format!("supplier {} claim length {} != {}", s + 1, cl.len(), clen)); continue; }
        if cl[..hlen] != header(si, &ctxh)[..] { reject.get_or_insert(format!("supplier {} header/version/context check", s + 1)); continue; }
        let db = &cl[clen - dbytes..];
        if nw % 8 != 0 && (db[dbytes - 1] >> (nw % 8)) != 0 { reject.get_or_insert(format!("supplier {} nonzero d padding", s + 1)); continue; }
        dsup[si] = db.to_vec();
        let mut off = hlen;
        for &i in p[..o].iter() {
            let pq: Vec<u32> = (0..3).map(|t2| u32::from_le_bytes(cl[off + 4 * t2..off + 4 * t2 + 4].try_into().unwrap())).collect(); let pg = &cl[off + 12..off + 15]; off += 15;
            if pq.iter().any(|v| *v >= Q) { reject.get_or_insert(format!("supplier {} noncanonical audit coefficient", s + 1)); continue; }
            let pqf: Vec<Fq> = pq.iter().map(|v| Fq(*v)).collect(); let pgf: Vec<G8> = pg.iter().map(|v| G8(*v)).collect();
            if pq[0] > 1 || pg[0] as u32 != pq[0] { reject.get_or_insert(format!("supplier {} audit: non-bit or unlinked constant at {}", s + 1, i)); }
            if ev(&pqf, xme_q) != qv(si, i) || ev(&pgf, xme_g) != gv(si, i) { reject.get_or_insert(format!("supplier {} audit: own-point mismatch at {}", s + 1, i)); } }
        if !resid_in_claims { continue; }
        let mut k = 0usize;
        for bk in 0..mda { let base = o + bk * g;
            for w in 1..g {
                let l1 = u32::from_le_bytes(cl[off..off + 4].try_into().unwrap()); let l2 = u32::from_le_bytes(cl[off + 4..off + 8].try_into().unwrap()); let b1 = cl[off + 8]; let b2 = cl[off + 9]; off += 10;
                let d = (db[k / 8] >> (k % 8)) & 1; k += 1;
                if l1 >= Q || l2 >= Q { reject.get_or_insert(format!("supplier {} noncanonical residual coefficient", s + 1)); continue; }
                let (rq, rgv) = (qv(si, p[base]), gv(si, p[base])); let (wq, wgv) = (qv(si, p[base + w]), gv(si, p[base + w]));
                let f = if d == 1 { Fq(Q - 1) } else { Fq(1) };
                let lqv = ev(&[Fq(0), Fq(l1), Fq(l2)], xme_q); let lbv = ev(&[G8(0), G8(b1), G8(b2)], xme_g);
                if lqv != rq.sub(f.mul(wq)).sub(Fq(d as u32)) || lbv != rgv.add(wgv).add(G8(d)) { let m = format!("supplier {} residual check failed (bucket {}, witness {})", s + 1, bk, w); old_reject.get_or_insert(m.clone()); if bmode == "orig" { reject.get_or_insert(m); } } } }
    }
    drop(gotc);
    net.mark("bit_claims_checks");
    // ---- aggregate residual check (agg / both): coins AFTER raw shares, audits and d are stored ----
    let mut agg_note = String::new();
    if bmode != "orig" && reject.is_none() {
        let th_q: Kq = coin(net, &mut rg, "agg|theta|q", frozen, &mut log).await?;
        let th_g: Kp = coin(net, &mut rg, "agg|theta|gf", frozen, &mut log).await?;
        net.mark("bit_agg_coins");
        let tz = Instant::now();
        let (mut zq, mut zg) = (Kq::zero(), Kp::zero());
        for si in 0..sup.len() {
            let p = &perms[si]; let db = &dsup[si]; let mut k = 0usize;
            for bk in 0..mda { let base = o + bk * g;
                let (rq, rgv) = (qv(si, p[base]), gv(si, p[base]));
                for w in 1..g {
                    let d = (db[k / 8] >> (k % 8)) & 1; k += 1;
                    let (wq, wgv) = (qv(si, p[base + w]), gv(si, p[base + w]));
                    let f = if d == 1 { Fq(Q - 1) } else { Fq(1) };
                    let eq = rq.sub(f.mul(wq)).sub(Fq(d as u32));
                    let eg = rgv.add(wgv).add(G8(d));
                    let mut o2 = [0u32; 11]; o2[0] = eq.0;
                    zq = zq.mul(th_q).add(Kq(o2)); // Horner over the fixed public order (supplier, bucket, witness)
                    zg = zg.mul(th_g).add(emb_byte(eg.0));
                } } }
        let agg_ms = tz.elapsed().as_secs_f64() * 1e3;
        let mine_z = { let mut v = zq.ser(); v.extend(zg.ser()); v };
        let mut pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, mine_z.clone())).collect();
        if bfault == "zsplit" && me == 4 { if let Some(v) = pp.get_mut(&1) { let mut z2 = zq; let mut one = [0u32; 11]; one[0] = 1; z2 = z2.add(Kq(one)); let mut nv = z2.ser(); nv.extend(zg.ser()); *v = nv; } } // TEST fault: wrong Z_q to party 1 only
        net.flight_send(pp).await?; let mut zin = net.flight_recv().await?; zin.insert((me + 1) as u32, mine_z);
        let (lq_, lg_) = (Kq::ebytes(), Kp::ebytes());
        let mut shq = [Kq::zero(); NP]; let mut shg = [Kp::zero(); NP];
        for x in 0..NP { let v = &zin[&((x + 1) as u32)]; ensure!(v.len() == lq_ + lg_, "aggregate share length"); shq[x] = Kq::de(&v[..lq_])?; shg[x] = Kp::de(&v[lq_..])?; manifest.update(v); }
        let okq = recon(&shq, TD).map(|z| z == Kq::zero()).unwrap_or(false);
        let okg = recon(&shg, TD).map(|z| z == Kp::zero()).unwrap_or(false);
        if !(okq && okg) { reject.get_or_insert(format!("aggregate residual check failed (q {}, gf {})", okq, okg)); }
        net.mark("bit_agg_open");
        agg_note = format!("agg[D={},aggregate_ms={agg_ms:.1},q_ok={okq},gf_ok={okg}] ", sup.len() * mda * (g - 1));
    }
    manifest.update(&log);
    let man = manifest.finish(&format!("{}|dabit-batch", net.cctx));
    if bmode == "both" { agg_note.push_str(&format!("oracle[old_reject={},agg_reject={}] ", old_reject.is_some(), reject.is_some())); }
    let vmsg = if reject.is_none() { man.clone() } else { vec![] };
    let pp: HashMap<u32, Vec<u8>> = (0..NP).filter(|&x| x != me).map(|x| ((x + 1) as u32, vmsg.clone())).collect();
    net.flight_send(pp).await?; let mut vin = net.flight_recv().await?; vin.insert((me + 1) as u32, vmsg);
    let used = vin.values().all(|v| *v == man);
    net.mark("bit_valid");
    ensure!(used, "bit bank not usable: {:?} {}", reject, agg_note);
    // ---- global daBit: XOR of 3 retained components; q side via 2 Beaver batches on the NEW q bank; GF side linear ----
    let comp = |si: usize, b: usize| (qv(si, retained[si][b]), gv(si, retained[si][b]));
    let r1q: Vec<Fq> = (0..mda).map(|b| comp(0, b).0).collect(); let r2q: Vec<Fq> = (0..mda).map(|b| comp(1, b).0).collect(); let r3q: Vec<Fq> = (0..mda).map(|b| comp(2, b).0).collect();
    let p12 = beaver(net, me, &r1q, &r2q, &mut qbank).await?;
    let tq: Vec<Fq> = (0..mda).map(|b| r1q[b].add(r2q[b]).sub(Fq(2).mul(p12[b]))).collect();
    let pt3 = beaver(net, me, &tq, &r3q, &mut qbank).await?;
    let daq: Vec<Fq> = (0..mda).map(|b| tq[b].add(r3q[b]).sub(Fq(2).mul(pt3[b]))).collect();
    let dag: Vec<G8> = (0..mda).map(|b| comp(0, b).1.add(comp(1, b).1).add(comp(2, b).1)).collect();
    net.mark("dabit_xor");
    ensure!(qbank.next == 2 * mda, "q XOR triples not exactly consumed");
    let qx: Vec<(u32, u32, u32)> = (2 * mda..mq).map(|i| (qbank.a[i].0, qbank.b[i].0, qbank.c[i].0)).collect();
    let gf: Vec<(u8, u8, u8)> = (0..ga.len()).map(|i| (ga[i].0, gb[i].0, gc[i].0)).collect();
    let da: Vec<(u8, u32)> = (0..mda).map(|i| (dag[i].0, daq[i].0)).collect();
    let stages: Vec<String> = net.stage_bytes.iter().map(|(n, b, t, f)| format!("gen_{n}={b}B/{:.1}ms/{f}fl", t * 1e3)).collect();
    Ok(GenOut { gf, da, q: qx, note: format!("{agg_note}q_export={extra_q} bitcheck={bmode} factory_instances[q={nq},gf={ng},max_m={FCH}] bits[M={mda},g={g},O={o},raw_per_supplier={r},claim_B={clen}] {} gen_flights={} chunk_frames_sent={frames} q_triples_used={}", stages.join(" "), net.flights, qbank.next) })
}
// END FROZEN BLOCK 2
}

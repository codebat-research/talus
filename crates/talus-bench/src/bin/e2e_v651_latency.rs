//! End-to-end networked TALUS harness (ML-DSA-65, |C| = n = 5, T = 3, fixed signing subset
//! S = {1, 2, 3}). This is the harness behind the paper's measurements: `e2e_v651_tags` was used
//! for the WAN runs and `e2e_v651_latency` (the same file plus Round-1 timers and a
//! `LATENCY-R1` print line) for the localhost runs. The file names are kept as used in the paper.
//!
//! One run, per party process over a certificate-bound mTLS mesh:
//! * Offline: every member deals its own nonce contribution (uniform on [-b+1, b], b = GAMMA1/|C|)
//!   to all of C, with a per-dealer nonce input check (`--ncheck nq` with `--qmask`, as
//!   `--profile os-model` requires; `masked` and `dp` are test variants);
//!   computes A*Y; draws full-field conversion masks with a random-daBit link check and a range
//!   check; opens B'; converts on Boolean shares; computes HighBits and the BCC_F clearance test;
//!   and outputs 11-bit rows. An attempt whose clearance bit is 0 ends there.
//! * Accepted entry: context-bound row leaves, gather + echo, consume-before-reveal through a
//!   durable, fail-closed one-use ledger (`--ledger-dir`), the Round-1 reveal tagged with
//!   (sid, mu) where mu is this member's own once-captured digest of its local message
//!   (`--msg-file`), subset verification + GF(2^8) interpolation + the canonical decoder, the
//!   FIPS 204 challenge, Round-2 responses, aggregation, hints and FIPS 204 verification; then a
//!   repeat request that must be refused.
//! * `--profile os-model`: private streams are ChaCha20Rng seeded from 32 bytes of OsRng (fail
//!   closed), OsRng salts, 33-byte prefix-disjoint context tags
//!   (`TALUS-v1-coin-context-derivation\0`, `TALUS-v1-bank-context-derivation\0`) and
//!   length-prefixed context serialisations. `--profile test-deterministic` is for tests only.
//!
//! TEST-ONLY parts, disclosed:
//! * The signing key is a TRUSTED TEST KEY FIXTURE: `dealer_free_keygen` with a fixed public seed,
//!   run identically in every process. Anyone can derive the secret key from this source, so
//!   every signature this harness produces is under a publicly known key.
//! * daBits and Beaver triples come from a labelled TEST source (party 1 deals the daBits);
//!   privacy of preprocessing, malicious generation, post-quantum transport and uniform abort are
//!   NOT tested here.
//! * Cheat switches (`--cheat`, `--entry-cheat`, `--r1-cheat`, `--req-cheat`, `--alloc-cheat`,
//!   `--chunk-cheat`, `--qcheat`, `--agg-fault`, `--probe-fault`) inject faults for negative tests.
//!   Nonce cheats: n_lo (-b), n_hi (b + 1), n_wrap ((q + 1)/2; q - 1 = -1 is in range),
//!   n_badshare (one honest-point share off), n_cancel (+-(b + 1000) at dealers 4/5), n_cancelpoly
//!   (+-777 x^3 at dealers 4/5), n_maskmis (dealer 5's word mismatched).
//!   `--entry-cheat cor_nonbit`: party 3 commits early to a row whose reconstruction is a non-bit.
//!
//! Version-like strings that remain in this file (`v535`, `v593`, `V505 PARTY`, ...) are
//! domain-separation tags and output-line labels that result-parsing scripts rely on; they are
//! part of the measured behaviour and are left unchanged.

use std::collections::HashMap;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use anyhow::{anyhow, bail, ensure, Context, Result};
use clap::Parser;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};
use tokio::net::TcpListener;

use talus_bench::net_add::{share_ints_for_test, ShareInt};
use talus_bench::net_and::{deal_triples, open_bits, TripleShare};
use talus_bench::net_and_batch::bit_gt_batch;
use talus_bench::net_cef_batch::{bcc_aggregate_batch, bcc_f_lanes_batch, v503_convert_batch, v505_sigma_flags};
use talus_bench::net_config::DeploymentConfig;
use talus_bench::net_mesh::Party;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_mpc::boolean::BitShare;
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};
use talus_mpc::w1_sharing_commit::{commit_row, commit_w1_sharing};
use talus_mpc::w1_subset_verify::verify_w1_subset;
use talus_mpc::w1_row_decode::decode_reconstructed_w1_bits;
use talus_mpc::keygen::dealer_free_keygen;
use talus_mpc::nonce_ledger::{sid_from_commitment, ConsumedLedger, LedgerReject};
use talus_mpc::sign::compute_partial_response_mpc;
use talus_mpc::boolean::{bopen, gf_inv, gf_mul};
use talus_core::types::{compute_challenge_hash, ThresholdSignature};
use talus_core::mldsa::{high_bits, sample_challenge_poly};
use talus_core::sharing::lagrange_coefficient;
use sha3::{digest::{ExtendableOutput, Update, XofReader}, Shake256};


// ================= Material generator (daBits / triples, TEST source) =================
#[allow(dead_code, clippy::all)]
pub mod gen {
use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};
use anyhow::{anyhow, ensure, Result};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha3::{Digest, Sha3_256};
use serde::{Deserialize, Serialize};
use talus_bench::net_mesh::Party;
use talus_core::params::Q;
use talus_core::ring::{mod_add, mod_mul, mod_sub};
include!("v584/consts.rs");
const NP: usize = 5;
const TD: usize = 2;
const KC: usize = 3;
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

// ======================= Integration fixture =======================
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
/// bit-check mode and test fault, set once from the CLI
pub static BITCHECK: std::sync::OnceLock<(String, String)> = std::sync::OnceLock::new();
fn bitcheck() -> (String, String) { BITCHECK.get().cloned().unwrap_or(("orig".into(), "none".into())) }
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
}

// ================= In-memory TEST allocator for VERIFIED banks (explicit ids; NOT crash-durable) =================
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
// Process statistics for the measurement lines (`*_cpu_s`, `*_peak_MB`). They do not affect the
// protocol. Windows: Win32 GetProcessTimes / K32GetProcessMemoryInfo (the measured builds).
#[cfg(windows)]
#[repr(C)] struct FileTime { lo: u32, hi: u32 }
#[cfg(windows)]
#[repr(C)] struct MemCounters { cb: u32, faults: u32, peak_ws: usize, ws: usize, a: usize, b: usize, c: usize, d: usize, pf: usize, peak_pf: usize }
#[cfg(windows)]
extern "system" {
    fn GetCurrentProcess() -> isize;
    fn GetProcessTimes(h: isize, c: *mut FileTime, e: *mut FileTime, k: *mut FileTime, u: *mut FileTime) -> i32;
    fn K32GetProcessMemoryInfo(h: isize, m: *mut MemCounters, cb: u32) -> i32;
}
#[cfg(windows)]
fn cpu_s() -> f64 {
    let z = || FileTime { lo: 0, hi: 0 }; let (mut c, mut e, mut k, mut u) = (z(), z(), z(), z());
    unsafe { GetProcessTimes(GetCurrentProcess(), &mut c, &mut e, &mut k, &mut u); }
    let f = |t: &FileTime| (((t.hi as u64) << 32) | t.lo as u64) as f64 * 1e-7; f(&k) + f(&u)
}
#[cfg(windows)]
fn peak_mb() -> f64 {
    let mut m = MemCounters { cb: std::mem::size_of::<MemCounters>() as u32, faults: 0, peak_ws: 0, ws: 0, a: 0, b: 0, c: 0, d: 0, pf: 0, peak_pf: 0 };
    unsafe { K32GetProcessMemoryInfo(GetCurrentProcess(), &mut m, m.cb); } m.peak_ws as f64 / 1048576.0
}
/// Other platforms: process user + system CPU time from `/proc/self/stat` (fields 14 and 15, in
/// clock ticks of USER_HZ = 100) where it exists, else 0.0.
#[cfg(not(windows))]
fn cpu_s() -> f64 {
    let read = || -> Option<f64> {
        let s = std::fs::read_to_string("/proc/self/stat").ok()?;
        let f: Vec<&str> = s.rsplit_once(')')?.1.split_whitespace().collect();
        let (ut, st): (f64, f64) = (f.get(11)?.parse().ok()?, f.get(12)?.parse().ok()?);
        Some((ut + st) / 100.0)
    };
    read().unwrap_or(0.0)
}
/// Other platforms: peak resident set size (`VmHWM` in `/proc/self/status`) where it exists, else 0.0.
#[cfg(not(windows))]
fn peak_mb() -> f64 {
    let read = || -> Option<f64> {
        let s = std::fs::read_to_string("/proc/self/status").ok()?;
        let kb: f64 = s.lines().find(|l| l.starts_with("VmHWM:"))?.split_whitespace().nth(1)?.parse().ok()?;
        Some(kb / 1024.0)
    };
    read().unwrap_or(0.0)
}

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

#[derive(Parser, Debug)]
struct Cli {
    #[arg(long)]
    config: PathBuf,
    #[arg(long)]
    id: Option<u32>,
    #[arg(long)]
    config_sha3: String,
    #[arg(long)]
    certs_dir: PathBuf,
    #[arg(long, default_value_t = 120)]
    setup_timeout_secs: u64,
    #[arg(long, default_value_t = 16)]
    k: usize,
    /// see the module documentation
    #[arg(long, default_value = "none")]
    cheat: String,
    #[arg(long, default_value_t = false)]
    v5width: bool,
    /// Nonce input check: nq (required by --profile os-model), masked, dp (test variants)
    #[arg(long, default_value = "masked")]
    ncheck: String,
    #[arg(long, default_value_t = 32)]
    kn: usize,
    #[arg(long, default_value_t = false)]
    ncheck_only: bool,
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// none | cor_nonbit
    #[arg(long, default_value = "none")]
    entry_cheat: String,
    #[arg(long, default_value = "five")]
    mask_mode: String,
    #[arg(long, default_value = "bit")]
    gate: String,
    #[arg(long, default_value_t = false)]
    prefix: bool,
    #[arg(long, default_value = "none")]
    alloc_cheat: String,
    #[arg(long, default_value_t = 0)]
    attempt: u64,
    #[arg(long, default_value_t = 4 << 20)]
    chunk_bytes: usize,
    #[arg(long, default_value = "none")]
    chunk_cheat: String,
    #[arg(long, default_value_t = 0)]
    flight_delay_ms: u64,
    #[arg(long, default_value_t = false)]
    refill_branch_test: bool,
    #[arg(long, default_value = "orig")]
    bit_check: String,
    #[arg(long, default_value = "none")]
    agg_fault: String,
    #[arg(long, default_value_t = false)]
    qmask: bool,
    #[arg(long, default_value = "none")]
    qcheat: String,
    #[arg(long, default_value_t = 64)]
    qres: usize,
    #[arg(long, default_value_t = false)]
    qcirc_selftest: bool,
    #[arg(long, default_value = "none")]
    req_cheat: String,
    /// TEST fixture: none | tag | leaf (party 2 sends an altered Round-1 reveal)
    #[arg(long, default_value = "none")]
    r1_cheat: String,
    /// this member's OWN local message file (read once at start; the request cannot choose it)
    #[arg(long)]
    msg_file: Option<PathBuf>,
    /// root of this member's durable one-use ledger (fail-closed)
    #[arg(long)]
    ledger_dir: Option<PathBuf>,
    /// TEST: no-GEN ledger probe: open | consume
    #[arg(long)]
    ledger_probe: Option<String>,
    #[arg(long)]
    probe_sid_hex: Option<String>,
    #[arg(long)]
    probe_key_ctx_hex: Option<String>,
    #[arg(long, default_value = "1,2,3")]
    probe_quorum: String,
    /// TEST fault: none | persist-fail | kill-mid-write | kill-after-commit
    #[arg(long, default_value = "none")]
    probe_fault: String,
    /// REQUIRED: os-model | test-deterministic
    #[arg(long)]
    profile: String,
}

/// The OS/SHAKE profile is deliberately scoped to the audited full native-q path.
fn e4_validate_profile(cli: &Cli) -> Result<()> {
    if cli.profile != "os-model" || cli.ledger_probe.is_some() { return Ok(()); }
    ensure!(cli.ncheck == "nq" && cli.qmask, "os-model requires --ncheck nq --qmask; other paths contain TEST randomness");
    ensure!(cli.gate == "field" && cli.mask_mode == "dabit2" && cli.bit_check == "agg", "os-model requires --gate field --mask-mode dabit2 --bit-check agg");
    ensure!(cli.k == MlDsa65::K * N && cli.kn == MlDsa65::L * N, "os-model requires full ML-DSA-65 dimensions");
    ensure!(!cli.prefix && !cli.qcirc_selftest && !cli.ncheck_only && !cli.v5width && !cli.refill_branch_test, "os-model forbids diagnostic/fixture-only paths");
    ensure!(cli.cheat == "none" && cli.entry_cheat == "none" && cli.alloc_cheat == "none" && cli.chunk_cheat == "none" && cli.agg_fault == "none" && cli.qcheat == "none" && cli.req_cheat == "none" && cli.r1_cheat == "none" && cli.probe_fault == "none", "os-model forbids TEST fault injection");
    Ok(())
}

/// profile switch (set once in main before any draw)
static E4_OS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn e4_os() -> bool {
    E4_OS.load(std::sync::atomic::Ordering::SeqCst)
}
/// a PRIVATE stream. os-model: ChaCha20 with a full 32-byte seed from OsRng (computational CSPRNG instantiation;
/// fail closed on OS failure, no deterministic fallback). test-deterministic: the archived 64-bit TEST seed.
fn e4_rng_or(test_seed: u64) -> ChaCha20Rng {
    if e4_os() {
        ChaCha20Rng::from_rng(rand::rngs::OsRng).expect("OS RNG unavailable; fail closed (no deterministic fallback)")
    } else {
        ChaCha20Rng::seed_from_u64(test_seed)
    }
}


/// os-model: H = H' = SHAKE256; the first n output bytes (prefix semantics).
pub(crate) fn e4_shake(input: &[u8], n: usize) -> Vec<u8> {
    let mut h = Shake256::default();
    h.update(input);
    let mut o = vec![0u8; n];
    h.finalize_xof().read(&mut o);
    o
}
/// os-model: the SHAKE256 output stream of one H query (read sequentially).
pub(crate) fn e4_xof(input: &[u8]) -> impl XofReader {
    let mut h = Shake256::default();
    h.update(input);
    h.finalize_xof()
}

/// Direct expansion-stream Fisher-Yates: no SHA3/ChaCha reseeding of a short public coin.
fn e4_shuffle<R: XofReader>(rd: &mut R, size: usize) -> Vec<usize> {
    let mut p: Vec<usize> = (0..size).collect();
    for i in (1..size).rev() {
        let top = u64::try_from(i).expect("shuffle size exceeds u64");
        let bits = 64 - top.leading_zeros();
        let nbytes = ((bits + 7) / 8) as usize;
        let mask = u64::MAX >> (64 - bits);
        let j = loop {
            let mut b = [0u8; 8];
            rd.read(&mut b[..nbytes]);
            let x = u64::from_le_bytes(b) & mask;
            if x <= top { break usize::try_from(x).expect("shuffle index exceeds usize"); }
        };
        p.swap(i, j);
    }
    p
}
fn e4_public_permutations(input: &[u8], suppliers: usize, size: usize) -> Vec<Vec<usize>> {
    // re-evaluates the SAME 213-byte expansion input (not a new distinct H input)
    e4_count(&E4Q_PERM_REEVAL);
    let mut rd = e4_xof(input);
    // First 30 bytes were used for the existing Kp coin/header. Use independent suffix bytes.
    let mut prefix = [0u8; 30];
    rd.read(&mut prefix);
    (0..suppliers).map(|_| e4_shuffle(&mut rd, size)).collect()
}
/// a 32-byte context from an existing context string. The paper does not specify ctx_B; this is ONE extra
/// SHAKE256 evaluation per use, NOT in the paper's query ledger (recorded as an open item).
/// per-role counters of SHAKE256 evaluations in os-model (printed; used for the query-ledger delta).
pub(crate) static E4Q_CTX: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_COM: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_EXP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_PERM_REEVAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_VALID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) fn e4_count(c: &std::sync::atomic::AtomicU64) {
    c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
}
fn e4_counts() -> String {
    let g = |c: &std::sync::atomic::AtomicU64| c.load(std::sync::atomic::Ordering::SeqCst);
    format!("e4q[ctx={},com_evals={},exp={},perm_reeval={},valid={}]", g(&E4Q_CTX), g(&E4Q_COM), g(&E4Q_EXP), g(&E4Q_PERM_REEVAL), g(&E4Q_VALID))
}
/// ctx_B from TWO components, each LE64-length-prefixed (injective; replaces the ambiguous "cc|ctx" join).
/// Still ONE extra SHAKE256 evaluation per distinct context, outside the paper's current query ledger (counted).
pub(crate) fn e4_ctx32_2(tag: &[u8], a: &str, b: &str) -> [u8; 32] {
    let mut i = tag.to_vec();
    for s in [a, b] {
        i.extend_from_slice(&(s.len() as u64).to_le_bytes());
        i.extend_from_slice(s.as_bytes());
    }
    e4_count(&E4Q_CTX);
    let v = e4_shake(&i, 32);
    let mut o = [0u8; 32];
    o.copy_from_slice(&v);
    o
}
pub(crate) fn e4_ctx32(tag: &[u8], s: &str) -> [u8; 32] {
    e4_count(&E4Q_CTX);
    let mut i = tag.to_vec();
    i.extend_from_slice(&(s.len() as u64).to_le_bytes());
    i.extend_from_slice(s.as_bytes());
    let v = e4_shake(&i, 32);
    let mut o = [0u8; 32];
    o.copy_from_slice(&v);
    o
}
/// VALID manifest accumulator. test-deterministic: SHA3-256 of the concatenation (byte-identical to the archived
/// streaming hash). os-model: SHAKE256("TALUS-bank-valid-digest\0" (24 B) || ctx_B || len(M) (8 B LE) || M), 32 bytes.
pub(crate) struct E4Manifest {
    buf: Vec<u8>,
}
impl E4Manifest {
    pub(crate) fn new() -> Self {
        E4Manifest { buf: Vec::new() }
    }
    pub(crate) fn update(&mut self, b: impl AsRef<[u8]>) {
        // os-model: canonical M(B) = sequence of LE64-length-framed components (injective);
        // test-deterministic: raw concatenation (byte-compatible with the archived SHA3 manifest)
        if e4_os() {
            self.buf.extend_from_slice(&(b.as_ref().len() as u64).to_le_bytes());
        }
        self.buf.extend_from_slice(b.as_ref());
    }
    pub(crate) fn finish(&self, bank_ctx: &str) -> Vec<u8> {
        if e4_os() {
            let ctx_b = e4_ctx32(b"TALUS-v1-bank-context-derivation\x00", bank_ctx);
            let mut i = b"TALUS-bank-valid-digest\x00".to_vec();
            assert_eq!(i.len(), 24, "VALID tag length");
            i.extend_from_slice(&ctx_b);
            i.extend_from_slice(&(self.buf.len() as u64).to_le_bytes());
            i.extend_from_slice(&self.buf);
            e4_count(&E4Q_VALID);
            e4_shake(&i, 32)
        } else {
            let mut h = sha3::Sha3_256::default();
            sha3::Digest::update(&mut h, &self.buf);
            sha3::Digest::finalize(h).to_vec()
        }
    }
}

const BCC_N: usize = 137;
const RANGE_PER_WORD: usize = 69;
const V5_ROW_BITS: usize = 11;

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
struct WireBitV504 {
    x: u8,
    value: u8,
}

const CHEATS: &[&str] = &["none", "link", "nonbit", "badpoly", "badarith", "cancel", "cancelpoly", "badpoint", "alias", "n_lo", "n_hi", "n_wrap", "n_badshare", "n_cancel", "n_cancelpoly", "n_maskmis", "n_qbit2", "n_qbitm1"];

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
    if diff == q as i64 - 1 { (0, r0 - 1) } else { ((diff / alpha as i64) as u64, r0) }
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
    if pts[t..].iter().all(|&(x, y)| interp(&base, x, q) == y) { Some(interp(&base, 0, q)) } else { None }
}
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

/// Random-daBit link check of `words` (this party's Boolean shares, one word per entry) against the
/// arithmetic shares `arith` (one per word). daBits come from the TRUSTED TEST SOURCE party 1 on
/// `dab_round` (fresh seed per call; never reused). Order of the opened residuals = order of `words`.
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
    ensure!(arith.len() == nw && words.iter().all(|w| w.len() == width), "link_check: shape");
    let nb = nw * width;
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let _ = (seed, dab_round, peers, n);
    let (dab_bool, dab_ar) = alloc_dabits(&format!("{tag}_link"), me, nb)?; // VERIFIED daBit bank (was TEST dealer)
    ensure!(dab_bool.len() == nb && dab_ar.len() == nb, "daBit allocation shape");
    mark(stage, &format!("{tag}_dabit_bank_alloc"), t0, b0, party);
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let e_sh: Vec<BitShare> = (0..nb).map(|x| BitShare { x: me, value: words[x / width][x % width].value ^ dab_bool[x] }).collect();
    let e = match open_bits(party, round_base, &e_sh, t).await {
        Ok(v) => v,
        Err(err) => {
            mark(stage, &format!("{tag}_e_open"), t0, b0, party);
            return Ok(Some(("ABORT".into(), format!("stage={tag}_e_open reason=[{err:#}]"))));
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
            return Ok(Some(("ABORT".into(), format!("stage={tag}_residual_open reason=[{e}]"))));
        }
    };
    mark(stage, &format!("{tag}_residual_open"), t0, b0, party);
    let bad: Vec<usize> = (0..nw).filter(|&w| opened[w] != 0).collect();
    if !bad.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage={tag}_link nonzero_residual_words={bad:?}"))));
    }
    Ok(None)
}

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
    cheat: &str,
    stage: &mut Vec<String>,
) -> Result<Detect> {
    let idx = (id - 1) as usize;
    let nw = kn * n;
    let alpha = MlDsa65::ALPHA;
    // (i) masks for this party's own lanes
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut mrng = ChaCha20Rng::seed_from_u64(0x505_A5C0 ^ (seed << 24) ^ ((id as u64) << 8));
    let r_val: Vec<u64> = (0..kn).map(|_| mrng.gen_range(0..q)).collect();
    let mut r_word = r_val.clone();
    if id == 5 && cheat == "n_maskmis" {
        r_word[0] = (r_val[0] + alpha) % q;
    }
    let mut arng = ChaCha20Rng::seed_from_u64(mrng.gen());
    let mut brng = ChaCha20Rng::seed_from_u64(mrng.gen());
    let ar: Vec<Vec<u64>> = r_val.iter().map(|&v| shamir(v, t, n, q, &mut arng)).collect();
    let bs = share_ints_for_test(&r_word, 23, t, n, &mut brng);
    let mk = |p: usize| Deal { bits: bs[p].iter().flat_map(|w| w.iter().map(|b| b.value)).collect(), arith: (0..kn).map(|j| ar[j][p] as u32).collect() };
    for &j in peers {
        party.send_to(11, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Deal> = party.recv_round(11, peers).await.context("recv nonce-check masks")?;
    deals.insert(id, mk(idx));
    let mut words: Vec<Vec<BitShare>> = Vec::with_capacity(nw);
    let mut marith: Vec<u64> = Vec::with_capacity(nw);
    for w in 0..nw {
        let (j, d) = (w / n, (w % n + 1) as u32);
        let dl = deals.get(&d).ok_or_else(|| anyhow!("missing mask deal {d}"))?;
        ensure!(dl.bits.len() == 23 * kn && dl.arith.len() == kn, "mask deal {d} shape");
        words.push((0..23).map(|i| BitShare { x: me, value: dl.bits[j * 23 + i] }).collect());
        marith.push(dl.arith[j] as u64 % q);
    }
    mark(stage, "nmask_deal", t0, b0, party);
    // (ii) link check of the masks
    if let Some(d) = link_check(party, id, me, t, n, q, peers, &words, &marith, 23, 12, 600_000, 0x505_DAB0 ^ seed, stage, "nlink").await? {
        return Ok(Some(d));
    }
    // (iii) mask range check
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let rtri: Vec<Vec<TripleShare>> = (0..nw)
        .map(|w| deal_triples(RANGE_PER_WORD, t, n, &mut ChaCha20Rng::seed_from_u64(0x505_4A60 ^ (seed << 32) ^ w as u64)).map(|mut v| v.swap_remove(idx)))
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let flags = bit_gt_batch(party, 800_000, &words, &vec![q - 1; nw], &rsl, t).await?;
    let fo = match open_bits(party, 900_000, &flags, t).await {
        Ok(v) => v,
        Err(err) => return Ok(Some(("ABORT".into(), format!("stage=nmask_range_flags reason=[{err:#}]")))),
    };
    mark(stage, "nmask_range", t0, b0, party);
    let fl: Vec<(usize, usize)> = (0..nw).filter(|&w| fo[w] == 1).map(|w| (w / n, w % n + 1)).collect();
    if !fl.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=nmask_range flagged={fl:?}"))));
    }
    // (iv) checked opening of beta = g + (b - 1) + R
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let bsh: Vec<u32> = (0..nw).map(|w| ((gsh[w] + bnd - 1 + marith[w]) % q) as u32).collect();
    let beta = match open_packed(party, id, t, &bsh, 13).await? {
        Ok(v) => v,
        Err(e) => {
            mark(stage, "beta_open", t0, b0, party);
            return Ok(Some(("ABORT".into(), format!("stage=beta_open reason=[{e}]"))));
        }
    };
    mark(stage, "beta_open", t0, b0, party);
    // (v) sigma and the range flag
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let stri: Vec<Vec<TripleShare>> = (0..nw)
        .map(|w| deal_triples(161, t, n, &mut ChaCha20Rng::seed_from_u64(0x505_5160 ^ (seed << 32) ^ w as u64)).map(|mut v| v.swap_remove(idx)))
        .collect::<Result<_>>()?;
    let ssl: Vec<&[TripleShare]> = stri.iter().map(|v| v.as_slice()).collect();
    let (sflag, _) = v505_sigma_flags(party, 1_000_000, &words, &beta, q, 2 * bnd - 1, &ssl, t).await?;
    let so = match open_bits(party, 2_000_000, &sflag, t).await {
        Ok(v) => v,
        Err(err) => return Ok(Some(("ABORT".into(), format!("stage=sigma_flags reason=[{err:#}]")))),
    };
    mark(stage, "sigma_range", t0, b0, party);
    let sf: Vec<(usize, usize)> = (0..nw).filter(|&w| so[w] == 1).map(|w| (w / n, w % n + 1)).collect();
    if !sf.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=sigma_range flagged={sf:?}"))));
    }
    Ok(None)
}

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

/// F_q lane engine. A wire is either public in every lane (P) or a share vector (S). Linear operations are local;
/// a product of two S wires is one Beaver product per lane with its OWN allocated triple (consumed in order, never
/// reused). With `party = None` products are evaluated in the clear (dry sizing / self-test on the SAME gadget code).
mod qe {
    use anyhow::{anyhow, bail, ensure, Result};
    use talus_bench::net_mesh::Party;
    pub const QM: u64 = 8380417;
    #[derive(Clone, Debug)]
    pub enum W { P(Vec<u64>), S(Vec<u64>) }
    pub type WI = Vec<W>;
    pub fn lane(w: &W, j: usize) -> u64 { match w { W::P(v) | W::S(v) => v[j] } }
    pub fn lanes(w: &W) -> Vec<u64> { match w { W::P(v) | W::S(v) => v.clone() } }
    pub struct Eng<'a> { pub party: Option<&'a Party>, pub id: u32, pub t: usize, pub k: usize, pub tri: Vec<(u32, u32, u32)>, pub ti: usize, pub round: u64, pub rounds: u64, pub prods: usize }
    impl<'a> Eng<'a> {
        pub fn new(party: Option<&'a Party>, id: u32, t: usize, k: usize, tri: Vec<(u32, u32, u32)>, round: u64) -> Self { Eng { party, id, t, k, tri, ti: 0, round, rounds: 0, prods: 0 } }
        pub fn konst(&self, b: u64) -> W { W::P(vec![b % QM; self.k]) }
        /// sum of c_i * w_i + c0 (public lanes enter as constants: the constant polynomial)
        pub fn comb(&self, terms: &[(u64, &W)], c0: u64) -> W {
            let all_p = terms.iter().all(|(_, w)| matches!(w, W::P(_)));
            let v: Vec<u64> = (0..self.k).map(|j| { let mut acc = c0 % QM; for (c, w) in terms { acc = (acc + (c % QM) * (lane(w, j) % QM)) % QM; } acc }).collect();
            if all_p { W::P(v) } else { W::S(v) }
        }
        pub fn not(&self, a: &W) -> W { self.comb(&[(QM - 1, a)], 1) }
        pub async fn mul_many(&mut self, pairs: &[(&W, &W)]) -> Result<Vec<W>> {
            let k = self.k;
            let mut out: Vec<Option<W>> = vec![None; pairs.len()];
            let (mut idx, mut xs, mut ys) = (vec![], vec![], vec![]);
            for (g, (a, b)) in pairs.iter().enumerate() {
                ensure!(lanes(a).len() == k && lanes(b).len() == k, "qe: lane count");
                match (a, b) {
                    (W::P(x), W::P(y)) => out[g] = Some(W::P((0..k).map(|j| x[j] % QM * (y[j] % QM) % QM).collect())),
                    (W::P(p), W::S(s)) | (W::S(s), W::P(p)) => out[g] = Some(W::S((0..k).map(|j| p[j] % QM * (s[j] % QM) % QM).collect())),
                    (W::S(x), W::S(y)) => { idx.push(g); xs.extend_from_slice(x); ys.extend_from_slice(y); }
                }
            }
            if !idx.is_empty() {
                let n = idx.len() * k;
                let z: Vec<u64> = match self.party {
                    None => (0..n).map(|i| xs[i] % QM * (ys[i] % QM) % QM).collect(),
                    Some(p) => {
                        ensure!(self.ti + n <= self.tri.len(), "qe: triple slice exhausted ({} + {} > {})", self.ti, n, self.tri.len());
                        let r = super::beaver_q(p, self.id, self.t, QM, &xs, &ys, &self.tri[self.ti..self.ti + n], self.round).await?;
                        r.map_err(|e| anyhow!("qe: checked Beaver opening failed at round {}: {e}", self.round))?
                    }
                };
                self.ti += n; self.round += 1; self.rounds += 1; self.prods += idx.len();
                for (m, &g) in idx.iter().enumerate() { out[g] = Some(W::S(z[m * k..(m + 1) * k].to_vec())); }
            }
            Ok(out.into_iter().map(|o| o.unwrap()).collect())
        }
        pub async fn mul(&mut self, a: &W, b: &W) -> Result<W> { Ok(self.mul_many(&[(a, b)]).await?.remove(0)) }
        pub async fn xor(&mut self, a: &W, b: &W) -> Result<W> { let ab = self.mul(a, b).await?; Ok(self.comb(&[(1, a), (1, b), (QM - 2, &ab)], 0)) }
        /// full adder: ab and cin*(a^b) are the two products; sum = a^b^cin reuses cin*(a^b); carry = ab + cin(a^b)
        /// (exclusive: ab = 1 forces a^b = 0).
        pub async fn full_adder(&mut self, a: &W, b: &W, cin: &W) -> Result<(W, W)> {
            let ab = self.mul(a, b).await?;
            let axb = self.comb(&[(1, a), (1, b), (QM - 2, &ab)], 0);
            let cab = self.mul(cin, &axb).await?;
            let sum = self.comb(&[(1, &axb), (1, cin), (QM - 2, &cab)], 0);
            let carry = self.comb(&[(1, &ab), (1, &cab)], 0);
            Ok((sum, carry))
        }
        pub async fn add_bits(&mut self, x: &WI, y: &WI) -> Result<WI> {
            let zero = self.konst(0); let len = x.len().max(y.len());
            let mut carry = zero.clone(); let mut out = Vec::with_capacity(len + 1);
            for i in 0..len {
                let xi = x.get(i).cloned().unwrap_or_else(|| zero.clone()); let yi = y.get(i).cloned().unwrap_or_else(|| zero.clone());
                let (s, c) = self.full_adder(&xi, &yi, &carry).await?; out.push(s); carry = c;
            }
            out.push(carry); Ok(out)
        }
        pub async fn sum_tree(&mut self, values: &[WI]) -> Result<WI> {
            if values.is_empty() { bail!("sum_tree: empty input"); }
            let mut layer: Vec<WI> = values.to_vec();
            while layer.len() > 1 {
                let mut next: Vec<WI> = Vec::with_capacity(layer.len().div_ceil(2)); let mut i = 0;
                while i < layer.len() { if i + 1 < layer.len() { next.push(self.add_bits(&layer[i], &layer[i + 1]).await?); i += 2; } else { next.push(layer[i].clone()); i += 1; } }
                layer = next;
            }
            Ok(layer.into_iter().next().unwrap())
        }
        /// full subtractor: p1 = y*bin, p2 = x*(y^bin); diff = x^y^bin; borrow = (~x)(y^bin) + y*bin (exclusive).
        pub async fn full_subtractor(&mut self, x: &W, y: &W, bin: &W) -> Result<(W, W)> {
            let p1 = self.mul(y, bin).await?;
            let yb = self.comb(&[(1, y), (1, bin), (QM - 2, &p1)], 0);
            let p2 = self.mul(x, &yb).await?;
            let diff = self.comb(&[(1, x), (1, &yb), (QM - 2, &p2)], 0);
            let borrow = self.comb(&[(1, &yb), (QM - 1, &p2), (1, &p1)], 0);
            Ok((diff, borrow))
        }
        pub async fn sub_borrow(&mut self, x: &WI, y: &WI) -> Result<(WI, W)> {
            let zero = self.konst(0); let len = x.len().max(y.len());
            let mut borrow = zero.clone(); let mut diff = Vec::with_capacity(len);
            for i in 0..len {
                let xi = x.get(i).cloned().unwrap_or_else(|| zero.clone()); let yi = y.get(i).cloned().unwrap_or_else(|| zero.clone());
                let (d, b) = self.full_subtractor(&xi, &yi, &borrow).await?; diff.push(d); borrow = b;
            }
            Ok((diff, borrow))
        }
        pub async fn sub_bits(&mut self, x: &WI, y: &WI) -> Result<WI> { Ok(self.sub_borrow(x, y).await?.0) }
        pub async fn mul_const(&mut self, q: &WI, kc: u64) -> Result<WI> {
            let zero = self.konst(0); let mut terms: Vec<WI> = Vec::new();
            for (i, qbit) in q.iter().enumerate() {
                let ki = (kc as u128) << i; if ki == 0 { continue; }
                let width = 128 - ki.leading_zeros() as usize;
                terms.push((0..width).map(|j| if (ki >> j) & 1 == 1 { qbit.clone() } else { zero.clone() }).collect());
            }
            if terms.is_empty() { return Ok(vec![zero]); }
            self.sum_tree(&terms).await
        }
        /// \[v > bound\] on 0/1 lanes: eq_j = v_j (bound bit 1) or 1 - v_j (bound bit 0); P_i = prod_{j>i} eq_j;
        /// flag = sum over bound bits c_i = 0 of (P_i - P_{i-1}) (= v_i P_i; exclusive events).
        pub async fn bit_gt(&mut self, v: &WI, bound: u64) -> Result<W> {
            let l = v.len();
            ensure!((1..=63).contains(&l) && (bound >> l) == 0, "bit_gt: bound {bound} does not fit {l} bits");
            let cb: Vec<u64> = (0..l).map(|i| (bound >> i) & 1).collect();
            let zeros: Vec<usize> = (0..l).filter(|&i| cb[i] == 0).collect();
            if zeros.is_empty() { return Ok(self.konst(0)); }
            let lowest = *zeros.iter().min().unwrap() as i64;
            let mut pf: Vec<Option<W>> = vec![None; l + 1]; // pf[i + 1] = P_i
            pf[l] = Some(self.konst(1));
            let mut i = l as i64 - 2;
            while i >= lowest - 1 {
                let prev = pf[(i + 2) as usize].clone().unwrap();
                let jj = (i + 1) as usize;
                let e = if cb[jj] == 1 { v[jj].clone() } else { self.not(&v[jj]) };
                pf[(i + 1) as usize] = Some(self.mul(&prev, &e).await?);
                i -= 1;
            }
            let mut terms: Vec<(u64, W)> = vec![];
            for &zi in &zeros { terms.push((1, pf[zi + 1].clone().unwrap())); terms.push((QM - 1, pf[zi].clone().unwrap())); }
            let tr: Vec<(u64, &W)> = terms.iter().map(|(c, w)| (*c, w)).collect();
            Ok(self.comb(&tr, 0))
        }
        pub async fn geq_const(&mut self, v: &WI, c: u64) -> Result<W> { if c == 0 { return Ok(self.konst(1)); } self.bit_gt(v, c - 1).await }
        pub async fn sub_mod_q(&mut self, a: &WI, r: &WI) -> Result<WI> {
            ensure!(a.len() == 23 && r.len() == 23, "sub_mod_q: 23-bit words");
            let (d, borrow) = self.sub_borrow(a, r).await?;
            let corr = self.mul_const(&vec![borrow], 8191).await?;
            let w = self.sub_bits(&d, &corr).await?;
            Ok(w[..23].to_vec())
        }
        pub async fn decompose(&mut self, w: &WI, gamma2: u64) -> Result<(WI, WI)> {
            ensure!(w.len() == 23, "decompose: 23-bit word");
            let s = w[..9].to_vec(); let v = w[9..19].to_vec(); let u = w[19..23].to_vec();
            let uv = self.add_bits(&u, &v).await?;
            let e = self.geq_const(&uv, 1023).await?;
            let qt = self.add_bits(&u, &vec![e.clone()]).await?;
            let ce = self.mul_const(&vec![e], 1023).await?;
            let rho = self.sub_bits(&uv, &ce).await?;
            let mut x = s; x.extend_from_slice(&rho[..10]);
            let delta = self.bit_gt(&x, gamma2).await?;
            let hb = self.add_bits(&qt, &vec![delta]).await?;
            Ok((hb[..4].to_vec(), x))
        }
        pub async fn convert(&mut self, bpub: &WI, r: &WI, gamma2: u64) -> Result<(WI, WI)> { let cur = self.sub_mod_q(bpub, r).await?; self.decompose(&cur, gamma2).await }
        pub async fn and_tree(&mut self, bits: &[W]) -> Result<W> {
            let mut layer = bits.to_vec();
            while layer.len() > 1 {
                let pairs: Vec<(W, W)> = layer.chunks(2).filter(|c| c.len() == 2).map(|c| (c[0].clone(), c[1].clone())).collect();
                let odd = if layer.len() % 2 == 1 { Some(layer[layer.len() - 1].clone()) } else { None };
                let refs: Vec<(&W, &W)> = pairs.iter().map(|(a, b)| (a, b)).collect();
                let mut next = self.mul_many(&refs).await?;
                if let Some(o) = odd { next.push(o); }
                layer = next;
            }
            Ok(layer.into_iter().next().unwrap())
        }
        /// BCC_F per lane (mechanical port of bcc_f_lanes_batch): lo = [x < g2 - b], hi = [x > g2 + b], pass_c = lo ^ hi,
        /// fix = [x = g2 + b + 1] AND [w1 = 0], result pass_c ^ (pass_c AND fix).
        pub async fn bcc_f(&mut self, x: &WI, w1: &WI, gamma2: u64, beta: u64) -> Result<W> {
            let lx = x.len();
            let ge = self.geq_const(x, gamma2 - beta).await?; let lo = self.not(&ge);
            let hi = self.geq_const(x, gamma2 + beta + 1).await?;
            let pass_c = self.xor(&lo, &hi).await?;
            let c = gamma2 + beta + 1;
            if lx < 64 && (c >> lx) != 0 { return Ok(pass_c); }
            let mut bits: Vec<W> = vec![];
            for (i, b) in x.iter().enumerate() { bits.push(if (c >> i) & 1 == 1 { b.clone() } else { self.not(b) }); }
            for b in w1 { bits.push(self.not(b)); }
            let fix = self.and_tree(&bits).await?;
            let both = self.mul(&pass_c, &fix).await?;
            self.xor(&pass_c, &both).await
        }
        /// AND of all lane values (accept), one product layer per round, triples from this engine's slice.
        pub async fn and_lanes(&mut self, v: Vec<u64>) -> Result<u64> {
            let mut layer = v;
            while layer.len() > 1 {
                let np = layer.len() / 2;
                let xs: Vec<u64> = (0..np).map(|g| layer[2 * g]).collect(); let ys: Vec<u64> = (0..np).map(|g| layer[2 * g + 1]).collect();
                let z: Vec<u64> = match self.party {
                    None => (0..np).map(|g| xs[g] * ys[g] % QM).collect(),
                    Some(p) => {
                        ensure!(self.ti + np <= self.tri.len(), "qe: tree slice exhausted");
                        let r = super::beaver_q(p, self.id, self.t, QM, &xs, &ys, &self.tri[self.ti..self.ti + np], self.round).await?;
                        r.map_err(|e| anyhow!("qe: tree opening failed: {e}"))?
                    }
                };
                self.ti += np; self.round += 1; self.rounds += 1; self.prods += np;
                let mut next = z; if layer.len() % 2 == 1 { next.push(layer[layer.len() - 1]); } layer = next;
            }
            Ok(layer[0])
        }
    }
}

fn q_mpow(mut b: u64, mut e: u64, m: u64) -> u64 { let mut r = 1u64; b %= m; while e > 0 { if e & 1 == 1 { r = (r as u128 * b as u128 % m as u128) as u64; } b = (b as u128 * b as u128 % m as u128) as u64; e >>= 1; } r }
/// Tonelli-Shanks square root mod the prime q; None for a non-square.
fn q_sqrt(a: u64, q: u64) -> Option<u64> {
    let a = a % q;
    if a == 0 { return Some(0); }
    if q_mpow(a, (q - 1) / 2, q) != 1 { return None; }
    let (mut s, mut qq) = (0u32, q - 1); while qq % 2 == 0 { qq /= 2; s += 1; }
    let mut z = 2u64; while q_mpow(z, (q - 1) / 2, q) != q - 1 { z += 1; }
    let (mut m, mut c, mut tt, mut r) = (s, q_mpow(z, qq, q), q_mpow(a, qq, q), q_mpow(a, (qq + 1) / 2, q));
    while tt != 1 {
        let (mut i, mut t2) = (0u32, tt);
        while t2 != 1 { t2 = (t2 as u128 * t2 as u128 % q as u128) as u64; i += 1; if i == m { return None; } }
        let b = q_mpow(c, 1u64 << (m - i - 1), q);
        m = i; c = (b as u128 * b as u128 % q as u128) as u64; tt = (tt as u128 * c as u128 % q as u128) as u64; r = (r as u128 * b as u128 % q as u128) as u64;
    }
    Some(r)
}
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
#[allow(clippy::too_many_arguments)]
async fn q_square_open(party: &Party, id: u32, t: usize, q: u64, r: &[u64], sq: &[(u32, u32, u32)], rnd: &mut u64, qcheat: &str) -> Result<Vec<u64>> {
    let r2 = beaver_q(party, id, t, q, r, r, sq, *rnd).await?.map_err(|e| anyhow!("stage=qbit_square_de reason=[{e}]"))?;
    *rnd += 1;
    let mut sh: Vec<u32> = r2.iter().map(|&v| v as u32).collect();
    if id == 5 && qcheat == "q_sqbad" && *rnd < 1_500_000_002 { sh[0] = ((sh[0] as u64 + 1) % q) as u32; } // TEST fault: malformed square share
    let s = open_packed(party, id, t, &sh, *rnd).await?.map_err(|e| anyhow!("stage=qbit_square_open reason=[{e}]"))?;
    *rnd += 1;
    Ok(s)
}
/// nb native-F_q random bits: r = a of a fresh source triple (whole tuple consumed), s = r^2 by an independent square
/// triple and opened; zero squares retried per bit; b = (1 + r/t)/2 with t the smaller public root (local on shares).
#[allow(clippy::too_many_arguments)]
async fn q_rand_bits(party: &Party, id: u32, idx: usize, me: u8, t: usize, q: u64, nb: usize, tag: &str, rnd: &mut u64, qcheat: &str, notes: &mut Vec<String>) -> Result<Vec<u64>> {
    let planned = tag == "r0"; // later mask rounds are q-native refills from the reserve
    let src = q_take(party, idx, me, &format!("mbit_src_{tag}"), nb, !planned, notes).await?;
    let sq = q_take(party, idx, me, &format!("mbit_sq_{tag}"), nb, !planned, notes).await?;
    let mut r: Vec<u64> = src.iter().map(|x| x.0 as u64 % q).collect(); // b and c of the source tuple are discarded
    let mut s = q_square_open(party, id, t, q, &r, &sq, rnd, qcheat).await?;
    if qcheat == "q_s0" && tag == "r0" { s[0] = 0; } // TEST fixture (all parties): force the zero-square retry branch on bit 0
    if qcheat == "q_nonsq" && tag == "r0" { let mut z = 2u64; while q_mpow(z, (q - 1) / 2, q) != q - 1 { z += 1; } s[1] = s[1] * z % q; } // TEST fixture: non-square
    let (mut retries, mut pass) = (0usize, 0usize);
    loop {
        let zs: Vec<usize> = (0..nb).filter(|&i| s[i] == 0).collect();
        if zs.is_empty() { break; }
        let m = zs.len();
        let src2 = q_take(party, idx, me, &format!("mbit_retry_src_{tag}_{pass}"), m, true, notes).await?;
        let sq2 = q_take(party, idx, me, &format!("mbit_retry_sq_{tag}_{pass}"), m, true, notes).await?;
        let r2: Vec<u64> = src2.iter().map(|x| x.0 as u64 % q).collect();
        let s2 = q_square_open(party, id, t, q, &r2, &sq2, rnd, qcheat).await?;
        for (u, &i) in zs.iter().enumerate() { r[i] = r2[u]; s[i] = s2[u]; }
        retries += m; pass += 1;
    }
    let inv2 = (q + 1) / 2;
    let mut b = Vec::with_capacity(nb);
    for i in 0..nb {
        let mut tt = q_sqrt(s[i], q).ok_or_else(|| anyhow!("stage=qbit_nonsquare: opened square is not a square mod q (abort)"))?;
        if tt > q - tt { tt = q - tt; }
        let tinv = q_mpow(tt, q - 2, q);
        b.push(inv2 * ((1 + r[i] * tinv % q) % q) % q);
    }
    notes.push(format!("qbits_{tag}[n={nb},zero_retries={retries},retry_passes={pass}]"));
    Ok(b)
}
/// native-F_q masks: two candidates of 23 bits per pending coordinate; F_q flag [R > q-1] opened; first passing
/// candidate kept; a coordinate whose two candidates fail takes two fresh candidates (q-native refill from the reserve,
/// lazy fallback). Rejected / unused candidates are discarded and never reach B'. 8 rounds is a TEST stop, not a cap.
#[allow(clippy::too_many_arguments)]
async fn q_masks(party: &Party, id: u32, idx: usize, me: u8, t: usize, k: usize, q: u64, pr: usize, qcheat: &str, stage: &mut Vec<String>) -> Result<(Vec<Vec<u64>>, Vec<u64>)> {
    let width = 23usize;
    let mut sel: Vec<Option<Vec<u64>>> = vec![None; k];
    let mut pending: Vec<usize> = (0..k).collect();
    let (mut raw, mut rej, mut round) = (0usize, 0usize, 0u64);
    let mut rnd = 1_500_000_000u64;
    let mut notes: Vec<String> = vec![];
    while !pending.is_empty() {
        ensure!(round < 8, "qmask: refill rounds exceeded the TEST stop");
        let nc = 2 * pending.len(); let nb = nc * width;
        let (t0, b0) = (Instant::now(), party.bytes_sent());
        let bits = q_rand_bits(party, id, idx, me, t, q, nb, &format!("r{round}"), &mut rnd, qcheat, &mut notes).await?;
        mark(stage, &format!("qmask_bits_r{round}"), t0, b0, party);
        let (t0, b0) = (Instant::now(), party.bytes_sent());
        let tri = q_take(party, idx, me, &format!("qmask_range_r{round}"), nc * pr, round > 0, &mut notes).await?;
        let mut e = qe::Eng::new(Some(party), id, t, nc, tri, 1_600_000_000 + round * 1_000_000);
        let word: qe::WI = (0..width).map(|i| qe::W::S((0..nc).map(|c| bits[c * width + i]).collect())).collect();
        let fl = e.bit_gt(&word, q - 1).await?;
        ensure!(e.ti == e.tri.len(), "qmask range slice not exactly consumed ({} of {})", e.ti, e.tri.len());
        let flsh: Vec<u32> = qe::lanes(&fl).iter().map(|&v| v as u32).collect();
        let fo = open_packed(party, id, t, &flsh, 1_600_000_000 + round * 1_000_000 + 500_000).await?.map_err(|e| anyhow!("stage=qmask_flag_open reason=[{e}]"))?;
        ensure!(fo.iter().all(|&f| f <= 1), "mask flag not a bit");
        mark(stage, &format!("qmask_range_r{round}[products_per_word={pr}]"), t0, b0, party);
        raw += nc;
        let mut next = vec![];
        for (pi, &j) in pending.iter().enumerate() {
            let (c0, c1) = (2 * pi, 2 * pi + 1);
            rej += (fo[c0] == 1) as usize + (fo[c1] == 1) as usize;
            let forced = qcheat == "q_mref" && round == 0 && pi == 0; // TEST branch: this coordinate is sent to the refill path
            let pick = if forced { None } else if fo[c0] == 0 { Some(c0) } else if fo[c1] == 0 { Some(c1) } else { None };
            match pick { Some(c) => sel[j] = Some(bits[c * width..(c + 1) * width].to_vec()), None => next.push(j) }
        }
        pending = next; round += 1;
    }
    stage.push(format!("qmask_raw_candidates={raw} qmask_rejected={rej} qmask_rounds={round} {}", notes.join(" ")));
    let sel: Vec<Vec<u64>> = sel.into_iter().map(|w| w.expect("selected")).collect();
    let rq: Vec<u64> = sel.iter().map(|w| (0..width).fold(0u64, |a, i| (a + (w[i] << i) % q) % q)).collect();
    Ok((sel, rq))
}
/// dry sizing on the SAME gadget code: (products per range word, products per conversion+BCC lane)
async fn q_sizes(gamma2: u64, beta: u64) -> Result<(usize, usize)> {
    let q = 8380417u64;
    let word: qe::WI = (0..23).map(|_| qe::W::S(vec![0])).collect();
    let mut e = qe::Eng::new(None, 0, 3, 1, vec![], 0);
    let _ = e.bit_gt(&word, q - 1).await?;
    let mut e2 = qe::Eng::new(None, 0, 3, 1, vec![], 0);
    let bpub: qe::WI = (0..23).map(|_| qe::W::P(vec![0])).collect();
    let (hb, x) = e2.convert(&bpub, &word, gamma2).await?;
    let _ = e2.bcc_f(&x, &hb, gamma2, beta).await?;
    Ok((e.prods, e2.prods))
}
/// cleartext self-test of the SAME engine code against independent FIPS functions (boundary + random values)
async fn q_selftest() -> Result<()> {
    let q = 8380417u64; let gamma2 = MlDsa65::GAMMA2 as u64; let beta = MlDsa65::BETA as u64; let alpha = 2 * gamma2;
    let mut wv: Vec<u64> = vec![0, 1, 2, q - 1, q - 2, gamma2 - 1, gamma2, gamma2 + 1, gamma2 - beta - 1, gamma2 - beta, gamma2 - beta + 1,
        gamma2 + beta - 1, gamma2 + beta, gamma2 + beta + 1, gamma2 + beta + 2, alpha - 1, alpha, alpha + 1, 15 * alpha + gamma2, 16 * alpha - 1, 16 * alpha, 16 * alpha + 1, q - 1 - gamma2, q - gamma2, q - gamma2 + 1];
    for m in 1..16u64 { for d in [gamma2 - beta - 1, gamma2 - beta, gamma2 + beta, gamma2 + beta + 1] { wv.push(m * alpha + d); wv.push(m * alpha - d); } }
    let mut rng = ChaCha20Rng::seed_from_u64(0x618);
    for _ in 0..400 { wv.push(rng.gen_range(0..q)); }
    wv.retain(|&w| w < q); // the domain of W is [0, q)
    let k = wv.len();
    let rv: Vec<u64> = (0..k).map(|i| match i % 5 { 0 => 0, 1 => q - 1, 2 => (q - wv[i]) % q, _ => rng.gen_range(0..q) }).collect();
    let bp: Vec<u64> = (0..k).map(|j| (wv[j] + rv[j]) % q).collect();
    let mut e = qe::Eng::new(None, 0, 3, k, vec![], 0);
    let rbits: qe::WI = (0..23).map(|i| qe::W::S(rv.iter().map(|&r| (r >> i) & 1).collect())).collect();
    let bpub: qe::WI = (0..23).map(|i| qe::W::P(bp.iter().map(|&b| (b >> i) & 1).collect())).collect();
    let (hb, x) = e.convert(&bpub, &rbits, gamma2).await?;
    let pass = e.bcc_f(&x, &hb, gamma2, beta).await?;
    let (mut bad, mut wrap) = (0usize, 0usize);
    for j in 0..k {
        let (w1, r0) = fips(wv[j], gamma2, q);
        let hv: u64 = (0..4).map(|i| qe::lane(&hb[i], j) << i).sum();
        let xv: u64 = (0..x.len()).map(|i| qe::lane(&x[i], j) << i).sum();
        let pv = qe::lane(&pass, j);
        let clear = (r0.unsigned_abs() as u64) < gamma2 - beta;
        if xv as i64 != r0.rem_euclid(alpha as i64) { wrap += 1; } // FIPS corner r - r0 = q - 1 (informational)
        if hv != w1 || xv != wv[j] % alpha || (pv == 1) != clear || pv > 1 {
            bad += 1; println!("MISMATCH w={} r={} hb={hv} w1={w1} x={xv} r0={r0} pass={pv} clear={clear}", wv[j], rv[j]);
        }
    }
    // comparator [v > q-1] and [v > c] on 23-bit words
    let mut cv: Vec<u64> = vec![0, 1, q - 2, q - 1, q, q + 1, (1 << 23) - 1, (1 << 22), (1 << 22) - 1];
    for _ in 0..2000 { cv.push(rng.gen_range(0..(1u64 << 23))); }
    let mut cbad = 0usize;
    for &bound in &[q - 1, 0u64, 1, (1u64 << 23) - 2, (1u64 << 23) - 1, 4_194_304, 2 * gamma2] {
        let mut ec = qe::Eng::new(None, 0, 3, cv.len(), vec![], 0);
        let word: qe::WI = (0..23).map(|i| qe::W::S(cv.iter().map(|&v| (v >> i) & 1).collect())).collect();
        let f = ec.bit_gt(&word, bound).await?;
        for (j, &v) in cv.iter().enumerate() { if qe::lane(&f, j) != (v > bound) as u64 { cbad += 1; } }
    }
    let (pr, cc) = q_sizes(gamma2, beta).await?;
    println!("QSELFTEST conv_bcc_cases={k} mismatches={bad} wrap_region_x_eq_w_mod_alpha={wrap} comparator_cases={} comparator_mismatches={cbad} range_products_per_word={pr} conv_bcc_products_per_lane={cc} conv_rounds={}", cv.len() * 7, e.rounds);
    ensure!(bad == 0 && cbad == 0, "q self-test failed");
    Ok(())
}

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

/// V5-style D/p nonce input check with the random-daBit link: the dealer deals the 18 Boolean bits of
/// sigma = g + b - 1; the link residual is D = g + (b - 1) - sum 2^i \[beta_i\]_q; range flag [sigma > 2b - 1].
#[allow(clippy::too_many_arguments)]
async fn nonce_check_dp(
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
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut srng = ChaCha20Rng::seed_from_u64(0x505_D900 ^ (seed << 24) ^ ((id as u64) << 8));
    let mut sig: Vec<u64> = my_lane_vals.iter().map(|&g| ((g + bnd - 1) % q) & ((1 << width) - 1)).collect();
    if id == 5 && cheat == "n_maskmis" {
        sig[0] ^= 1; // dealt Boolean word differs from the dealt nonce
    }
    let bs = share_ints_for_test(&sig, width, t, n, &mut srng);
    let mk = |p: usize| bs[p].iter().flat_map(|w| w.iter().map(|b| b.value)).collect::<Vec<u8>>();
    for &j in peers {
        party.send_to(11, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Vec<u8>> = party.recv_round(11, peers).await.context("recv sigma bits")?;
    deals.insert(id, mk(idx));
    let mut words: Vec<Vec<BitShare>> = Vec::with_capacity(nw);
    for w in 0..nw {
        let (j, d) = (w / n, (w % n + 1) as u32);
        let dl = deals.get(&d).ok_or_else(|| anyhow!("missing sigma deal {d}"))?;
        ensure!(dl.len() == width * kn, "sigma deal {d} shape");
        words.push((0..width).map(|i| BitShare { x: me, value: dl[j * width + i] }).collect());
    }
    mark(stage, "sigma_bits_deal", t0, b0, party);
    let shifted: Vec<u64> = gsh.iter().map(|&g| (g + bnd - 1) % q).collect();
    if let Some(d) = link_check(party, id, me, t, n, q, peers, &words, &shifted, width, 12, 600_000, 0x505_DAB0 ^ seed, stage, "dlink").await? {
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
        Err(err) => return Ok(Some(("ABORT".into(), format!("stage=dp_range_flags reason=[{err:#}]")))),
    };
    mark(stage, "dp_range", t0, b0, party);
    let fl: Vec<(usize, usize)> = (0..nw).filter(|&w| fo[w] == 1).map(|w| (w / n, w % n + 1)).collect();
    if !fl.is_empty() {
        return Ok(Some(("REJECT".into(), format!("stage=dp_range flagged={fl:?}"))));
    }
    Ok(None)
}

#[tokio::main]
async fn main() -> Result<()> {
    let start = Instant::now();
    let cli = Cli::parse();
    ensure!(cli.profile == "os-model" || cli.profile == "test-deterministic", "--profile os-model | test-deterministic");
    e4_validate_profile(&cli)?;
    E4_OS.store(cli.profile == "os-model", std::sync::atomic::Ordering::SeqCst);
    if let Some(op) = cli.ledger_probe.clone() {
        return ledger_probe(&cli, &op);
    }
    // this member's own local input, captured ONCE (immutable bytes; never re-read; not chosen by the request)
    ensure!(cli.msg_file.is_some() && cli.ledger_dir.is_some(), "the harness requires --msg-file and --ledger-dir (no fail-open default)");
    let captured_msg: Option<Vec<u8>> = match &cli.msg_file {
        Some(p) => Some(e2_capture_msg(p)?),
        None => None,
    };
    if cli.qcirc_selftest { return q_selftest().await; }
    ensure!(cli.gate == "bit" || cli.gate == "field", "--gate bit | field");
    talus_bench::net_and::set_field_gates(cli.gate == "field");
    ensure!(CHEATS.contains(&cli.cheat.as_str()), "unknown --cheat");
    ensure!(!cli.v5width || cli.cheat == "none", "--v5width runs the honest link check only");
    let pin = talus_bench::tls::parse_hex32(&cli.config_sha3).context("--config-sha3")?;
    let cfg = DeploymentConfig::load_pinned(&cli.config, Some(&pin)).context("config")?;
    ensure!(cfg.committee.level == "ML-DSA-65", "ML-DSA-65 config required");
    let binding = cfg.cert_binding()?.ok_or_else(|| anyhow!("BOUND config required"))?;
    let id = cfg.resolved_id(cli.id)?;
    let (n, t) = (cfg.parties(), cfg.threshold());
    ensure!(n == 5 && t == 3, "fixture is for n = 5, T = 3");
    let addrs = cfg.peer_addrs()?;
    let my_addr: SocketAddr = addrs[&id];
    let listener = TcpListener::bind(my_addr).await?;
    let mut party = Party::establish_bound(id, n, listener, &addrs, &cli.certs_dir, Some(&binding), Some(Duration::from_secs(cli.setup_timeout_secs))).await?;
    party.set_round_timeout(Some(Duration::from_secs(300)));
    let setup_ms = start.elapsed().as_secs_f64() * 1e3;
    let idx = (id - 1) as usize;
    let me = id as u8;
    let gamma2 = MlDsa65::GAMMA2 as u64;
    let beta = MlDsa65::BETA as u64;
    let alpha = MlDsa65::ALPHA;
    let q = Q as u64;
    let k = cli.k;
    ensure!(k >= 1 && k <= MlDsa65::K * N, "k out of range");
    let all: Vec<u32> = (1..=n as u32).collect();
    let peers: Vec<u32> = all.iter().copied().filter(|&j| j != id).collect();
    // TRUSTED TEST KEY FIXTURE (fixed seed, identical in every process; each party uses only its own share).
    let (coord, signers) = dealer_free_keygen::<MlDsa65>(t, n, &mut ChaCha20Rng::seed_from_u64(0x535_4B45));
    let pk = coord.pk.clone();
    let signer = signers.into_iter().find(|s| s.party_id == id).ok_or_else(|| anyhow!("no key share"))?;
    let coords: Vec<(usize, usize)> = (0..k).map(|j| { let c = (j * 97 + 13) % (MlDsa65::K * N); (c / N, c % N) }).collect();
    // generate the VERIFIED main bank on the live mesh with EXACT executed counts (refill banks are generated
    // per mask round only if needed)
    gen::init();
    gen::BITCHECK.set((cli.bit_check.clone(), cli.agg_fault.clone())).map_err(|_| anyhow!("bitcheck already set"))?;
    party.set_flight_delay_ms(cli.flight_delay_ms);
    let g_start = party.send_groups();
    let (entry_id, attempt_id) = (cli.seed, cli.attempt);
    CALLER.set((entry_id, attempt_id)).map_err(|_| anyhow!("caller context already set"))?;
    ensure!(!cli.qmask || cli.ncheck == "nq", "--qmask requires --ncheck nq");
    let qsz: (usize, usize) = if cli.qmask { q_sizes(gamma2, beta).await? } else { (0, 0) };
    let q_res_n: usize = if cli.qmask && cli.qres > 0 { 2 * cli.qres + 2 * (2 * 23 * 2 + 2 * qsz.0) } else { 0 };
    let (gen_ms, gen_bytes, gen_cpu, gen_peak, gen_note) = {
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
        let (tg, bg, cg) = (Instant::now(), party.bytes_sent(), cpu_s());
        let go = gen::gen_bank(&party, idx, n_gf, n_da, 8_000_000_000_000, cli.chunk_bytes, &cli.chunk_cheat, &format!("entry={entry_id}|attempt={attempt_id}|bank=b0|role=main"), bitp, n_qx).await?;
        ensure!(go.gf.len() == n_gf && go.da.len() == n_da && go.q.len() == n_qx, "generated bank sizes");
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
        ALLOC.set(std::sync::Mutex::new(al)).map_err(|_| anyhow!("allocator already set"))?;
        (tg.elapsed().as_secs_f64() * 1e3, party.bytes_sent() - bg, cpu_s() - cg, peak_mb(),
         format!("main_bank[gf={n_gf},da={n_da}] {} alloc_controls[phase_replay={c1} shortage={c2} wrong_point={c3} reuse={c4} late_write={c5} stale_attempt={c6} wrong_entry={c7} absent_bank={c8} q_replay={q1} q_shortage={q2} q_ctx={q3} q_point={q4}] q_consumer_triples={n_qx} qsizes[range_per_word={},conv_bcc_per_lane={},reserve_bits={}]", go.note, qsz.0, qsz.1, cli.qres))
    };
    let cpu_after_gen = cpu_s();
    let g_after_gen = party.send_groups();
    barrier(&party, 1).await?;
    let t_all = Instant::now();
    let b_all = party.bytes_sent();
    let mut stage: Vec<String> = Vec::new();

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
    let outcome = if cli.ncheck == "nq" {
        nonce_check_nq(&party, id, me, t, n, q, bnd, &peers, &gsh, &my_lane_vals, cli.kn, cli.seed, cheat, &mut stage).await?
    } else if cli.ncheck == "masked" {
        nonce_check_masked(&party, id, me, t, n, q, bnd, &peers, &gsh, cli.kn, cli.seed, cheat, &mut stage).await?
    } else {
        nonce_check_dp(&party, id, me, t, n, q, bnd, &peers, &gsh, &my_lane_vals, cli.kn, cli.seed, cheat, &mut stage).await?
    };
    let ncheck_ms = tn.elapsed().as_secs_f64() * 1e3;
    let ncheck_bytes = party.bytes_sent() - bn;
    if let Some((kind, detail)) = outcome {
        println!("V505 PARTY {id} cheat={cheat} ncheck={} kn={} NONCE-{kind} {detail} ncheck_ms={ncheck_ms:.1} ncheck_bytes={ncheck_bytes} {}", cli.ncheck, cli.kn, stage.join(" "));
        let flag5 = "stage=sigma_range flagged=[(0, 5)]";
        let ok = match (cli.ncheck.as_str(), cheat) {
            ("masked", "n_lo") | ("masked", "n_hi") | ("masked", "n_wrap") => kind == "REJECT" && detail == flag5,
            ("masked", "n_cancel") => kind == "REJECT" && detail == "stage=sigma_range flagged=[(0, 4), (0, 5)]",
            ("masked", "n_badshare") | ("masked", "n_cancelpoly") => kind == "ABORT" && detail.starts_with("stage=beta_open"),
            ("masked", "n_maskmis") => kind == "REJECT" && detail == "stage=nlink_link nonzero_residual_words=[4]",
            ("dp", "n_hi") => kind == "REJECT" && detail == "stage=dp_range flagged=[(0, 5)]",
            ("dp", "n_lo") | ("dp", "n_wrap") | ("dp", "n_maskmis") | ("dp", "n_cancel") => kind == "REJECT" && detail == "stage=dlink_link nonzero_residual_words=[4]",
            ("dp", "n_badshare") | ("dp", "n_cancelpoly") => kind == "ABORT" && detail.starts_with("stage=dlink_residual_open"),
            ("nq", "n_hi") => kind == "REJECT" && detail == "stage=nq_range flagged=[(0, 5)]",
            ("nq", "n_lo") | ("nq", "n_wrap") | ("nq", "n_maskmis") | ("nq", "n_cancel") => kind == "REJECT" && detail == "stage=nq_link nonzero_residual_words=[4]",
            ("nq", "n_badshare") | ("nq", "n_cancelpoly") => kind == "ABORT" && detail.starts_with("stage=nq_resid_open"),
            ("nq", "n_qbit2") | ("nq", "n_qbitm1") => kind == "REJECT" && detail == "stage=nq_bitness nonbit_words=[9]",
            _ => false,
        };
        ensure!(ok, "unexpected nonce-check outcome");
        return Ok(());
    }
    ensure!(!cheat.starts_with("n_"), "nonce cheat {cheat} was accepted");
    if cli.ncheck_only {
        println!("V505 PARTY {id} cheat={cheat} ncheck={} kn={} NONCE-ACCEPT ncheck_ms={ncheck_ms:.1} ncheck_bytes={ncheck_bytes} {}", cli.ncheck, cli.kn, stage.join(" "));
        return Ok(());
    }

    // 2. [W] = A [Y] on the pooled share (only after the nonce check)
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let a = MlDsa65::expand_a(&pk.rho);
    let w_share = MlDsa65::mat_vec_mul(&a, &pooled);
    let w_sh: Vec<u64> = coords.iter().map(|&(i, c)| w_share.poly(i).coeffs[c] as u64 % q).collect();
    mark(&mut stage, "aw", t0, b0, &party);

    let mut qsel: Vec<Vec<u64>> = vec![];
    let (r_bits, r_ar): (Vec<Vec<Vec<BitShare>>>, Vec<u64>) = if cli.qmask {
        let (qs, rq) = q_masks(&party, id, idx, me, t, k, q, qsz.0, cli.qcheat.as_str(), &mut stage).await?;
        qsel = qs;
        (vec![], rq)
    } else if cli.mask_mode == "five" {
    // 3. fresh privately sampled masks, independent arithmetic and Boolean dealing
    let cheat = cli.cheat.as_str();
    let width: usize = if cli.v5width { 19 } else { 23 };
    let bound: u64 = if cli.v5width { alpha } else { q };
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut mrng = ChaCha20Rng::seed_from_u64(0x505_3A5C ^ (cli.seed << 24) ^ ((id as u64) << 8));
    let mut r_val: Vec<u64> = (0..k).map(|_| mrng.gen_range(0..bound)).collect();
    let mut r_word = r_val.clone(); // the Boolean word dealt
    if id == 5 && cheat == "link" {
        r_word[0] = (r_val[0] + alpha) % q;
    }
    if id == 5 && cheat == "alias" {
        r_val[0] = mrng.gen_range(0..8191);
        r_word[0] = r_val[0] + q;
    }
    if id == 4 && cheat == "cancel" {
        r_val[0] = (r_val[0] + 12_345) % q; // arithmetic value shifted, Boolean word unchanged
    }
    if id == 5 && cheat == "cancel" {
        r_val[0] = (r_val[0] + q - 12_345) % q;
    }
    let mut arng = ChaCha20Rng::seed_from_u64(mrng.gen()); // arithmetic coefficients
    let mut brng = ChaCha20Rng::seed_from_u64(mrng.gen()); // Boolean coefficients, independent stream
    let mut ar: Vec<Vec<u64>> = (0..k).map(|j| shamir(r_val[j], t, n, q, &mut arng)).collect(); // [lane][party]
    if cheat == "cancelpoly" && (id == 4 || id == 5) {
        for p in 0..n {
            let x = (p + 1) as u64;
            let e = 777 * x % q * x % q * x % q; // degree T = 3 error, opposite signs at dealers 4 and 5
            ar[0][p] = if id == 4 { (ar[0][p] + e) % q } else { (ar[0][p] + q - e) % q };
        }
    }
    if id == 5 && cheat == "badarith" {
        ar[0][0] = (ar[0][0] + 1) % q; // party 1's arithmetic share off the polynomial
    }
    let mut bs = share_ints_for_test(&r_word, width, t, n, &mut brng); // [party][lane][bit]
    if id == 5 && cheat == "nonbit" {
        let s = talus_mpc::boolean::bshare(2, t, n, &mut brng)?; // proper sharing of the non-bit value 2
        for p in 0..n {
            bs[p][0][0] = s[p];
        }
    }
    if id == 5 && cheat == "badpoly" {
        bs[0][0][0].value ^= 1; // party 1's Boolean share off the polynomial
    }
    let mk = |p: usize| Deal { bits: bs[p].iter().flat_map(|w| w.iter().map(|b| b.value)).collect(), arith: (0..k).map(|j| ar[j][p] as u32).collect() };
    for &j in &peers {
        party.send_to(2, j, &mk((j - 1) as usize)).await?;
    }
    let mut deals: HashMap<u32, Deal> = party.recv_round(2, &peers).await.context("recv mask deals")?;
    deals.insert(id, mk(idx));
    let mut r_bits: Vec<Vec<Vec<BitShare>>> = vec![Vec::with_capacity(n); k]; // [lane][dealer][bit]
    let mut a_w: Vec<Vec<u64>> = vec![Vec::with_capacity(n); k]; // [lane][dealer] arithmetic share
    for d in 1..=n as u32 {
        let dl = deals.get(&d).ok_or_else(|| anyhow!("missing deal {d}"))?;
        ensure!(dl.bits.len() == width * k && dl.arith.len() == k, "deal {d} shape");
        for j in 0..k {
            r_bits[j].push((0..width).map(|i| BitShare { x: me, value: dl.bits[j * width + i] }).collect());
            a_w[j].push(dl.arith[j] as u64 % q);
        }
    }
    let r_ar: Vec<u64> = a_w.iter().map(|v| v.iter().fold(0u64, |s, &x| (s + x) % q)).collect();
    mark(&mut stage, "mask_deal", t0, b0, &party);

    // 3b. mask-link check. daBits from the TRUSTED TEST SOURCE (party 1).
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let nb = k * n * width; // order: lane, dealer, bit
    let (dab_bool, dab_ar): (Vec<u8>, Vec<u32>) = if id == 1 {
        let mut drng = ChaCha20Rng::seed_from_u64(0x505_DAB1 ^ cli.seed);
        let rb: Vec<u64> = (0..nb).map(|_| drng.gen_range(0..2u64)).collect();
        let bsh = share_ints_for_test(&rb, 1, t, n, &mut drng); // [party][bit][1]
        let ash: Vec<Vec<u64>> = rb.iter().map(|&r| shamir(r, t, n, q, &mut drng)).collect(); // [bit][party]
        let pack = |p: usize| DaDeal { bits: bsh[p].iter().map(|w| w[0].value).collect(), arith: ash.iter().map(|v| v[p] as u32).collect() };
        for &j in &peers {
            party.send_to(4, j, &pack((j - 1) as usize)).await?;
        }
        let mine = pack(0);
        (mine.bits, mine.arith)
    } else {
        let got: HashMap<u32, DaDeal> = party.recv_round(4, &[1u32]).await.context("recv daBits")?;
        let dd = got.into_iter().next().ok_or_else(|| anyhow!("no daBit deal"))?.1;
        (dd.bits, dd.arith)
    };
    ensure!(dab_bool.len() == nb && dab_ar.len() == nb, "daBit deal shape");
    mark(&mut stage, "dabit_test_deal", t0, b0, &party);

    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let e_sh: Vec<BitShare> = (0..nb)
        .map(|w| {
            let (j, d, i) = (w / (n * width), (w / width) % n, w % width);
            BitShare { x: me, value: r_bits[j][d][i].value ^ dab_bool[w] }
        })
        .collect();
    let e_res = if id == 5 && cheat == "badpoint" {
        let wire: Vec<WireBitV504> = e_sh.iter().map(|s| WireBitV504 { x: 4, value: s.value }).collect();
        party.broadcast(300_000, &wire).await?;
        let _: HashMap<u32, Vec<WireBitV504>> = party.recv_from_all(300_000).await?;
        Err(anyhow!("this party sent a wrong declared point"))
    } else {
        open_bits(&party, 300_000, &e_sh, t).await
    };
    mark(&mut stage, "e_open", t0, b0, &party);
    let e = match e_res {
        Ok(v) => v,
        Err(err) => {
            println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-ABORT stage=e_open reason=[{err:#}] {}", stage.join(" "));
            return if ["nonbit", "badpoly", "badpoint"].contains(&cheat) { Ok(()) } else { Err(err) };
        }
    };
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
        Ok(PartyShare { party_id: pid, polys })
    };
    let mut shares = vec![to_ps(id, &resid)?];
    for (&pid, v) in &got {
        shares.push(to_ps(pid, v)?);
    }
    shares.sort_by_key(|s| s.party_id);
    let opened = open_coeffs_checked(&shares, t);
    mark(&mut stage, "residual_open", t0, b0, &party);
    let opened = match opened {
        Ok(o) => o,
        Err(err) => {
            println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-ABORT stage=residual_open reason=[{err:?}] {}", stage.join(" "));
            return if ["badarith", "cancelpoly"].contains(&cheat) { Ok(()) } else { Err(anyhow!("{err:?}")) };
        }
    };
    let bad_words: Vec<(usize, usize)> = (0..k * n).filter(|&w| opened[w / N][w % N] != 0).map(|w| (w / n, w % n + 1)).collect();
    if !bad_words.is_empty() {
        println!("V505 PARTY {id} cheat={cheat} k={k} width={width} LINK-REJECT nonzero residual (lane, dealer) = {bad_words:?} {}", stage.join(" "));
        let expect: Vec<(usize, usize)> = match cheat {
            "link" => vec![(0, 5)],
            "cancel" => vec![(0, 4), (0, 5)],
            _ => vec![],
        };
        if !expect.is_empty() && bad_words == expect {
            return Ok(());
        }
        bail!("unexpected residuals {bad_words:?}");
    }
    ensure!(["none", "alias"].contains(&cheat), "cheat {cheat} passed the link check");
    if cli.v5width {
        println!("V505 PARTY {id} cheat=none k={k} width=19 LINK-PASS {}", stage.join(" "));
        return Ok(());
    }

    // 4. range check of every dealt Boolean word (lane-major, dealer-minor)
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let words: Vec<Vec<BitShare>> = r_bits.iter().flat_map(|l| l.iter().cloned()).collect();
    let rtri: Vec<Vec<TripleShare>> = (0..words.len())
        .map(|w| deal_triples(RANGE_PER_WORD, t, n, &mut ChaCha20Rng::seed_from_u64(0x505_4A6E ^ (cli.seed << 32) ^ w as u64)).map(|mut v| v.swap_remove(idx)))
        .collect::<Result<_>>()?;
    let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
    let flags = bit_gt_batch(&party, 100_000, &words, &vec![q - 1; words.len()], &rsl, t).await?;
    let flag_open = open_bits(&party, 200_000, &flags, t).await?;
    mark(&mut stage, "range", t0, b0, &party);
    let flagged: Vec<(usize, usize)> = flag_open.iter().enumerate().filter(|(_, &f)| f == 1).map(|(w, _)| (w / n, w % n + 1)).collect();
    if !flagged.is_empty() {
        println!("V505 PARTY {id} cheat={} k={k} RANGE-ABORT flagged (lane, dealer) = {flagged:?} {}", cli.cheat, stage.join(" "));
        if cli.cheat == "alias" && flagged == vec![(0usize, 5usize)] {
            return Ok(());
        }
        bail!("unexpected range flags {flagged:?}");
    }
    ensure!(cli.cheat != "alias", "alias cheat was not flagged by the range check");

    (r_bits, r_ar)
    } else {
        ensure!(cli.mask_mode == "dabit2", "--mask-mode five | dabit2");
        ensure!(!cli.v5width && cli.cheat == "none", "dabit2: honest offline run only");
        // 3'. daBit-direct masks: two candidates of 23 TEST daBits per pending coordinate, one batched range
        // stage, first valid candidate by the PUBLIC flags; refill only coordinates where both fail. Rejected and unused
        // candidates are discarded and never reach B'. The round bound below is a TEST bound, not a protocol cap.
        let width = 23usize;
        let mut sel_bits: Vec<Option<Vec<BitShare>>> = vec![None; k];
        let mut sel_rq: Vec<u64> = vec![0; k];
        let mut pending: Vec<usize> = (0..k).collect();
        let (mut raw, mut rej, mut unused_valid, mut round) = (0usize, 0usize, 0usize, 0u64);
        while !pending.is_empty() {
            ensure!(round < 8, "dabit2: refill rounds exceeded the TEST bound");
            let nc = 2 * pending.len();
            let nb = nc * width;
            let (t0, b0) = (Instant::now(), party.bytes_sent());
            if round >= 1 {
                // fresh validated refill bank bound to THIS round (bank id = round); never an earlier spare
                let (gf, da, note) = refill_bank(&party, idx, cli.seed, cli.attempt, round, pending.len(), cli.chunk_bytes).await?;
                alloc_add_bank(round as usize, gf, da)?;
                stage.push(format!("refill_bank_r{round}=[{note}]"));
            }
            let (dab_bool, dab_ar) = alloc_dabits_b(round as usize, &format!("dmask_r{round}"), me, nb)?; // VERIFIED daBit bank
            ensure!(dab_bool.len() == nb && dab_ar.len() == nb, "mask daBit allocation shape");
            mark(&mut stage, &format!("dmask_dabit_bank_alloc_r{round}"), t0, b0, &party);
            let (t0, b0) = (Instant::now(), party.bytes_sent());
            let words: Vec<Vec<BitShare>> = (0..nc).map(|c| (0..width).map(|i| BitShare { x: me, value: dab_bool[c * width + i] }).collect()).collect();
            let rtri: Vec<Vec<TripleShare>> = (0..nc)
                .map(|c| alloc_triples_b(round as usize, &format!("dmask_range_r{round}_c{c}"), me, RANGE_PER_WORD))
                .collect::<Result<_>>()?;
            let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
            let base = 7_000_000 + round * 1_000_000;
            let flags = bit_gt_batch(&party, base, &words, &vec![q - 1; nc], &rsl, t).await?;
            let fo = open_bits(&party, base + 500_000, &flags, t).await?;
            mark(&mut stage, &format!("dmask_range_r{round}"), t0, b0, &party);
            raw += nc;
            let mut next = Vec::new();
            for (pi, &j) in pending.iter().enumerate() {
                let (c0, c1) = (2 * pi, 2 * pi + 1);
                rej += (fo[c0] == 1) as usize + (fo[c1] == 1) as usize;
                if fo[c0] == 0 && fo[c1] == 0 {
                    unused_valid += 1;
                }
                let pick = if fo[c0] == 0 { Some(c0) } else if fo[c1] == 0 { Some(c1) } else { None };
                match pick {
                    Some(c) => {
                        sel_bits[j] = Some(words[c].clone());
                        sel_rq[j] = (0..width).fold(0u64, |a, i| (a + ((dab_ar[c * width + i] as u64 % q) << i) % q) % q);
                    }
                    None => next.push(j),
                }
            }
            pending = next;
            round += 1;
        }
        stage.push(format!("dmask_raw_candidates={raw} dmask_rejected={rej} dmask_unused_valid={unused_valid} dmask_rounds={round} dmask_dabits={} dmask_range_triples={}", raw * width, raw * RANGE_PER_WORD));
        if cli.refill_branch_test {
            // BRANCH TEST (not an occurrence in the honest entry): enter the refill routine directly for ONE pending
            // coordinate in the next unused round. No public flag is altered; the selected masks above are untouched.
            let rb = round; let nc = 2usize; let nb = nc * width;
            let (t0, b0) = (Instant::now(), party.bytes_sent());
            let (gf, da, note) = refill_bank(&party, idx, cli.seed, cli.attempt, rb, 1, cli.chunk_bytes).await?;
            alloc_add_bank(rb as usize, gf, da)?;
            mark(&mut stage, &format!("branch_refill_bank_r{rb}"), t0, b0, &party);
            let (t0, b0) = (Instant::now(), party.bytes_sent());
            let (dab_bool, dab_ar) = alloc_dabits_b(rb as usize, &format!("dmask_r{rb}"), me, nb)?; // consumed after the bank's VALID
            let words: Vec<Vec<BitShare>> = (0..nc).map(|c| (0..width).map(|i| BitShare { x: me, value: dab_bool[c * width + i] }).collect()).collect();
            let rtri: Vec<Vec<TripleShare>> = (0..nc).map(|c| alloc_triples_b(rb as usize, &format!("dmask_range_r{rb}_c{c}"), me, RANGE_PER_WORD)).collect::<Result<_>>()?;
            let rsl: Vec<&[TripleShare]> = rtri.iter().map(|v| v.as_slice()).collect();
            let base = 7_000_000 + rb * 1_000_000;
            let flags = bit_gt_batch(&party, base, &words, &vec![q - 1; nc], &rsl, t).await?;
            let fo = open_bits(&party, base + 500_000, &flags, t).await?;
            let pick = if fo[0] == 0 { Some(0) } else if fo[1] == 0 { Some(1) } else { None };
            mark(&mut stage, &format!("branch_refill_range_select_r{rb}"), t0, b0, &party);
            // reuse/stale checks on the fresh bank (existing allocator rules)
            let reuse_refused = alloc_dabits_b(rb as usize, &format!("dmask_r{rb}"), me, 1).is_err();
            // post-use TEST exposure (outside the protocol): open both forms of both candidates; check linkage and flags
            let flat: Vec<BitShare> = words.iter().flatten().cloned().collect();
            let bits_open = open_bits(&party, base + 600_000, &flat, t).await?;
            party.broadcast(base + 700_000, &dab_ar).await?;
            let got: HashMap<u32, Vec<u32>> = party.recv_from_all(base + 700_000).await?;
            let mut linked = true;
            for i in 0..nb {
                let mut pts = vec![(id as u64, dab_ar[i] as u64 % q)];
                for (&pid, v) in &got { pts.push((pid as u64, v[i] as u64 % q)); }
                let v = open_checked(pts, t, q).ok_or_else(|| anyhow!("refill q form not on one polynomial"))?;
                if v != bits_open[i] as u64 { linked = false; }
            }
            let vals: Vec<u64> = (0..nc).map(|c| (0..width).map(|i| (bits_open[c * width + i] as u64) << i).sum()).collect();
            let flags_ok = (0..nc).all(|c| (fo[c] == 1) == (vals[c] > q - 1));
            stage.push(format!("REFILL_BRANCH_TEST round={rb} flags={fo:?} pick={pick:?} linked={linked} flags_ok={flags_ok} reuse_refused={reuse_refused} note=[{note}]"));
        }
        let r_bits: Vec<Vec<Vec<BitShare>>> = sel_bits.into_iter().map(|w| vec![w.expect("selected")]).collect();
        (r_bits, sel_rq)
    };

    // 5. open B' with the degree check
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let bshare: Vec<u32> = (0..k).map(|j| ((w_sh[j] + r_ar[j]) % q) as u32).collect();
    party.broadcast(3, &bshare).await?;
    let got: HashMap<u32, Vec<u32>> = party.recv_from_all(3).await?;
    let mut bp = vec![0u64; k];
    for j in 0..k {
        let mut pts = vec![(id as u64, bshare[j] as u64)];
        for (&pid, v) in &got {
            ensure!(v.len() == k, "B' share length");
            pts.push((pid as u64, v[j] as u64 % q));
        }
        bp[j] = open_checked(pts, t, q).ok_or_else(|| anyhow!("B' shares not on one polynomial (lane {j})"))?;
    }
    mark(&mut stage, "open_bprime", t0, b0, &party);

    // 6. conversion + BCC_F + aggregate + accept
    let mut q_expose: Option<(Vec<u64>, Vec<u8>, u8)> = None;
    let (ws, xs, passes, agg, accept): (Vec<ShareInt>, Vec<ShareInt>, Vec<BitShare>, BitShare, u8) = if cli.qmask {
        let (t0, b0) = (Instant::now(), party.bytes_sent());
        let tri = alloc_qtriples("qconv", me, k * qsz.1)?;
        let mut e = qe::Eng::new(Some(&party), id, t, k, tri, 1_400_000_000);
        let rbits: qe::WI = (0..23).map(|i| qe::W::S((0..k).map(|j| qsel[j][i]).collect())).collect();
        let bpub: qe::WI = (0..23).map(|i| qe::W::P(bp.iter().map(|&b| (b >> i) & 1).collect())).collect();
        let (hb, xq) = e.convert(&bpub, &rbits, gamma2).await?;
        let pass = e.bcc_f(&xq, &hb, gamma2, beta).await?;
        ensure!(e.ti == e.tri.len(), "qconv: slice {} used of {}", e.ti, e.tri.len());
        let conv_rounds = e.rounds;
        let tree = alloc_qtriples("qtree", me, k.max(2) - 1)?;
        let mut et = qe::Eng::new(Some(&party), id, t, k, tree, 1_450_000_000);
        let accq = et.and_lanes(qe::lanes(&pass)).await?;
        let acc_open = open_packed(&party, id, t, &[accq as u32], 1_460_000_000).await?.map_err(|e| anyhow!("stage=qaccept_open reason=[{e}]"))?[0];
        ensure!(acc_open <= 1, "accept not a bit");
        mark(&mut stage, &format!("qconv_bcc[products_per_lane={},rounds={conv_rounds},tree_rounds={}]", qsz.1, et.rounds), t0, b0, &party);
        let (t0, b0) = (Instant::now(), party.bytes_sent());
        let (rg, rqd) = alloc_dabits("qbridge", me, 4 * k)?;
        let btri = alloc_qtriples("qbridge_mul", me, 4 * k)?;
        let hbv: Vec<u64> = (0..k).flat_map(|j| (0..4).map(move |i| (i, j))).map(|(i, j)| qe::lane(&hb[i], j)).collect();
        let rqv: Vec<u64> = rqd.iter().map(|&v| v as u64 % q).collect();
        let pi = beaver_q(&party, id, t, q, &hbv, &rqv, &btri, 1_470_000_000).await?.map_err(|e| anyhow!("stage=qbridge_mul reason=[{e}]"))?;
        let mut dsh: Vec<u32> = (0..4 * k).map(|i| ((hbv[i] + rqv[i] + 2 * (q - pi[i])) % q) as u32).collect();
        if id == 5 && cli.qcheat == "q_dbad" { dsh[0] = ((dsh[0] as u64 + 1) % q) as u32; } // TEST fault: malformed delta share
        let dl = open_packed(&party, id, t, &dsh, 1_470_000_001).await?.map_err(|e| anyhow!("stage=qbridge_delta_open reason=[{e}]"))?;
        ensure!(dl.iter().all(|&d| d <= 1), "stage=qbridge: delta not a bit");
        let ws: Vec<ShareInt> = (0..k).map(|j| (0..4).map(|i| BitShare { x: me, value: rg[4 * j + i] ^ (dl[4 * j + i] as u8) }).collect()).collect();
        mark(&mut stage, "qbridge", t0, b0, &party);
        if cli.prefix {
            // TEST exposure AFTER the consumers (prefix fixture only): x and the pass bits opened in F_q
            let lx = xq.len();
            let mut sh: Vec<u32> = vec![];
            for j in 0..k { for b in xq.iter() { sh.push(qe::lane(b, j) as u32); } sh.push(qe::lane(&pass, j) as u32); }
            let o = open_packed(&party, id, t, &sh, 1_480_000_000).await?.map_err(|e| anyhow!("q test exposure: {e}"))?;
            let xvals: Vec<u64> = (0..k).map(|j| (0..lx).map(|i| o[j * (lx + 1) + i] << i).sum()).collect();
            let pvals: Vec<u8> = (0..k).map(|j| o[j * (lx + 1) + lx] as u8).collect();
            q_expose = Some((xvals, pvals, acc_open as u8));
        }
        let zero = BitShare { x: me, value: 0 };
        (ws, vec![vec![zero; xq.len()]; k], vec![zero; k], zero, acc_open as u8)
    } else {
    // 6. conversion + BCC_F + aggregate + accept
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let tri: Vec<Vec<TripleShare>> = (0..k)
        .map(|j| alloc_triples(&format!("conv_bcc_l{j}"), me, (if cli.mask_mode == "five" { 610 } else { 242 }) + BCC_N))
        .collect::<Result<_>>()?;
    let conv_n: usize = if cli.mask_mode == "five" { 610 } else { 242 };
    let csl: Vec<&[TripleShare]> = tri.iter().map(|v| &v[..conv_n]).collect();
    let (conv, _) = v503_convert_batch(&party, 1_000_000_000, &r_bits, &bp, q, alpha, gamma2, &csl, t).await?;
    let ws: Vec<ShareInt> = conv.iter().map(|o| o.0.clone()).collect();
    let xs: Vec<ShareInt> = conv.iter().map(|o| o.1.clone()).collect();
    let bsl: Vec<&[TripleShare]> = tri.iter().map(|v| &v[conv_n..]).collect();
    let (passes, _) = bcc_f_lanes_batch(&party, 1_100_000_000, &xs, &ws, gamma2, beta, &bsl, t).await?;
    let tree = alloc_triples("bcc_tree", me, k.max(2) - 1)?;
    let (agg, _, _) = bcc_aggregate_batch(&party, 1_200_000_000, &passes, &tree, t).await?;
    let accept = open_bits(&party, 1_300_000_000, &[agg], t).await?[0];
    mark(&mut stage, "conv_bcc", t0, b0, &party);
        (ws, xs, passes, agg, accept)
    };
    stage.push(format!("gate={} field_opened={} field_nonbit={}", cli.gate, talus_bench::net_and::FIELD_OPENED.load(std::sync::atomic::Ordering::Relaxed), talus_bench::net_and::FIELD_NONBIT.load(std::sync::atomic::Ordering::Relaxed)));
    let prep_ms = t_all.elapsed().as_secs_f64() * 1e3;
    let prep_bytes = party.bytes_sent() - b_all;
    let g_after_prep = party.send_groups();

    if cli.prefix {
        // PREFIX/COMPONENT integration only: no row, no commitment, no signature. Permitted TEST exposure AFTER the
        // consumers: nonce contributions (to recompute FIPS) and the conversion/BCC output shares.
        let (t0, b0) = (Instant::now(), party.bytes_sent());
        let mut mine_bits: Vec<u8> = vec![];
        for j in 0..k { for b in ws[j].iter() { mine_bits.push(b.value); } for b in xs[j].iter() { mine_bits.push(b.value); } mine_bits.push(passes[j].value); }
        mine_bits.push(agg.value);
        let rv = (s1_flat(&my_contrib), mine_bits.clone());
        party.broadcast(7_000_000_000_001, &rv).await?;
        let mut rr: HashMap<u32, (Vec<u32>, Vec<u8>)> = party.recv_from_all(7_000_000_000_001).await?;
        rr.insert(id, rv);
        let len = MlDsa65::L * N;
        let mut y = MlDsa65::s1_zero();
        for c in 0..len { let s: u64 = rr.values().map(|r| r.0[c] as u64).sum::<u64>() % q; y.poly_mut(c / N).coeffs[c % N] = s as u32; }
        let wy = MlDsa65::mat_vec_mul(&a, &y);
        let open_at = |pos: usize| -> Result<u8> { let sh: Vec<BitShare> = (1..=n as u32).map(|p| BitShare { x: p as u8, value: rr[&p].1[pos] }).collect(); talus_mpc::cef_and::bopen_checked(&sh, t).map_err(|e| anyhow!("{e:?}")) };
        let (lw, lx) = (ws[0].len(), xs[0].len());
        let (mut w1_bad, mut x_mod_alpha_bad, mut x_r0_bad, mut pass_bad) = (0, 0, 0, 0);
        let mut acc_expect = 1u8;
        let mut x_diag: Vec<String> = vec![];
        for j in 0..k {
            let base = j * (lw + lx + 1);
            let wv: u64 = (0..lw).map(|i| Ok((open_at(base + i)? as u64) << i)).sum::<Result<u64>>()?;
            let xv: u64 = if let Some(qx) = &q_expose { qx.0[j] } else { (0..lx).map(|i| Ok((open_at(base + lw + i)? as u64) << i)).sum::<Result<u64>>()? };
            let pv = if let Some(qx) = &q_expose { qx.1[j] } else { open_at(base + lw + lx)? };
            let (i, c) = coords[j];
            let wc = wy.poly(i).coeffs[c] as u64 % q;
            let (w1, r0) = fips(wc, gamma2, q);
            if wv != w1 { w1_bad += 1; }
            if xv != wc % alpha { x_mod_alpha_bad += 1; }
            if xv as i64 != r0.rem_euclid(alpha as i64) { x_r0_bad += 1; x_diag.push(format!("(poly={i},coef={c},r={wc},w1={w1},r0={r0},x={xv},r_mod_alpha={},w1*alpha+r0={},q-1={})", wc % alpha, w1 as i64 * alpha as i64 + r0, q - 1)); }
            let clear = (r0.unsigned_abs() as u64) < gamma2 - beta;
            if (pv == 1) != clear { pass_bad += 1; }
            if !clear { acc_expect = 0; }
        }
        let acc_open = if let Some(qx) = &q_expose { qx.2 } else { open_at(k * (lw + lx + 1))? };
        mark(&mut stage, "prefix_test_exposure", t0, b0, &party);
        let al = ALLOC.get().unwrap().lock().unwrap();
        println!("X_DIAG {}", x_diag.join(" "));
        println!("V589 PARTY {id} PREFIX k={k} kn={} gate={} seed={} accept_bit={accept} accept_open={acc_open} accept_expected={acc_expect} w1_vs_fips_mismatches={w1_bad} x_vs_r_mod_alpha_mismatches={x_mod_alpha_bad} x_vs_r0_mod_alpha_mismatches={x_r0_bad} bcc_pass_mismatches={pass_bad} alloc=[{}] gen_ms={gen_ms:.1} gen_bytes={gen_bytes} gen_cpu_s={gen_cpu:.2} gen_peak_MB={gen_peak:.1} consumer_cpu_s={:.2} consumer_prep_ms={prep_ms:.1} consumer_prep_bytes={prep_bytes} setup_ms={setup_ms:.1} {gen_note} {} ALLOC_LOG=[{}]",
            cli.kn, cli.gate, cli.seed, al.summary(), cpu_s() - cpu_after_gen, stage.join(" "), al.log.join(" "));
        return Ok(());
    }
    // 7. ENTRY (TEST-ONLY). An attempt whose clearance accept bit is 0 ends here; the driver runs
    // fresh attempts (fresh nonce, masks, primitives) under a bounded TEST cutoff and reports every failure.
    if accept != 1 {
        let al = ALLOC.get().unwrap().lock().unwrap();
        println!("V535 PARTY {id} seed={} attempt={} ATTEMPT-REJECT accept=0 alloc=[{}] gen_ms={gen_ms:.1} gen_bytes={gen_bytes} gen_cpu_s={gen_cpu:.2} gen_peak_MB={gen_peak:.1} consumer_cpu_s={:.2} prep_ms={prep_ms:.1} prep_bytes={prep_bytes} setup_ms={setup_ms:.1} peak_final_MB={:.1} {gen_note} {}", cli.seed, cli.attempt, al.summary(), cpu_s() - cpu_after_gen, peak_mb(), stage.join(" "));
        return Ok(());
    }
    ensure!(k == MlDsa65::K * N && cli.kn == MlDsa65::L * N, "the entry needs the full public shape k = 1536, kn = 1280");
    ensure!(["none", "cor_nonbit"].contains(&cli.entry_cheat.as_str()), "--entry-cheat none | cor_nonbit");
    let mut lane_of = vec![usize::MAX; k];
    for (j, &(i, c)) in coords.iter().enumerate() {
        lane_of[i * N + c] = j;
    }
    ensure!(lane_of.iter().all(|&j| j != usize::MAX), "lane map is not a bijection");
    let s_set: Vec<u32> = vec![1, 2, 3]; // the ONE signing subset bound to this entry (fixture premise)
    let in_s = s_set.contains(&id);
    let entry_index: u64 = cli.seed;
    let msg: &[u8] = match &captured_msg {
        Some(m) => m.as_slice(),
        None => b"TALUS v535 isolated entry test message",
    };
    // ctx: a PRE-EXISTING context (key/committee context, level, (n, T), pool index, bound S), fixed before
    // the leaves; both the leaves and the aggregate hash it; the online sid is derived from com afterwards.
    let ctx: [u8; 32] = {
        let mut h = Shake256::default();
        h.update(b"TALUS-v535-ctx\x00");
        h.update(&pk.to_bytes());
        h.update(b"ML-DSA-65");
        h.update(&(n as u32).to_le_bytes());
        h.update(&(t as u32).to_le_bytes());
        h.update(&entry_index.to_le_bytes());
        h.update(&(s_set.len() as u32).to_le_bytes());
        for &s in &s_set {
            h.update(&s.to_le_bytes());
        }
        let mut o = [0u8; 32];
        h.finalize_xof().read(&mut o);
        o
    };

    // 7a. row: coordinate-major, 11 positions per coordinate; positions above the w1 output are the
    // public-zero sharing (value 0 at every point). No reconstruction of w1 on the protocol path here.
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut row: Vec<u8> = Vec::with_capacity(V5_ROW_BITS * k);
    for cidx in 0..k {
        let w = &ws[lane_of[cidx]];
        ensure!(w.len() <= V5_ROW_BITS, "w1 output wider than the row layout");
        for i in 0..V5_ROW_BITS {
            row.push(if i < w.len() { w[i].value } else { 0 });
        }
    }
    if id == 3 && cli.entry_cheat == "cor_nonbit" {
        // EARLY corrupt substitution (before its leaf): the reconstruction over S at position 0 becomes X ^ 2.
        let ids: Vec<u8> = s_set.iter().map(|&x| x as u8).collect();
        let lam3 = gf_lagrange0(&ids, 2);
        row[0] ^= gf_mul(2, gf_inv(lam3));
    }
    let mut row_ctx: Vec<u8> = Vec::with_capacity(32 + row.len());
    row_ctx.extend_from_slice(&ctx);
    row_ctx.extend_from_slice(&row);
    let salt: [u8; 32] = if e4_os() {
        let mut s = [0u8; 32];
        rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut s);
        s
    } else {
        rand::random()
    };
    let leaf = commit_row(id, &row_ctx, &salt);

    // 7b. hash gather + aggregate echo (abort on mismatch); com binds ctx and the roster aggregate.
    for &j in &peers {
        party.send_to(5_000_000_000, j, &leaf).await?;
    }
    let got: HashMap<u32, [u8; 32]> = party.recv_round(5_000_000_000, &peers).await.context("recv leaves")?;
    let roster: Vec<[u8; 32]> = all.iter().map(|&j| if j == id { leaf } else { got[&j] }).collect();
    let agg = commit_w1_sharing(&roster);
    let com: [u8; 32] = {
        let mut h = Shake256::default();
        h.update(b"TALUS-v535-com\x00");
        h.update(&ctx);
        h.update(&agg);
        let mut o = [0u8; 32];
        h.finalize_xof().read(&mut o);
        o
    };
    party.broadcast(5_000_000_001, &com).await?;
    let echoes: HashMap<u32, [u8; 32]> = party.recv_from_all(5_000_000_001).await.context("recv echoes")?;
    ensure!(echoes.values().all(|e| *e == com), "echo mismatch (abort)");
    let sid = sid_from_commitment(&com);
    mark(&mut stage, "commit_gather_echo", t0, b0, &party);
    let g_after_commit = party.send_groups();
    // retained per-entry state: roster, agg, com, ctx, own row (ctx-prefixed), salt, own nonce share
    let state_bytes = 32 * roster.len() + 32 * 3 + row_ctx.len() + 32 + 4 * MlDsa65::L * N;
    let mut ledger = ConsumedLedger::new(1 << 14);
    // durable fail-closed ledger in a namespace bound to (party, key context, scheme/config)
    let key_ctx: [u8; 32] = e2_shake32(&[b"TALUS-E2-keyctx-v1", &pk.to_bytes()]);
    let mut durable: Option<DurableLedger> = match &cli.ledger_dir {
        Some(root) => Some(DurableLedger::open(root, id, &key_ctx, 1 << 14, "none").map_err(|e| anyhow!("durable ledger open refused: {e:?}"))?),
        None => None,
    };
    let mut durable_note = String::from("durable=none");
    // bind the consumed banks to this entry/attempt and SEAL the allocator before the ledger consumes the entry
    let consumer_cpu = cpu_s() - cpu_after_gen;
    let alloc_summary = alloc_seal(entry_index, cli.attempt)?;
    let post_seal_refused = alloc_triples("post_seal_probe", me, 1).is_err();

    // 8. Online, request 1. Party 1 (in S) is also the coordinator.
    ensure!(["none", "msg", "sid", "quorum"].contains(&cli.req_cheat.as_str()), "--req-cheat none | msg | sid | quorum");
    ensure!(["none", "tag", "leaf"].contains(&cli.r1_cheat.as_str()), "--r1-cheat none | tag | leaf");
    let mut req = Req { sid, quorum: s_set.clone(), msg: msg.to_vec() };
    match cli.req_cheat.as_str() { // TEST fixture: the coordinator's request carries an altered field
        "msg" => req.msg = b"TALUS v535 isolated entry test messagE".to_vec(),
        "sid" => req.sid[0] ^= 1,
        "quorum" => req.quorum = vec![1, 2, 4],
        _ => {}
    }
    let mut preflight_ok = true;
    let mut rows_sent: u64 = 0;
    let mut outcome = String::from("not-in-S");
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let mut r1_request_ms = 0.0f64;
    let mut r1_local_ms = 0.0f64;
    let mut r1_send_ms = 0.0f64;
    let mut r1_wait_ms = 0.0f64;
    let mut r1_reconstruct_ms = 0.0f64;
    if id == 1 {
        for j in [2u32, 3] {
            party.send_to(5_000_000_010, j, &req).await?;
        }
    }
    let mut round1_w1: Option<<MlDsa65 as MlDsaLevel>::S2Vec> = None;
    if in_s {
        let r: Req = if id == 1 {
            req.clone()
        } else {
            party.recv_round::<Req>(5_000_000_010, &[1]).await?.remove(&1).ok_or_else(|| anyhow!("no request"))?
        };
        r1_request_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t_r1_local = Instant::now();
        if let Err(e) = preflight(&r, &sid, &s_set, msg) {
            preflight_ok = false;
            outcome = format!("PREFLIGHT-REJECT reason={e}");
        } else {
        // per-member session; mu captured ONCE from this member's own local message (never the request/a peer)
        let mut sess = MemberSession::new(id, sid);
        sess.capture_mu(local_mu(&pk.to_bytes(), msg)).map_err(|e| anyhow!("capture mu: {e:?}"))?;
        // consume BEFORE the first honest reveal (the ledger refuses a second consumption of this entry)
        if let Some(d) = durable.as_mut() {
            let t_c = Instant::now();
            let dc = sess.consume_durable(d, &s_set, &r.quorum);
            ensure!(dc.is_ok(), "durable consume refused (no row sent): {dc:?}");
            let tomb = d.dir.join(format!("{}.spent", e2_hex(&sid)));
            ensure!(tomb.is_file(), "tombstone missing after consume");
            durable_note = format!("durable=consumed-before-reveal sid={} key_ctx={} consume_ms={:.2} tomb_bytes={}", e2_hex(&sid), e2_hex(&key_ctx), t_c.elapsed().as_secs_f64() * 1e3, std::fs::metadata(&tomb)?.len());
        }
        let consumed = sess.consume(&mut ledger, &s_set, &r.quorum);
        ensure!(consumed.is_ok(), "a fresh entry was refused: {consumed:?}");
        let _cached = sess.row_or_sample(|| (row_ctx.clone(), salt));
        r1_local_ms = t_r1_local.elapsed().as_secs_f64() * 1e3;
        let t_r1_send = Instant::now();
        let others: Vec<u32> = s_set.iter().copied().filter(|&j| j != id).collect();
        let mine = sess.reveal().map_err(|e| anyhow!("reveal: {e:?}"))?;
        // TEST fixture: party 2 (corrupt in this fixture) sends an altered reveal on the real mesh path
        let mut wire = mine.clone();
        if id == 2 {
            match cli.r1_cheat.as_str() {
                "tag" => wire.mu[0][0] ^= 1,
                "leaf" => wire.row[40] ^= 1,
                _ => {}
            }
        }
        for &j in &others {
            party.send_to(5_000_000_011, j, &wire).await?;
            rows_sent += 1;
        }
        r1_send_ms = t_r1_send.elapsed().as_secs_f64() * 1e3;
        let t_r1_wait = Instant::now();
        // keys of `rv` are the mesh's TLS-authenticated peer ids (net_mesh routes by the connection, not frame.from)
        let rv: HashMap<u32, TaggedRowReveal> = party.recv_round(5_000_000_011, &others).await.context("recv Round-1 reveals")?;
        r1_wait_ms = t_r1_wait.elapsed().as_secs_f64() * 1e3;
        let t_r1_reconstruct = Instant::now();
        let mut rset = RevealSet::new(id, sid, sess.mu().ok_or_else(|| anyhow!("no mu"))?, ctx, 32 + V5_ROW_BITS * k, all.clone(), roster.clone(), s_set.clone());
        let own = rset.offer_own(&mine);
        ensure!(own == Offer::Accepted, "own reveal not accepted: {own:?}");
        let mut senders: Vec<u32> = rv.keys().copied().collect();
        senders.sort();
        for pid in senders {
            let _ = rset.offer(pid, None, &rv[&pid]);
        }
        match rset.complete() {
            None => {
                outcome = match &rset.aborted {
                    Some((s, e)) => format!("ROUND1-LEAF-ABORT sender={s} reason={e:?} rejected={:?} challenge_computed=false z_sent=false", rset.rejected),
                    None => format!("ROUND1-MISSING-REVEAL missing={:?} rejected={:?} challenge_computed=false z_sent=false", rset.missing(), rset.rejected),
                };
            }
            Some(revealed) => {
        verify_w1_subset(&all, &roster, &agg, &s_set, &revealed).map_err(|e| anyhow!("subset verify: {e:?}"))?;
        for (pid, rb, _) in &revealed {
            ensure!(rb.len() == 32 + V5_ROW_BITS * k && rb[..32] == ctx, "ctx prefix or length of party {pid}");
        }
        // interpolate every position over S in GF(2^8), then the canonical decoder
        let mut bits = vec![0u8; V5_ROW_BITS * k];
        for (pos, b) in bits.iter_mut().enumerate() {
            let sh: Vec<BitShare> = revealed.iter().map(|(pid, rb, _)| BitShare { x: *pid as u8, value: rb[32 + pos] }).collect();
            *b = bopen(&sh);
        }
        match decode_reconstructed_w1_bits::<MlDsa65>(&bits, V5_ROW_BITS) {
            Ok(w1) => {
                round1_w1 = Some(w1);
                outcome = "ROUND1-ACCEPT".into();
            }
            Err(e) => outcome = format!("ROUND1-REJECT decoder={e:?} challenge_computed=false z_sent=false"),
        }
        r1_reconstruct_ms = t_r1_reconstruct.elapsed().as_secs_f64() * 1e3;
            }
        }
        }
    }
    mark(&mut stage, "round1", t0, b0, &party);
    println!("LATENCY-R1 party={} accepted={} request_ms={:.3} local_ledger_ms={:.3} send_ms={:.3} wait_ms={:.3} reconstruct_ms={:.3} total_ms={:.3}",
        id, round1_w1.is_some(), r1_request_ms, r1_local_ms, r1_send_ms,
        r1_wait_ms, r1_reconstruct_ms, t0.elapsed().as_secs_f64() * 1e3);
    let g_after_r1 = party.send_groups();

    let mut c_hex = String::from("none");
    // 9. Round 2: responses only after an accepted Round-1 word; the coordinator aggregates and verifies.
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    if in_s && preflight_ok {
        let mut c_tilde_opt = None;
        let z_msg: Option<Vec<u32>> = match &round1_w1 {
            Some(w1) => {
                let c_tilde = compute_challenge_hash::<MlDsa65>(w1, msg, &pk);
                c_hex = c_tilde.as_ref().iter().take(8).map(|x| format!("{x:02x}")).collect();
                let c_poly = sample_challenge_poly(c_tilde.as_ref(), MlDsa65::TAU);
                let zi = compute_partial_response_mpc::<MlDsa65>(&signer, &pooled, &c_poly);
                c_tilde_opt = Some(c_tilde);
                Some(s1_flat(&zi))
            }
            None => None,
        };
        if id != 1 {
            party.send_to(5_000_000_020, 1, &z_msg).await?;
            if z_msg.is_some() {
                outcome = "ROUND2-SENT".into();
            }
        } else {
            let zs: HashMap<u32, Option<Vec<u32>>> = party.recv_round(5_000_000_020, &[2, 3]).await.context("recv responses")?;
            let mut all_z: Vec<(u32, Vec<u32>)> = Vec::new();
            if let Some(m) = &z_msg {
                all_z.push((1, m.clone()));
            }
            for (&pid, v) in &zs {
                if let Some(m) = v {
                    all_z.push((pid, m.clone()));
                }
            }
            if all_z.len() == s_set.len() {
                let len = MlDsa65::L * N;
                let mut z = MlDsa65::s1_zero();
                for (pid, v) in &all_z {
                    ensure!(v.len() == len, "response length from {pid}");
                    let lam = lagrange_coefficient(*pid, &s_set).map_err(|e| anyhow!("{e:?}"))? as u64;
                    for c in 0..len {
                        let zp = z.poly_mut(c / N);
                        zp.coeffs[c % N] = ((zp.coeffs[c % N] as u64 + v[c] as u64 % q * lam % q) % q) as u32;
                    }
                }
                let w1 = round1_w1.as_ref().ok_or_else(|| anyhow!("no Round-1 word"))?;
                let c_tilde = c_tilde_opt.clone().ok_or_else(|| anyhow!("no challenge"))?;
                let c_poly = sample_challenge_poly(c_tilde.as_ref(), MlDsa65::TAU);
                if !z.check_norm(MlDsa65::GAMMA1 - MlDsa65::BETA) {
                    outcome = "ROUND2-REJECT zbound".into();
                } else {
                    let az = MlDsa65::mat_vec_mul(&a, &z);
                    let mut hints = Vec::new();
                    for i in 0..MlDsa65::K {
                        let ct1 = pk.t1.poly(i).mul_ntt(&c_poly);
                        for j in 0..N {
                            let ct1_2d = (((ct1.coeffs[j] as u64) << MlDsa65::D) % q) as u32;
                            let r_val = ((az.poly(i).coeffs[j] as u64 + q - ct1_2d as u64) % q) as u32;
                            if high_bits(r_val, MlDsa65::GAMMA2) != w1.poly(i).coeffs[j] {
                                hints.push((i, j));
                            }
                        }
                    }
                    if hints.len() > MlDsa65::OMEGA {
                        outcome = format!("ROUND2-REJECT hints={}", hints.len());
                    } else {
                        let sig = ThresholdSignature::<MlDsa65>::new(c_tilde, z, hints);
                        let ok = sig.verify(&pk, msg);
                        outcome = format!("SIGNED fips_verify={ok}");
                        // TEST-ONLY export for an INDEPENDENT verifier: FIPS pkEncode, sigEncode, message (empty ctx).
                        let hx = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
                        println!("V536-EXPORT pk={} sig={} msg={}", hx(&pk.to_bytes()), hx(&sig.to_bytes()), hx(msg));
                    }
                }
            } else if outcome.starts_with("ROUND1-ACCEPT") {
                outcome = "ROUND2-MISSING-RESPONSES".into();
            }
        }
    }
    mark(&mut stage, "round2", t0, b0, &party);
    let g_after_r2 = party.send_groups();

    // after a preflight rejection the fresh entry must still be unconsumed (checked by consuming it now, outside
    // the protocol, so that the replay check below behaves as in the accepted run)
    let mut fresh_after_reject = String::from("n/a");
    if in_s && !preflight_ok {
        fresh_after_reject = format!("{}", ledger.try_consume(&sid, &s_set, &s_set).is_ok());
        if let Some(d) = durable.as_ref() {
            durable_note = format!("durable_after_reject_spent={}", d.is_spent(&sid));
        }
    }
    // 10. repeat request on the consumed entry: refused before any reveal or response
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let req2 = Req { sid, quorum: s_set.clone(), msg: b"a second message".to_vec() };
    if id == 1 {
        for j in [2u32, 3] {
            party.send_to(5_000_000_030, j, &req2).await?;
        }
    }
    let mut repeat = String::from("n/a");
    if in_s {
        let r: Req = if id == 1 {
            req2.clone()
        } else {
            party.recv_round::<Req>(5_000_000_030, &[1]).await?.remove(&1).ok_or_else(|| anyhow!("no request 2"))?
        };
        if let Some(d) = durable.as_mut() {
            if d.is_spent(&r.sid) {
                let rr = d.try_consume(&r.sid, &s_set, &r.quorum, &[0u8; 64]);
                durable_note.push_str(&format!(" durable_repeat={rr:?}"));
            }
        }
        repeat = match ledger.try_consume(&r.sid, &s_set, &r.quorum) {
            Err(LedgerReject::Replay) => "REFUSED-REPLAY".into(),
            other => format!("UNEXPECTED-{other:?}"),
        };
    }
    mark(&mut stage, "repeat", t0, b0, &party);

    let golden: String = if e4_os() {
        String::from("golden=disabled-in-os-model")
    } else {
    // 11. TEST-ONLY golden diagnostic, AFTER all exposure (outside protocol timing): reveal contributions,
    // recompute FIPS HighBits(A y) and compare with the Round-1 decoded word.
    let mine = Reveal { contribution: s1_flat(&my_contrib), pooled: s1_flat(&pooled) };
    party.broadcast(5_000_000_040, &mine).await?;
    let mut rev: HashMap<u32, Reveal> = party.recv_from_all(5_000_000_040).await?;
    rev.insert(id, mine);
    let len = MlDsa65::L * N;
    let mut y = MlDsa65::s1_zero();
    for c in 0..len {
        let s: u64 = rev.values().map(|r| r.contribution[c] as u64).sum::<u64>() % q;
        y.poly_mut(c / N).coeffs[c % N] = s as u32;
    }
    let wy = MlDsa65::mat_vec_mul(&a, &y);
    let golden = match &round1_w1 {
        Some(w1) => {
            let bad = (0..k).filter(|&c| w1.poly(c / N).coeffs[c % N] as u64 != fips(wy.poly(c / N).coeffs[c % N] as u64, gamma2, q).0).count();
            format!("w1_vs_fips_mismatches={bad}")
        }
        None => "w1_vs_fips=not-decoded".into(),
    };
    golden
    };
    let r1c = cli.r1_cheat.clone();
    let e4q = e4_counts();
    println!(
        "V535 PARTY {id} seed={} attempt={} entry_cheat={} req_cheat={} in_S={in_s} outcome=[{outcome}] preflight_ok={preflight_ok} rows_sent={rows_sent} entry_fresh_after_reject={fresh_after_reject} repeat={repeat} c_tilde8={c_hex} r1_cheat={r1c} profile={} keygen=TEST-fixed-key {e4q} {durable_note} {golden} alloc=[{alloc_summary}] post_seal_alloc_refused={post_seal_refused} delay_ms={} send_groups[gen={},offline_consumer={},commit={},round1={},round2={}] gen_ms={gen_ms:.1} gen_bytes={gen_bytes} gen_cpu_s={gen_cpu:.2} gen_peak_MB={gen_peak:.1} consumer_cpu_s={consumer_cpu:.2} cpu_total_s={:.2} peak_final_MB={:.1} prep_ms={prep_ms:.1} prep_bytes={prep_bytes} state_bytes={state_bytes} setup_ms={setup_ms:.1} {gen_note} {}",
        cli.seed, cli.attempt, cli.entry_cheat, cli.req_cheat, cli.profile, cli.flight_delay_ms, g_after_gen - g_start, g_after_prep - g_after_gen, g_after_commit - g_after_prep, g_after_r1 - g_after_commit, g_after_r2 - g_after_r1, cpu_s(), peak_mb(), stage.join(" ")
    );
    if in_s {
        ensure!(repeat == "REFUSED-REPLAY", "repeat request was not refused");
        if cli.req_cheat != "none" {
            let want = match cli.req_cheat.as_str() { "msg" => "message", "sid" => "sid", _ => "quorum" };
            ensure!(outcome == format!("PREFLIGHT-REJECT reason={want}"), "preflight did not reject the altered {want}: {outcome}");
            ensure!(rows_sent == 0 && fresh_after_reject == "true", "rejection sent rows or consumed the entry");
            ensure!(durable_note == "durable_after_reject_spent=false", "durable tombstone written before/despite a preflight rejection: {durable_note}");
            ensure!(round1_w1.is_none(), "a Round-1 word was decoded after a preflight rejection");
            return Ok(());
        }
        if cli.r1_cheat != "none" {
            if id != 2 {
                let want = if cli.r1_cheat == "leaf" { "ROUND1-LEAF-ABORT" } else { "ROUND1-MISSING-REVEAL" };
                ensure!(outcome.starts_with(want), "honest member did not end Round 1 with {want}: {outcome}");
                ensure!(round1_w1.is_none() && c_hex == "none", "honest member decoded a word or computed a challenge under --r1-cheat");
            }
            return Ok(());
        }
        if cli.ledger_dir.is_some() && cli.req_cheat == "none" && cli.r1_cheat == "none" {
            ensure!(durable_note.contains("durable_repeat=Err(Replay)"), "durable ledger did not refuse the repeat: {durable_note}");
        }
        match cli.entry_cheat.as_str() {
            "none" => {
                ensure!(e4_os() || golden == "w1_vs_fips_mismatches=0", "decoded w1 differs from FIPS HighBits(A y)");
                if id == 1 {
                    ensure!(outcome == "SIGNED fips_verify=true" || outcome.starts_with("ROUND2-REJECT"), "unexpected outcome {outcome}");
                }
            }
            _ => ensure!(outcome.starts_with("ROUND1-REJECT decoder=NonBit { index: 0"), "cor_nonbit was not rejected by the decoder"),
        }
    }
    Ok(())
}

fn gf_lagrange0(ids: &[u8], i: usize) -> u8 {
    let (mut num, mut den) = (1u8, 1u8);
    for (j, &xj) in ids.iter().enumerate() {
        if j != i {
            num = gf_mul(num, xj);
            den = gf_mul(den, xj ^ ids[i]);
        }
    }
    gf_mul(num, gf_inv(den))
}

/// request preflight (Contract c:msg with the entry/quorum checks): run BEFORE ledger consumption and before any
/// row leaves this member. `local_msg` is the message from the member's OWN signing-call input, never the request.
fn preflight(r: &Req, sid: &[u8; 32], bound: &[u32], local_msg: &[u8]) -> std::result::Result<(), &'static str> {
    if &r.sid != sid { return Err("sid"); }
    if r.quorum.as_slice() != bound { return Err("quorum"); }
    if r.msg.as_slice() != local_msg { return Err("message"); }
    Ok(())
}

#[derive(Serialize, Deserialize, Clone)]
struct Req {
    sid: [u8; 32],
    quorum: Vec<u32>,
    msg: Vec<u8>,
}

/// (legacy, untagged) Round-1 reveal; no longer sent on the tagged path, kept for the size comparison and the
/// documented OLD acceptance rule in the tests.
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Serialize, Deserialize, Clone)]
struct RowReveal {
    row: Vec<u8>,
    salt: [u8; 32],
}

// ================= Round-1 reveal tag (sid, mu), per-member session, reveal acceptance =================

/// Round-1 reveal with the session tag. `mu` is carried as two 32-byte halves so serde/bincode encode it as a
/// FIXED 64-byte array (serde derives arrays only up to 32; fixed arrays carry no length prefix in bincode 1).
#[derive(Serialize, Deserialize, Clone, PartialEq, Debug)]
struct TaggedRowReveal {
    sid: [u8; 32],
    mu: [[u8; 32]; 2],
    row: Vec<u8>,
    salt: [u8; 32],
}

fn mu_pack(m: &[u8; 64]) -> [[u8; 32]; 2] {
    let mut a = [[0u8; 32]; 2];
    a[0].copy_from_slice(&m[..32]);
    a[1].copy_from_slice(&m[32..]);
    a
}

fn mu_unpack(a: &[[u8; 32]; 2]) -> [u8; 64] {
    let mut m = [0u8; 64];
    m[..32].copy_from_slice(&a[0]);
    m[32..].copy_from_slice(&a[1]);
    m
}

/// This member's LOCAL message digest: tr = SHAKE256(pk, 64), mu = SHAKE256(tr || 0x00 || 0x00 || M, 64) over the
/// member's own local message M (empty context string). Computed by the member itself; never read from a request
/// or a peer.
fn local_mu(pk_bytes: &[u8], local_msg: &[u8]) -> [u8; 64] {
    let mut tr = [0u8; 64];
    let mut h = Shake256::default();
    h.update(pk_bytes);
    h.finalize_xof().read(&mut tr);
    let mut h = Shake256::default();
    h.update(&tr);
    h.update(&[0u8, 0u8]);
    h.update(local_msg);
    let mut mu = [0u8; 64];
    h.finalize_xof().read(&mut mu);
    mu
}

/// Why a received reveal was not accepted (it is ignored; it never feeds the challenge).
#[derive(Debug, Clone, PartialEq, Eq)]
enum RevealReject {
    /// the session already ended on a leaf mismatch; nothing more is accepted
    SessionAborted,
    SelfSender,
    DeclaredSenderMismatch { transport: u32, declared: u32 },
    NotInQuorum(u32),
    NotAHolder(u32),
    Duplicate(u32),
    BadLength { got: usize, want: usize },
    MissingTag,
    BadSid,
    BadMu,
    BadCtx,
    LeafMismatch(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Offer {
    Accepted,
    Rejected(RevealReject),
}

/// Pure Round-1 acceptance state for ONE member and ONE entry. `offer` takes the TRANSPORT-authenticated sender id;
/// an optional self-declared id (e.g. a frame field) must agree with it but is never used to identify the sender.
/// Only the FIRST valid matching reveal per expected sender is kept. `complete` returns the rows only when every
/// member of the bound quorum S has a valid matching reveal.
struct RevealSet {
    me: u32,
    sid: [u8; 32],
    mu: [u8; 64],
    ctx: [u8; 32],
    row_len: usize,
    holders: Vec<u32>,
    roster: Vec<[u8; 32]>,
    quorum: Vec<u32>,
    /// OLD untagged rule (documentation only): no sid/mu check. Never set on the tagged protocol path.
    legacy: bool,
    accepted: std::collections::BTreeMap<u32, (Vec<u8>, [u8; 32])>,
    rejected: Vec<(u32, RevealReject)>,
    /// set on the first leaf mismatch; the session then ends (no completion, no further acceptance)
    aborted: Option<(u32, RevealReject)>,
}

#[cfg_attr(not(test), allow(dead_code))]
impl RevealSet {
    fn new(me: u32, sid: [u8; 32], mu: [u8; 64], ctx: [u8; 32], row_len: usize, holders: Vec<u32>, roster: Vec<[u8; 32]>, quorum: Vec<u32>) -> Self {
        RevealSet { me, sid, mu, ctx, row_len, holders, roster, quorum, legacy: false, accepted: Default::default(), rejected: vec![], aborted: None }
    }

    /// OLD (untagged) acceptance rule, kept ONLY to document the delayed-row trace in the tests.
    fn legacy_old_rule(me: u32, ctx: [u8; 32], row_len: usize, holders: Vec<u32>, roster: Vec<[u8; 32]>, quorum: Vec<u32>) -> Self {
        let mut s = Self::new(me, [0u8; 32], [0u8; 64], ctx, row_len, holders, roster, quorum);
        s.legacy = true;
        s
    }

    fn validate(&self, sender: u32, declared: Option<u32>, tag: Option<(&[u8; 32], &[[u8; 32]; 2])>, row: &[u8], salt: &[u8; 32]) -> Result<(), RevealReject> {
        if self.aborted.is_some() {
            return Err(RevealReject::SessionAborted);
        }
        if let Some(d) = declared {
            if d != sender {
                return Err(RevealReject::DeclaredSenderMismatch { transport: sender, declared: d });
            }
        }
        if !self.quorum.contains(&sender) {
            return Err(RevealReject::NotInQuorum(sender));
        }
        let pos = self.holders.iter().position(|&h| h == sender).ok_or(RevealReject::NotAHolder(sender))?;
        if pos >= self.roster.len() {
            return Err(RevealReject::NotAHolder(sender));
        }
        if self.accepted.contains_key(&sender) {
            return Err(RevealReject::Duplicate(sender));
        }
        if row.len() != self.row_len {
            return Err(RevealReject::BadLength { got: row.len(), want: self.row_len });
        }
        if !self.legacy {
            let (sid, mu) = tag.ok_or(RevealReject::MissingTag)?;
            if sid != &self.sid {
                return Err(RevealReject::BadSid);
            }
            if mu_unpack(mu) != self.mu {
                return Err(RevealReject::BadMu);
            }
        }
        if row[..32] != self.ctx {
            return Err(RevealReject::BadCtx);
        }
        if commit_row(sender, row, salt) != self.roster[pos] {
            return Err(RevealReject::LeafMismatch(sender));
        }
        Ok(())
    }

    fn record(&mut self, sender: u32, r: Result<(), RevealReject>, row: &[u8], salt: &[u8; 32]) -> Offer {
        match r {
            Ok(()) => {
                self.accepted.insert(sender, (row.to_vec(), *salt));
                Offer::Accepted
            }
            Err(e) => {
                if let RevealReject::LeafMismatch(_) = e {
                    if self.aborted.is_none() {
                        self.aborted = Some((sender, e.clone()));
                    }
                }
                self.rejected.push((sender, e.clone()));
                Offer::Rejected(e)
            }
        }
    }

    /// The member's own reveal (sender = me), checked by the same rules.
    fn offer_own(&mut self, msg: &TaggedRowReveal) -> Offer {
        let me = self.me;
        let r = self.validate(me, None, Some((&msg.sid, &msg.mu)), &msg.row, &msg.salt);
        self.record(me, r, &msg.row, &msg.salt)
    }

    /// A peer's reveal; `transport_sender` is the mesh's authenticated peer id.
    fn offer(&mut self, transport_sender: u32, declared: Option<u32>, msg: &TaggedRowReveal) -> Offer {
        let r = if transport_sender == self.me {
            Err(RevealReject::SelfSender)
        } else {
            self.validate(transport_sender, declared, Some((&msg.sid, &msg.mu)), &msg.row, &msg.salt)
        };
        self.record(transport_sender, r, &msg.row, &msg.salt)
    }

    /// OLD rule only: an untagged reveal (own or peer).
    fn offer_legacy(&mut self, transport_sender: u32, msg: &RowReveal) -> Offer {
        assert!(self.legacy, "offer_legacy on a tagged set");
        let r = self.validate(transport_sender, None, None, &msg.row, &msg.salt);
        self.record(transport_sender, r, &msg.row, &msg.salt)
    }

    fn missing(&self) -> Vec<u32> {
        self.quorum.iter().copied().filter(|j| !self.accepted.contains_key(j)).collect()
    }

    /// Rows for the challenge, sorted by id, only when ALL of S have a valid matching reveal.
    fn complete(&self) -> Option<Vec<(u32, Vec<u8>, [u8; 32])>> {
        if self.aborted.is_some() || !self.missing().is_empty() {
            return None;
        }
        let mut v: Vec<(u32, Vec<u8>, [u8; 32])> = self.quorum.iter().map(|j| {
            let (r, s) = &self.accepted[j];
            (*j, r.clone(), *s)
        }).collect();
        v.sort_by_key(|x| x.0);
        Some(v)
    }
}

/// Cached per-entry row material (the ctx-prefixed row and its leaf opening).
struct RowCache {
    row_ctx: Vec<u8>,
    salt: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SessionErr {
    MuAlreadyCaptured,
    MuNotCaptured,
    NotConsumed,
    NoRow,
    AlreadyRevealed,
    NotRevealed,
    DigestMismatch,
    Spent(LedgerReject),
}

/// Per-member session for one entry: sid, mu captured ONCE, consumed / revealed flags, the cached row and a sample
/// counter (number of times row material was actually sampled for this session).
struct MemberSession {
    #[allow(dead_code)]
    id: u32,
    sid: [u8; 32],
    mu: Option<[u8; 64]>,
    consumed: bool,
    revealed: bool,
    cache: Option<std::sync::Arc<RowCache>>,
    samples: u32,
    sent: Option<TaggedRowReveal>,
}

#[cfg_attr(not(test), allow(dead_code))]
impl MemberSession {
    fn new(id: u32, sid: [u8; 32]) -> Self {
        MemberSession { id, sid, mu: None, consumed: false, revealed: false, cache: None, samples: 0, sent: None }
    }
    fn mu(&self) -> Option<[u8; 64]> {
        self.mu
    }
    fn capture_mu(&mut self, mu: [u8; 64]) -> Result<(), SessionErr> {
        if self.mu.is_some() {
            return Err(SessionErr::MuAlreadyCaptured);
        }
        self.mu = Some(mu);
        Ok(())
    }
    /// Consume the entry in this member's ledger BEFORE any reveal; a spent entry is refused.
    fn consume(&mut self, ledger: &mut ConsumedLedger, bound: &[u32], request_quorum: &[u32]) -> Result<(), SessionErr> {
        ledger.try_consume(&self.sid, bound, request_quorum).map_err(SessionErr::Spent)?;
        self.consumed = true;
        Ok(())
    }
    /// The cached row; `sample` runs at most once per session.
    fn row_or_sample(&mut self, sample: impl FnOnce() -> (Vec<u8>, [u8; 32])) -> std::sync::Arc<RowCache> {
        if self.cache.is_none() {
            let (row_ctx, salt) = sample();
            self.samples += 1;
            self.cache = Some(std::sync::Arc::new(RowCache { row_ctx, salt }));
        }
        self.cache.clone().unwrap()
    }
    /// consume through the durable ledger (its record carries this session's captured digest).
    fn consume_durable(&mut self, d: &mut DurableLedger, bound: &[u32], request_quorum: &[u32]) -> std::result::Result<(), DurableReject> {
        let mu = self.mu.ok_or_else(|| DurableReject::PersistFailed("mu not captured".into()))?;
        d.try_consume(&self.sid, bound, request_quorum, &mu)?;
        self.consumed = true;
        Ok(())
    }
    /// The ONE reveal of this session: requires mu captured, the entry consumed here, the row cached, not yet revealed.
    fn reveal(&mut self) -> Result<TaggedRowReveal, SessionErr> {
        let mu = self.mu.ok_or(SessionErr::MuNotCaptured)?;
        if !self.consumed {
            return Err(SessionErr::NotConsumed);
        }
        if self.revealed {
            return Err(SessionErr::AlreadyRevealed);
        }
        let c = self.cache.as_ref().ok_or(SessionErr::NoRow)?;
        let m = TaggedRowReveal { sid: self.sid, mu: mu_pack(&mu), row: c.row_ctx.clone(), salt: c.salt };
        self.revealed = true;
        self.sent = Some(m.clone());
        Ok(m)
    }
    /// Same-digest continuation: retransmit the SAME message (no fresh sampling); refused under another digest.
    fn resend_same_digest(&self, mu: &[u8; 64]) -> Result<TaggedRowReveal, SessionErr> {
        let sent = self.sent.as_ref().ok_or(SessionErr::NotRevealed)?;
        if mu_unpack(&sent.mu) != *mu {
            return Err(SessionErr::DigestMismatch);
        }
        Ok(sent.clone())
    }
}


// ============================ Durable fail-closed one-use ledger (TEST harness) ============================
// Storage: one tombstone file per consumed entry, created with create_new (atomic) inside a directory bound to
// (party, key context, scheme/config). From the moment create_new succeeds the sid is irreversibly blocked, whatever
// happens to the write. A record is acknowledged only after write + flush + sync_all. Open refuses (fail closed) on
// any entry that is not LOCK or a complete, canonical, checksum-valid tombstone of this namespace; nothing is repaired,
// truncated, skipped or deleted. The checksum detects damage; it is NOT a MAC against whoever controls the disk.
const E2_TAG: &str = "TALUS-E2LEDGER";
const E2_VER: &str = "v1";
const E2_MAX_MSG: u64 = 1 << 20;

#[derive(Debug, Clone, PartialEq, Eq)]
enum DurableReject {
    QuorumMismatch,
    Replay,
    CapReached,
    PersistFailed(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum OpenReject {
    /// LOCK exists (live or stale): refused; never deleted automatically
    Busy(String),
    /// malformed / unchecked / unexpected entry or storage error
    FailClosed(String),
}

fn e2_hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn e2_unhex(s: &str, n: usize) -> Option<Vec<u8>> {
    if s.len() != 2 * n || !s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
        return None;
    }
    (0..n).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect()
}

fn e2_shake32(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Shake256::default();
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    let mut o = [0u8; 32];
    h.finalize_xof().read(&mut o);
    o
}

/// Namespace from TRUSTED local values only (party id, key context, scheme/config); never from a request.
fn e2_namespace(party: u32, key_ctx: &[u8; 32]) -> [u8; 32] {
    e2_shake32(&[b"TALUS-E2-ns-v1", b"ML-DSA-65", b"C5T3", &party.to_le_bytes(), key_ctx])
}

fn e2_quorum_str(q: &[u32]) -> Option<String> {
    let mut v = q.to_vec();
    v.sort_unstable();
    if v.is_empty() || v.len() > 5 || v.windows(2).any(|w| w[0] == w[1]) || v.iter().any(|&x| x == 0 || x > 255) {
        return None;
    }
    Some(v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

fn e2_record(party: u32, ns: &[u8; 32], sid: &[u8; 32], quorum: &str, mu: &[u8; 64]) -> String {
    let body = format!("{E2_TAG} {E2_VER} party={party} ns={} sid={} quorum={quorum} mu={}", e2_hex(ns), e2_hex(sid), e2_hex(mu));
    let chk = e2_shake32(&[b"TALUS-E2-chk-v1", body.as_bytes()]);
    format!("{body} chk={}\n", e2_hex(&chk))
}

fn e2_field<'a>(f: &[&'a str], i: usize, k: &str) -> std::result::Result<&'a str, String> {
    f[i].strip_prefix(k).ok_or(format!("field {k}"))
}

/// Strict parse of ONE complete tombstone; returns its sid. Any deviation is an error (fail closed).
fn e2_parse(bytes: &[u8], party: u32, ns: &[u8; 32]) -> std::result::Result<[u8; 32], String> {
    let s = std::str::from_utf8(bytes).map_err(|_| "not utf8".to_string())?;
    let line = s.strip_suffix('\n').ok_or("missing newline")?;
    if line.contains('\n') || line.contains('\r') {
        return Err("extra line".into());
    }
    let (body, chk) = line.rsplit_once(" chk=").ok_or("no checksum")?;
    let chk = e2_unhex(chk, 32).ok_or("bad checksum hex")?;
    if chk[..] != e2_shake32(&[b"TALUS-E2-chk-v1", body.as_bytes()])[..] {
        return Err("checksum mismatch".into());
    }
    let f: Vec<&str> = body.split(' ').collect();
    if f.len() != 7 || f[0] != E2_TAG || f[1] != E2_VER {
        return Err("bad header".into());
    }
    let ps = e2_field(&f, 2, "party=")?;
    let p: u32 = ps.parse().map_err(|_| "party".to_string())?;
    if p != party || ps != p.to_string() {
        return Err("party mismatch".into());
    }
    if e2_unhex(e2_field(&f, 3, "ns=")?, 32).ok_or("ns hex")?[..] != ns[..] {
        return Err("namespace mismatch".into());
    }
    let sidv = e2_unhex(e2_field(&f, 4, "sid=")?, 32).ok_or("sid hex")?;
    let qs = e2_field(&f, 5, "quorum=")?;
    let q: Vec<u32> = qs.split(',').map(|x| x.parse::<u32>()).collect::<std::result::Result<_, _>>().map_err(|_| "quorum".to_string())?;
    if e2_quorum_str(&q).as_deref() != Some(qs) {
        return Err("quorum not canonical".into());
    }
    e2_unhex(e2_field(&f, 6, "mu=")?, 64).ok_or("mu hex")?;
    let mut sid = [0u8; 32];
    sid.copy_from_slice(&sidv);
    Ok(sid)
}

/// capture this member's own local input ONCE (regular file, bounded, size stable while reading).
fn e2_capture_msg(p: &std::path::Path) -> Result<Vec<u8>> {
    use std::io::Read;
    let lmd = std::fs::symlink_metadata(p).with_context(|| format!("--msg-file {}", p.display()))?;
    ensure!(!lmd.file_type().is_symlink(), "--msg-file must not be a symlink");
    let f = std::fs::File::open(p).with_context(|| format!("open --msg-file {}", p.display()))?;
    let md = f.metadata().context("--msg-file metadata")?;
    ensure!(md.is_file() && md.len() <= E2_MAX_MSG, "--msg-file must be a regular file of at most 1 MiB");
    let mut b = Vec::new();
    f.take(E2_MAX_MSG + 1).read_to_end(&mut b).context("read --msg-file")?;
    ensure!(b.len() as u64 <= E2_MAX_MSG && b.len() as u64 == md.len(), "--msg-file changed while it was read");
    Ok(b)
}

struct DurableLedger {
    dir: PathBuf,
    party: u32,
    ns: [u8; 32],
    spent: std::collections::HashSet<[u8; 32]>,
    cap: usize,
    /// TEST fault: none | persist-fail | kill-mid-write | kill-after-commit
    fault: String,
    /// rev2: per-open token written into LOCK; Drop removes LOCK only if it still holds this token
    lock_token: String,
}

impl DurableLedger {
    fn open(root: &std::path::Path, party: u32, key_ctx: &[u8; 32], cap: usize, fault: &str) -> std::result::Result<Self, OpenReject> {
        let ns = e2_namespace(party, key_ctx);
        let dir = root.join(format!("p{party}-{}", e2_hex(&ns[..16])));
        std::fs::create_dir_all(&dir).map_err(|e| OpenReject::FailClosed(format!("mkdir: {e}")))?;
        let lock = dir.join("LOCK");
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let lock_token = e2_hex(&e2_shake32(&[b"TALUS-E2-lock-v1", &std::process::id().to_le_bytes(), &nanos.to_le_bytes(), dir.to_string_lossy().as_bytes()]));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&lock) {
            Ok(mut f) => {
                use std::io::Write;
                let w = writeln!(f, "pid={} token={lock_token}", std::process::id()).and_then(|_| f.sync_all());
                if let Err(e) = w {
                    // we created it; remove it and refuse
                    drop(f);
                    let _ = std::fs::remove_file(&lock);
                    return Err(OpenReject::FailClosed(format!("lock write: {e}")));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => return Err(OpenReject::Busy(lock.display().to_string())),
            Err(e) => return Err(OpenReject::FailClosed(format!("lock: {e}"))),
        }
        // from here on Drop releases OUR lock
        let mut me = DurableLedger { dir, party, ns, spent: Default::default(), cap, fault: fault.to_string(), lock_token };
        let rd = std::fs::read_dir(&me.dir).map_err(|e| OpenReject::FailClosed(format!("read_dir: {e}")))?;
        for ent in rd {
            let ent = ent.map_err(|e| OpenReject::FailClosed(format!("dir entry: {e}")))?;
            let name = ent.file_name().into_string().map_err(|_| OpenReject::FailClosed("non-utf8 name".into()))?;
            if name == "LOCK" {
                continue;
            }
            let ft = ent.file_type().map_err(|e| OpenReject::FailClosed(format!("type {name}: {e}")))?;
            let sid_hex = name
                .strip_suffix(".spent")
                .filter(|_| ft.is_file())
                .ok_or_else(|| OpenReject::FailClosed(format!("unexpected entry {name}")))?;
            let sidv = e2_unhex(sid_hex, 32).ok_or_else(|| OpenReject::FailClosed(format!("bad name {name}")))?;
            let bytes = std::fs::read(ent.path()).map_err(|e| OpenReject::FailClosed(format!("read {name}: {e}")))?;
            let got = e2_parse(&bytes, party, &me.ns).map_err(|e| OpenReject::FailClosed(format!("{name}: {e}")))?;
            if got[..] != sidv[..] {
                return Err(OpenReject::FailClosed(format!("{name}: sid does not match the file name")));
            }
            me.spent.insert(got);
        }
        Ok(me)
    }

    fn tomb(&self, sid: &[u8; 32]) -> PathBuf {
        self.dir.join(format!("{}.spent", e2_hex(sid)))
    }

    fn is_spent(&self, sid: &[u8; 32]) -> bool {
        self.spent.contains(sid) || self.tomb(sid).exists()
    }

    /// Quorum binding, replay, cap, then create_new + write + flush + sync_all; Ok only after sync_all.
    /// Every restart of a spent entry is refused (even with the same digest).
    fn try_consume(&mut self, sid: &[u8; 32], bound: &[u32], request_quorum: &[u32], mu: &[u8; 64]) -> std::result::Result<(), DurableReject> {
        let (Some(qb), Some(qr)) = (e2_quorum_str(bound), e2_quorum_str(request_quorum)) else {
            return Err(DurableReject::QuorumMismatch);
        };
        if qb != qr {
            return Err(DurableReject::QuorumMismatch);
        }
        if self.is_spent(sid) {
            return Err(DurableReject::Replay);
        }
        if self.spent.len() >= self.cap {
            return Err(DurableReject::CapReached);
        }
        let path = self.tomb(sid);
        let rec = e2_record(self.party, &self.ns, sid, &qb, mu);
        let mut f = match std::fs::OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => return Err(DurableReject::Replay),
            Err(e) => {
                self.spent.insert(*sid);
                return Err(DurableReject::PersistFailed(format!("create: {e}")));
            }
        };
        // the sid is now irreversibly blocked; an uncertain write leaves it spent (no retry)
        self.spent.insert(*sid);
        use std::io::Write;
        let b = rec.as_bytes();
        match self.fault.as_str() {
            "persist-fail" => return Err(DurableReject::PersistFailed("TEST injected writer failure after create".into())),
            "kill-mid-write" => {
                let _ = f.write_all(&b[..b.len() / 2]);
                let _ = f.sync_all();
                std::process::abort();
            }
            _ => {}
        }
        f.write_all(b).map_err(|e| DurableReject::PersistFailed(format!("write: {e}")))?;
        f.flush().map_err(|e| DurableReject::PersistFailed(format!("flush: {e}")))?;
        f.sync_all().map_err(|e| DurableReject::PersistFailed(format!("sync: {e}")))?;
        if self.fault == "kill-after-commit" {
            std::process::abort();
        }
        Ok(())
    }
}

impl Drop for DurableLedger {
    fn drop(&mut self) {
        // releases the LOCK only if it still carries THIS open's token (a LOCK re-created by another process is kept)
        let lock = self.dir.join("LOCK");
        if let Ok(s) = std::fs::read_to_string(&lock) {
            if s.trim_end().ends_with(&format!("token={}", self.lock_token)) {
                let _ = std::fs::remove_file(&lock);
            }
        }
    }
}

/// TEST: no-GEN probe of the durable ledger with the real MemberSession consume/reveal gate.
fn ledger_probe(cli: &Cli, op: &str) -> Result<()> {
    let id = cli.id.ok_or_else(|| anyhow!("--id"))?;
    ensure!(["none", "persist-fail", "kill-mid-write", "kill-after-commit"].contains(&cli.probe_fault.as_str()), "unknown --probe-fault");
    ensure!(op == "open" || op == "consume", "--ledger-probe open | consume");
    let msg = e2_capture_msg(cli.msg_file.as_ref().ok_or_else(|| anyhow!("--msg-file"))?)?;
    let root = cli.ledger_dir.clone().ok_or_else(|| anyhow!("--ledger-dir"))?;
    let kc = e2_unhex(cli.probe_key_ctx_hex.as_deref().unwrap_or(""), 32).ok_or_else(|| anyhow!("--probe-key-ctx-hex"))?;
    let mut key_ctx = [0u8; 32];
    key_ctx.copy_from_slice(&kc);
    let mut l = match DurableLedger::open(&root, id, &key_ctx, 1 << 14, &cli.probe_fault) {
        Ok(l) => l,
        Err(e) => {
            println!("PROBE party={id} open=REFUSED {e:?} rows_sent=0");
            return Ok(());
        }
    };
    println!("PROBE party={id} open=OK spent={}", l.spent.len());
    if op == "consume" {
        let sv = e2_unhex(cli.probe_sid_hex.as_deref().unwrap_or(""), 32).ok_or_else(|| anyhow!("--probe-sid-hex"))?;
        let mut sid = [0u8; 32];
        sid.copy_from_slice(&sv);
        let q: Vec<u32> = cli.probe_quorum.split(',').map(|x| x.parse::<u32>()).collect::<std::result::Result<_, _>>()?;
        let mut sess = MemberSession::new(id, sid);
        sess.capture_mu(local_mu(&key_ctx, &msg)).map_err(|e| anyhow!("{e:?}"))?;
        let r = sess.consume_durable(&mut l, &q, &q);
        // TEST placeholder row (public); reveal() succeeds only if the durable consume succeeded
        let _ = sess.row_or_sample(|| (vec![0u8; 32], [0u8; 32]));
        let rows = if sess.reveal().is_ok() { 1 } else { 0 };
        println!("PROBE party={id} consume={r:?} rows_sent={rows}");
    }
    Ok(())
}

#[cfg(test)]
mod v647_tests {
    use super::*;

    fn tdir(name: &str) -> PathBuf {
        let base = std::env::var("TALUS_E2_TEST_DIR").map(PathBuf::from).unwrap_or_else(|_| std::env::temp_dir().join("talus_v647_tests"));
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let d = base.join(format!("{name}-{}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        d
    }
    const K1: [u8; 32] = [1u8; 32];
    const K2: [u8; 32] = [2u8; 32];
    const MU: [u8; 64] = [5u8; 64];
    const MU2: [u8; 64] = [6u8; 64];
    const SA: [u8; 32] = [0xaa; 32];
    const SB: [u8; 32] = [0xbb; 32];
    const Q: [u32; 3] = [1, 2, 3];

    #[test]
    fn g1_clean_reopen_replay() {
        let root = tdir("g1");
        {
            let mut l = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
            assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Ok(()));
        }
        let mut l = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
        assert!(l.spent.contains(&SA));
        assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Err(DurableReject::Replay));
        assert_eq!(l.try_consume(&SA, &Q, &Q, &MU2), Err(DurableReject::Replay));
        assert_eq!(l.try_consume(&SB, &Q, &Q, &MU), Ok(()));
        println!("TEST g1: reopen keeps spent; same and different digest both refused");
    }

    #[test]
    fn g2_quorum_and_namespace() {
        let root = tdir("g2");
        let mut l1 = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
        assert_eq!(l1.try_consume(&SA, &Q, &[1, 2, 4], &MU), Err(DurableReject::QuorumMismatch));
        assert!(!l1.tomb(&SA).exists());
        assert_eq!(l1.try_consume(&SA, &Q, &Q, &MU), Ok(()));
        let a_bytes = std::fs::read(l1.tomb(&SA)).unwrap();
        // another key context or party: a separate namespace directory
        let l2 = DurableLedger::open(&root, 1, &K2, 16, "none").unwrap();
        let l3 = DurableLedger::open(&root, 2, &K1, 16, "none").unwrap();
        assert_ne!(l1.dir, l2.dir);
        assert_ne!(l1.dir, l3.dir);
        assert!(!l2.is_spent(&SA) && !l3.is_spent(&SA));
        // a tombstone copied from another namespace is refused at open
        let d2 = l2.dir.clone();
        drop(l2);
        std::fs::write(d2.join(format!("{}.spent", e2_hex(&SA))), &a_bytes).unwrap();
        match DurableLedger::open(&root, 1, &K2, 16, "none") {
            Err(OpenReject::FailClosed(e)) => assert!(e.contains("namespace mismatch"), "{e}"),
            other => panic!("cross-namespace record accepted: {:?}", other.map(|_| ())),
        }
        println!("TEST g2: quorum mismatch writes nothing; namespaces separate; cross-namespace record fails closed");
    }

    #[test]
    fn g3_malformed_records_fail_closed() {
        let rec = e2_record(1, &e2_namespace(1, &K1), &SA, "1,2,3", &MU);
        let b = rec.as_bytes().to_vec();
        let at = |pat: &str| rec.find(pat).unwrap();
        let mut bad_chk = rec.clone().into_bytes();
        let i = at("mu=") + 5;
        bad_chk[i] = if bad_chk[i] == b'0' { b'1' } else { b'0' };
        let cases: Vec<(&str, String, Vec<u8>)> = vec![
            ("empty", format!("{}.spent", e2_hex(&SA)), vec![]),
            ("torn before sid", format!("{}.spent", e2_hex(&SA)), b[..at("sid=")].to_vec()),
            ("torn mid sid", format!("{}.spent", e2_hex(&SA)), b[..at("sid=") + 20].to_vec()),
            ("torn mid digest", format!("{}.spent", e2_hex(&SA)), b[..at("mu=") + 40].to_vec()),
            ("missing newline", format!("{}.spent", e2_hex(&SA)), b[..b.len() - 1].to_vec()),
            ("checksum invalid", format!("{}.spent", e2_hex(&SA)), bad_chk),
            ("two records", format!("{}.spent", e2_hex(&SA)), [b.clone(), b.clone()].concat()),
            ("name/sid mismatch", format!("{}.spent", e2_hex(&SB)), b.clone()),
            ("uppercase name", format!("{}.spent", e2_hex(&SA).to_uppercase()), b.clone()),
            ("unexpected file", "notes.txt".to_string(), b"x".to_vec()),
        ];
        let n = cases.len();
        for (name, file, bytes) in cases {
            let root = tdir("g3");
            let dir = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap().dir.clone();
            let p = dir.join(&file);
            std::fs::write(&p, &bytes).unwrap();
            match DurableLedger::open(&root, 1, &K1, 16, "none") {
                Err(OpenReject::FailClosed(_)) => {}
                other => panic!("{name}: not fail-closed: {:?}", other.map(|_| ())),
            }
            assert_eq!(std::fs::read(&p).unwrap(), bytes, "{name}: bytes not preserved");
            assert!(!dir.join("LOCK").exists(), "{name}: refused open left a LOCK");
        }
        println!("TEST g3: {n} malformed/torn/unexpected cases fail closed with bytes preserved");
    }

    #[test]
    fn g4_lock_contention_and_stale_lock() {
        let root = tdir("g4");
        let l = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
        let dir = l.dir.clone();
        assert!(matches!(DurableLedger::open(&root, 1, &K1, 16, "none"), Err(OpenReject::Busy(_))));
        drop(l);
        assert!(DurableLedger::open(&root, 1, &K1, 16, "none").is_ok());
        // stale LOCK (as left by a killed process): refused, and still refused on retry (never auto-deleted)
        std::fs::write(dir.join("LOCK"), b"pid=999999\n").unwrap();
        assert!(matches!(DurableLedger::open(&root, 1, &K1, 16, "none"), Err(OpenReject::Busy(_))));
        assert!(matches!(DurableLedger::open(&root, 1, &K1, 16, "none"), Err(OpenReject::Busy(_))));
        assert!(dir.join("LOCK").exists());
        // operator removal in this verified, stopped test fixture
        assert!(dir.starts_with(&root));
        std::fs::remove_file(dir.join("LOCK")).unwrap();
        assert!(DurableLedger::open(&root, 1, &K1, 16, "none").is_ok());
        println!("TEST g4: second open Busy; stale LOCK refused and kept; operator removal then open OK");
    }

    #[test]
    fn g5_persist_failure_sends_no_row_and_blocks_entry() {
        let root = tdir("g5");
        {
            let mut l = DurableLedger::open(&root, 1, &K1, 16, "persist-fail").unwrap();
            let mut sess = MemberSession::new(1, SA);
            sess.capture_mu(MU).unwrap();
            let r = sess.consume_durable(&mut l, &Q, &Q);
            assert!(matches!(r, Err(DurableReject::PersistFailed(_))), "{r:?}");
            let _ = sess.row_or_sample(|| (vec![0u8; 32], [0u8; 32]));
            assert!(matches!(sess.reveal(), Err(SessionErr::NotConsumed)));
            assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Err(DurableReject::Replay));
        }
        // the incomplete tombstone keeps the entry blocked and the ledger fails closed on reopen
        assert!(matches!(DurableLedger::open(&root, 1, &K1, 16, "none"), Err(OpenReject::FailClosed(_))));
        println!("TEST g5: persist failure -> no reveal, entry blocked, reopen fails closed");
    }

    #[test]
    fn g7_lock_token_and_capture_and_dir_entry() {
        // Drop keeps a LOCK that another open re-created (different token)
        let root = tdir("g7");
        let l = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
        let lock = l.dir.join("LOCK");
        std::fs::write(&lock, b"pid=1 token=someone-else\n").unwrap();
        drop(l);
        assert!(lock.exists(), "Drop removed a LOCK it does not own");
        std::fs::remove_file(&lock).unwrap();
        // a DIRECTORY named like a tombstone fails closed; a valid tombstone beside it survives the refusal
        let mut l = DurableLedger::open(&root, 1, &K1, 16, "none").unwrap();
        assert_eq!(l.try_consume(&SA, &Q, &Q, &MU), Ok(()));
        let good = l.tomb(&SA);
        let gbytes = std::fs::read(&good).unwrap();
        std::fs::create_dir(l.dir.join(format!("{}.spent", e2_hex(&SB)))).unwrap();
        drop(l);
        assert!(matches!(DurableLedger::open(&root, 1, &K1, 16, "none"), Err(OpenReject::FailClosed(_))));
        assert_eq!(std::fs::read(&good).unwrap(), gbytes);
        // message capture: regular bounded file only
        let d = tdir("g7m");
        let small = d.join("m.txt");
        std::fs::write(&small, b"hello").unwrap();
        assert_eq!(e2_capture_msg(&small).unwrap(), b"hello".to_vec());
        let big = d.join("big.txt");
        std::fs::write(&big, vec![0u8; (E2_MAX_MSG + 1) as usize]).unwrap();
        assert!(e2_capture_msg(&big).is_err());
        assert!(e2_capture_msg(&d).is_err());
        assert!(e2_capture_msg(&d.join("missing.txt")).is_err());
        println!("TEST g7: foreign LOCK kept; dir entry fails closed, valid tombstone kept; capture bounded/regular only");
    }

    #[test]
    fn g6_record_strictness() {
        let ns = e2_namespace(1, &K1);
        let rec = e2_record(1, &ns, &SA, "1,2,3", &MU);
        assert_eq!(e2_parse(rec.as_bytes(), 1, &ns), Ok(SA));
        assert!(e2_parse(rec.as_bytes(), 2, &ns).is_err());
        assert!(e2_parse(rec.replace("quorum=1,2,3", "quorum=3,2,1").as_bytes(), 1, &ns).is_err());
        assert!(e2_parse(rec.replace('\n', "\r\n").as_bytes(), 1, &ns).is_err());
        assert_eq!(e2_quorum_str(&[3, 1, 2]).as_deref(), Some("1,2,3"));
        assert!(e2_quorum_str(&[1, 1, 2]).is_none() && e2_quorum_str(&[0, 1]).is_none());
        println!("TEST g6: strict canonical parse");
    }
}

#[cfg(test)]
mod v629_tests {
    use super::*;

    /// (f) a leaf mismatch from a quorum member ends the session: a later VALID frame from the same sender, or from
    /// anyone, is refused, and the set never completes (no challenge is computed).
    #[test]
    fn f_leaf_mismatch_ends_session() {
        let mu1 = mu_for(b"message one");
        let mut s = set_for(1, mu1);
        assert_eq!(s.offer_own(&msg(1, mu1)), Offer::Accepted);
        assert_eq!(s.offer(3, None, &msg(3, mu1)), Offer::Accepted);
        let mut bad = msg(2, mu1);
        bad.row[40] ^= 1;
        assert_eq!(s.offer(2, None, &bad), Offer::Rejected(RevealReject::LeafMismatch(2)));
        assert_eq!(s.offer(2, None, &msg(2, mu1)), Offer::Rejected(RevealReject::SessionAborted));
        assert!(s.complete().is_none());
        assert_eq!(s.aborted, Some((2, RevealReject::LeafMismatch(2))));
        // a BAD TAG (another session's digest) does not end the session: the valid reveal is still accepted
        let mu2 = mu_for(b"message two");
        let mut s2 = set_for(1, mu1);
        assert_eq!(s2.offer_own(&msg(1, mu1)), Offer::Accepted);
        assert_eq!(s2.offer(2, None, &msg(2, mu2)), Offer::Rejected(RevealReject::BadMu));
        assert_eq!(s2.offer(2, None, &msg(2, mu1)), Offer::Accepted);
        assert_eq!(s2.offer(3, None, &msg(3, mu1)), Offer::Accepted);
        assert!(s2.complete().is_some());
        println!("TEST f: leaf mismatch ends the session; a wrong-digest reveal does not");
    }

    const S: [u32; 3] = [1, 2, 3];
    const HOLDERS: [u32; 5] = [1, 2, 3, 4, 5];
    const SID: [u8; 32] = [7u8; 32];
    const CTX: [u8; 32] = [9u8; 32];
    const K_SMALL: usize = 4;

    fn row_len(k: usize) -> usize {
        32 + V5_ROW_BITS * k
    }
    fn row_of(id: u32, k: usize) -> Vec<u8> {
        let mut r = CTX.to_vec();
        for i in 0..V5_ROW_BITS * k {
            r.push(((i as u32 * 31 + id * 7) & 1) as u8);
        }
        r
    }
    fn salt_of(id: u32) -> [u8; 32] {
        [id as u8 ^ 0x5a; 32]
    }
    fn roster() -> Vec<[u8; 32]> {
        HOLDERS.iter().map(|&j| commit_row(j, &row_of(j, K_SMALL), &salt_of(j))).collect()
    }
    fn mu_for(m: &[u8]) -> [u8; 64] {
        local_mu(b"test-pk-fixture", m)
    }
    fn set_for(me: u32, mu: [u8; 64]) -> RevealSet {
        RevealSet::new(me, SID, mu, CTX, row_len(K_SMALL), HOLDERS.to_vec(), roster(), S.to_vec())
    }
    fn msg(id: u32, mu: [u8; 64]) -> TaggedRowReveal {
        TaggedRowReveal { sid: SID, mu: mu_pack(&mu), row: row_of(id, K_SMALL), salt: salt_of(id) }
    }
    fn legacy_msg(id: u32) -> RowReveal {
        RowReveal { row: row_of(id, K_SMALL), salt: salt_of(id) }
    }

    /// (a) delayed-row trace: h1 under mu1, h2 under mu2, same entry; member 3 (corrupt) sends each honest member a
    /// reveal tagged with THAT member's digest. Tagged: neither completes. OLD untagged rule: both would complete.
    #[test]
    fn a_delayed_row_trace_tagged_vs_legacy() {
        let (mu1, mu2) = (mu_for(b"message one"), mu_for(b"message two"));
        assert_ne!(mu1, mu2);
        let mut h1 = set_for(1, mu1);
        let mut h2 = set_for(2, mu2);
        assert_eq!(h1.offer_own(&msg(1, mu1)), Offer::Accepted);
        assert_eq!(h2.offer_own(&msg(2, mu2)), Offer::Accepted);
        assert_eq!(h1.offer(2, None, &msg(2, mu2)), Offer::Rejected(RevealReject::BadMu));
        assert_eq!(h2.offer(1, None, &msg(1, mu1)), Offer::Rejected(RevealReject::BadMu));
        assert_eq!(h1.offer(3, None, &msg(3, mu1)), Offer::Accepted);
        assert_eq!(h2.offer(3, None, &msg(3, mu2)), Offer::Accepted);
        assert!(h1.complete().is_none() && h2.complete().is_none(), "tagged: no challenge at either member");
        assert_eq!(h1.missing(), vec![2]);
        assert_eq!(h2.missing(), vec![1]);
        // OLD untagged rule (documentation of the trace only): the same rows complete at BOTH members, each of which
        // would then compute a challenge on its own local message -> incompatible responses.
        let mut o1 = RevealSet::legacy_old_rule(1, CTX, row_len(K_SMALL), HOLDERS.to_vec(), roster(), S.to_vec());
        let mut o2 = RevealSet::legacy_old_rule(2, CTX, row_len(K_SMALL), HOLDERS.to_vec(), roster(), S.to_vec());
        for j in S {
            assert_eq!(o1.offer_legacy(j, &legacy_msg(j)), Offer::Accepted);
            assert_eq!(o2.offer_legacy(j, &legacy_msg(j)), Offer::Accepted);
        }
        assert!(o1.complete().is_some() && o2.complete().is_some(), "OLD rule completes for both");
    }

    /// (b) rejections before any challenge/response.
    #[test]
    fn b_rejections_before_challenge() {
        let mu1 = mu_for(b"message one");
        let mu2 = mu_for(b"message two");
        let fresh = || {
            let mut s = set_for(1, mu1);
            assert_eq!(s.offer_own(&msg(1, mu1)), Offer::Accepted);
            s
        };
        let cases: Vec<(&str, u32, Option<u32>, TaggedRowReveal, RevealReject)> = vec![
            ("bad sid", 2, None, { let mut m = msg(2, mu1); m.sid[0] ^= 1; m }, RevealReject::BadSid),
            ("bad mu", 2, None, msg(2, mu2), RevealReject::BadMu),
            ("holder not in S", 4, None, msg(4, mu1), RevealReject::NotInQuorum(4)),
            ("unknown sender", 9, None, msg(2, mu1), RevealReject::NotInQuorum(9)),
            ("transport/declared mismatch", 2, Some(3), msg(2, mu1), RevealReject::DeclaredSenderMismatch { transport: 2, declared: 3 }),
            ("self as peer", 1, None, msg(1, mu1), RevealReject::SelfSender),
            ("row of 3 under transport 2", 2, None, msg(3, mu1), RevealReject::LeafMismatch(2)),
            ("bad salt", 2, None, { let mut m = msg(2, mu1); m.salt[0] ^= 1; m }, RevealReject::LeafMismatch(2)),
            ("flipped row bit", 2, None, { let mut m = msg(2, mu1); m.row[40] ^= 1; m }, RevealReject::LeafMismatch(2)),
            ("bad ctx", 2, None, { let mut m = msg(2, mu1); m.row[0] ^= 1; m }, RevealReject::BadCtx),
            ("short row", 2, None, { let mut m = msg(2, mu1); m.row.pop(); m }, RevealReject::BadLength { got: row_len(K_SMALL) - 1, want: row_len(K_SMALL) }),
            ("long row", 2, None, { let mut m = msg(2, mu1); m.row.push(0); m }, RevealReject::BadLength { got: row_len(K_SMALL) + 1, want: row_len(K_SMALL) }),
        ];
        let n = cases.len();
        for (name, from, decl, m, want) in cases {
            let mut s = fresh();
            let is_leaf = matches!(want, RevealReject::LeafMismatch(_));
            assert_eq!(s.offer(from, decl, &m), Offer::Rejected(want), "{name}");
            let after = s.offer(3, None, &msg(3, mu1));
            if is_leaf {
                assert_eq!(after, Offer::Rejected(RevealReject::SessionAborted), "{name}: leaf mismatch must end the session");
            } else {
                assert_eq!(after, Offer::Accepted, "{name}");
            }
            assert!(s.complete().is_none(), "{name}: completed after a rejection");
            assert!(!s.accepted.contains_key(&9) && !s.accepted.contains_key(&4));
        }
        // duplicates: first valid kept, a later different one from the same transport sender ignored
        let mut s = fresh();
        assert_eq!(s.offer(2, None, &msg(2, mu1)), Offer::Accepted);
        let mut other = msg(2, mu1);
        other.row[40] ^= 1;
        assert_eq!(s.offer(2, None, &other), Offer::Rejected(RevealReject::Duplicate(2)));
        assert_eq!(s.accepted[&2].0, row_of(2, K_SMALL));
        println!("TEST b: {n} rejection cases + duplicate rule checked");
    }

    /// (c) same-digest continuation: a later matching reveal completes; cached row stays one object, one sample.
    #[test]
    fn c_same_digest_continuation() {
        let mu1 = mu_for(b"message one");
        let mut ledger = ConsumedLedger::new(1 << 14);
        let mut sess = MemberSession::new(1, SID);
        sess.capture_mu(mu1).unwrap();
        assert_eq!(sess.capture_mu(mu_for(b"other")), Err(SessionErr::MuAlreadyCaptured));
        assert_eq!(sess.reveal(), Err(SessionErr::NotConsumed));
        sess.consume(&mut ledger, &S, &S).unwrap();
        let c1 = sess.row_or_sample(|| (row_of(1, K_SMALL), salt_of(1)));
        let mine = sess.reveal().unwrap();
        assert_eq!(sess.reveal(), Err(SessionErr::AlreadyRevealed));
        let mut set = set_for(1, sess.mu().unwrap());
        assert_eq!(set.offer_own(&mine), Offer::Accepted);
        assert_eq!(set.offer(2, None, &msg(2, mu1)), Offer::Accepted);
        assert!(set.complete().is_none());
        // continuation with the SAME digest: retransmission of the same message, no resampling
        let again = sess.resend_same_digest(&mu1).unwrap();
        assert_eq!(again, mine);
        assert_eq!(sess.resend_same_digest(&mu_for(b"message two")), Err(SessionErr::DigestMismatch));
        let c2 = sess.row_or_sample(|| panic!("must not resample"));
        assert!(std::sync::Arc::ptr_eq(&c1, &c2));
        // the later matching reveal of member 3 completes the set
        assert_eq!(set.offer(3, None, &msg(3, mu1)), Offer::Accepted);
        let rows = set.complete().expect("complete");
        assert_eq!(rows.iter().map(|x| x.0).collect::<Vec<_>>(), vec![1, 2, 3]);
        assert_eq!(rows[0].1, c1.row_ctx);
        assert_eq!(sess.samples, 1);
        assert_eq!(sess.consume(&mut ledger, &S, &S), Err(SessionErr::Spent(LedgerReject::Replay)));
    }

    /// Records the tag of the FIRST ACTUAL reveal sent for an entry (test observer, not protocol state).
    struct EntryBinding {
        tag: Option<([u8; 32], [u8; 64])>,
    }
    impl EntryBinding {
        fn note_actual_send(&mut self, m: &TaggedRowReveal) {
            if self.tag.is_none() {
                self.tag = Some((m.sid, mu_unpack(&m.mu)));
            }
        }
    }

    /// (d) consumed-with-no-send crash: member 1 consumes then crashes; later it cannot reveal (spent); member 2's
    /// first actual reveal under mu2 defines the binding record.
    #[test]
    fn d_consumed_no_send_crash() {
        let (mu1, mu2) = (mu_for(b"message one"), mu_for(b"message two"));
        let mut binding = EntryBinding { tag: None };
        let mut ledger1 = ConsumedLedger::new(1 << 14); // member 1's durable ledger survives the crash
        {
            let mut s = MemberSession::new(1, SID);
            s.capture_mu(mu1).unwrap();
            s.consume(&mut ledger1, &S, &S).unwrap();
            let _ = s.row_or_sample(|| (row_of(1, K_SMALL), salt_of(1)));
            // crash here: dropped before any send
        }
        assert!(binding.tag.is_none(), "consumption alone sets no binding");
        let mut s1b = MemberSession::new(1, SID);
        s1b.capture_mu(mu1).unwrap();
        assert_eq!(s1b.consume(&mut ledger1, &S, &S), Err(SessionErr::Spent(LedgerReject::Replay)));
        let _ = s1b.row_or_sample(|| (row_of(1, K_SMALL), salt_of(1)));
        assert_eq!(s1b.reveal(), Err(SessionErr::NotConsumed));
        // member 2, own ledger, local message two: the first ACTUAL reveal
        let mut ledger2 = ConsumedLedger::new(1 << 14);
        let mut s2 = MemberSession::new(2, SID);
        s2.capture_mu(mu2).unwrap();
        s2.consume(&mut ledger2, &S, &S).unwrap();
        let _ = s2.row_or_sample(|| (row_of(2, K_SMALL), salt_of(2)));
        let m2 = s2.reveal().unwrap();
        binding.note_actual_send(&m2);
        assert_eq!(binding.tag, Some((SID, mu2)));
        assert_eq!(s2.samples, 1);
    }

    /// (e) serialized sizes with the harness serializer (bincode 1, as net_mesh::send_to) at full shape k = 1536.
    #[test]
    fn e_serialized_sizes_full_shape() {
        let k = 1536usize;
        let row = vec![1u8; row_len(k)];
        let legacy = RowReveal { row: row.clone(), salt: [3u8; 32] };
        let tagged = TaggedRowReveal { sid: SID, mu: mu_pack(&mu_for(b"m")), row, salt: [3u8; 32] };
        let a = bincode::serialize(&legacy).unwrap().len() as u64;
        let b = bincode::serialize(&tagged).unwrap().len() as u64;
        assert_eq!(a, bincode::serialized_size(&legacy).unwrap());
        assert_eq!(b, bincode::serialized_size(&tagged).unwrap());
        // net_mesh frame on the wire: bincode(MeshFrame{round: u64, from: u32, payload: Vec<u8>}) + 4-byte prefix
        let frame = |p: u64| 8 + 4 + 8 + p + 4;
        let inc = b - a;
        assert_eq!(inc, 96);
        assert_eq!(frame(b) - frame(a), 96);
        let (recips, s) = (2u64, 3u64);
        println!(
            "SIZES k={k} row_len={} payload_untagged={a} payload_tagged={b} increment_per_msg={inc} wire_frame_untagged={} wire_frame_tagged={} increment_per_member(x{recips})={} increment_per_call(|S|={s}, {} msgs)={}",
            row_len(k), frame(a), frame(b), inc * recips, s * recips, inc * recips * s
        );
    }
}


#[cfg(test)]
mod e4_tests {
    use super::*;
    #[test]
    fn direct_xof_shuffle_matches_independent_python_vector() {
        let mut input = b"TALUS-coin-expansion\0".to_vec();
        input.extend(0u8..32);
        for i in 1u8..=5 { input.extend([i; 32]); }
        assert_eq!(input.len(), 213);
        assert_eq!(e4_public_permutations(&input, 3, 10), vec![
            vec![8,3,0,1,2,7,6,4,9,5],
            vec![9,4,0,8,7,2,3,5,1,6],
            vec![8,2,0,3,4,1,7,5,6,9],
        ]);
    }
    struct Tape { bytes: Vec<u8>, pos: usize }
    impl XofReader for Tape {
        fn read(&mut self, out: &mut [u8]) {
            out.copy_from_slice(&self.bytes[self.pos..self.pos+out.len()]);
            self.pos += out.len();
        }
    }
    #[test]
    fn shuffle_rejects_biased_overflow_values_and_handles_empty() {
        let mut t = Tape { bytes: vec![255,0,0], pos: 0 };
        assert_eq!(e4_shuffle(&mut t, 3), vec![1,2,0]);
        assert_eq!(t.pos, 3);
        assert!(e4_shuffle(&mut t, 0).is_empty());
        assert_eq!(e4_shuffle(&mut t, 1), vec![0]);
        assert_eq!(t.pos, 3);
    }
    fn scoped_args() -> Vec<String> {
        ["e4", "--config", "unused", "--config-sha3", "unused", "--certs-dir", "unused", "--profile", "os-model", "--ncheck", "nq", "--qmask", "--gate", "field", "--mask-mode", "dabit2", "--bit-check", "agg", "--k", "1536", "--kn", "1280"].iter().map(|s|s.to_string()).collect()
    }
    #[test]
    fn os_profile_rejects_secret_exposing_and_fixed_rng_branches() {
        let args = scoped_args();
        assert!(e4_validate_profile(&Cli::try_parse_from(&args).unwrap()).is_ok());
        for flag in ["--prefix", "--qcirc-selftest", "--ncheck-only", "--v5width", "--refill-branch-test"] {
            let mut bad = args.clone(); bad.push(flag.into());
            assert!(e4_validate_profile(&Cli::try_parse_from(bad).unwrap()).is_err(), "{flag}");
        }
        let mut bad = args.clone();
        let at = bad.iter().position(|x|x == "nq").unwrap(); bad[at] = "masked".into();
        assert!(e4_validate_profile(&Cli::try_parse_from(bad).unwrap()).is_err());
        let mut bad = args.clone(); bad.retain(|x| x != "--qmask");
        assert!(e4_validate_profile(&Cli::try_parse_from(bad).unwrap()).is_err());
    }
    #[test]
    fn shake_prefix_semantics_and_fixed_layout_vector() {
        let mut input = b"TALUS-coin-commitment\0".to_vec();
        input.extend(0u8..32); input.extend(1u32.to_le_bytes()); input.extend([1u8;32]);
        assert_eq!(input.len(), 90);
        assert_eq!(e4_shake(&input,32),e4_shake(&input,64)[..32]);
    }
}

#[cfg(test)]
mod v649_tests {
    use super::*;

    #[test]
    fn h1_ctx_two_component_injective() {
        let a = e4_ctx32_2(b"TALUS-v1-coin-context-derivation\x00", "x|y", "z");
        let b = e4_ctx32_2(b"TALUS-v1-coin-context-derivation\x00", "x", "y|z");
        let c = e4_ctx32_2(b"TALUS-v1-coin-context-derivation\x00", "x|y", "z");
        // the framed RAW inputs differ (unique decoding); the 32-byte digests differing here is an example, not an
        // injectivity proof - digest collisions are charged separately in the accounting
        assert_ne!(a, b, "the old cc|ctx join gave the SAME raw input here; the framed raw inputs differ");
        assert_eq!(a, c);
        // the framed input is exactly tag || LE64(3) || "x|y" || LE64(1) || "z"
        let mut inp = b"TALUS-v1-coin-context-derivation\x00".to_vec();
        inp.extend_from_slice(&3u64.to_le_bytes()); inp.extend_from_slice(b"x|y");
        inp.extend_from_slice(&1u64.to_le_bytes()); inp.extend_from_slice(b"z");
        assert_eq!(a.to_vec(), e4_shake(&inp, 32));
        println!("TEST h1: framed raw ctx input uniquely decodable (old join ambiguity removed); byte layout matches");
    }

    #[test]
    fn h2_manifest_framing_profiles() {
        // test-deterministic: raw concatenation, byte-compatible with the archived SHA3 manifest
        E4_OS.store(false, std::sync::atomic::Ordering::SeqCst);
        let mut m1 = E4Manifest::new(); m1.update(b"ab"); m1.update(b"c");
        let mut m2 = E4Manifest::new(); m2.update(b"a"); m2.update(b"bc");
        assert_eq!(m1.finish("bank"), m2.finish("bank"), "TEST profile keeps the archived (non-injective) concatenation");
        let mut legacy = sha3::Sha3_256::default();
        sha3::Digest::update(&mut legacy, b"abc");
        assert_eq!(m1.finish("bank"), sha3::Digest::finalize(legacy).to_vec());
        // os-model: framed components; different splits give different VALID digests
        E4_OS.store(true, std::sync::atomic::Ordering::SeqCst);
        let mut o1 = E4Manifest::new(); o1.update(b"ab"); o1.update(b"c");
        let mut o2 = E4Manifest::new(); o2.update(b"a"); o2.update(b"bc");
        let d1 = o1.finish("bank");
        let d2 = o2.finish("bank");
        // exact os-model layout: tag(24) || ctx_B || LE64(len M) || M, M = LE64(2)||"ab"||LE64(1)||"c"
        let mut mm = 2u64.to_le_bytes().to_vec(); mm.extend_from_slice(b"ab"); mm.extend_from_slice(&1u64.to_le_bytes()); mm.extend_from_slice(b"c");
        let mut inp = b"TALUS-bank-valid-digest\x00".to_vec();
        inp.extend_from_slice(&e4_ctx32(b"TALUS-v1-bank-context-derivation\x00", "bank"));
        inp.extend_from_slice(&(mm.len() as u64).to_le_bytes()); inp.extend_from_slice(&mm);
        let want = e4_shake(&inp, 32);
        E4_OS.store(false, std::sync::atomic::Ordering::SeqCst);
        assert_ne!(d1, d2, "framed raw manifests differ for different splits (digest collisions are charged separately)");
        assert_eq!(d1, want);
        println!("TEST h2: TEST manifest byte-compatible; os-model raw manifest framed (uniquely decodable); exact layout");
    }
}

#[cfg(test)]
mod v651_tests {
    use super::*;

    const NEW_TAGS: [&[u8]; 2] = [b"TALUS-v1-coin-context-derivation\x00", b"TALUS-v1-bank-context-derivation\x00"];
    // every fixed TALUS tag used as an input prefix in this binary and its libraries (grep of b"TALUS..."), NUL forms
    const OTHER_TAGS: [&[u8]; 14] = [
        b"TALUS-coin-commitment\x00", b"TALUS-coin-expansion\x00", b"TALUS-bank-valid-digest\x00", b"TALUS-echo-auth\x00",
        b"TALUS-echo\x00", b"TALUS-harness-identity\x00", b"TALUS-offline-commit\x00", b"TALUS-offline-contrib\x00",
        b"TALUS-party-auth\x00", b"TALUS-sid\x00", b"TALUS-v535-com\x00", b"TALUS-v535-ctx\x00", b"TALUS-w1-com\x00",
        b"TALUS-w1-commit\x00",
    ];
    const ROW_TAG: &[u8] = b"TALUS-w1-row\x00";

    fn is_prefix(a: &[u8], b: &[u8]) -> bool {
        a.len() <= b.len() && &b[..a.len()] == a
    }

    #[test]
    fn i1_context_tags_long_nul_terminated_prefix_disjoint() {
        for t in NEW_TAGS {
            assert!(t.len() >= 32, "tag shorter than 32 bytes");
            assert_eq!(*t.last().unwrap(), 0u8, "tag must end with NUL");
            assert!(!t[..t.len() - 1].contains(&0u8), "internal NUL");
        }
        assert!(!is_prefix(NEW_TAGS[0], NEW_TAGS[1]) && !is_prefix(NEW_TAGS[1], NEW_TAGS[0]));
        for t in NEW_TAGS {
            for o in OTHER_TAGS.iter().chain(std::iter::once(&ROW_TAG)) {
                assert!(!is_prefix(t, o) && !is_prefix(o, t), "prefix overlap with {:?}", String::from_utf8_lossy(o));
            }
        }
        println!("TEST i1: 2 context tags of 33 B, NUL-terminated, prefix-disjoint from each other and from 15 existing tags");
    }

    #[test]
    fn i2_exact_preimage_vectors_match_hashlib() {
        // python: hashlib.shake_256(tag + LE64(3) + b"x|y" + LE64(1) + b"z").hexdigest(32)
        let c = e4_ctx32_2(b"TALUS-v1-coin-context-derivation\x00", "x|y", "z");
        assert_eq!(e2_hex(&c), "e5a3c4bc2ce3ec1a165a4284479c341c0ac0f2de7dc2bb838cd1cf389878cc86");
        // python: hashlib.shake_256(tag + LE64(4) + b"bank").hexdigest(32)
        let b = e4_ctx32(b"TALUS-v1-bank-context-derivation\x00", "bank");
        assert_eq!(e2_hex(&b), "d977a5d59144bdc5606dda678cbdafb6855e89f88a0fbd1ad82149ae86ca81af");
        println!("TEST i2: coin/bank context preimages match independent hashlib vectors");
    }
}

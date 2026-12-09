//! The frozen harness's masks, masked opening, entry and online round 1, copied verbatim for the
//! equivalence test.
//!
//! The thirteen blocks between the `BEGIN`/`END` markers are byte-for-byte copies (line endings
//! aside) of `src/bin/e2e_v651_tags.rs`, taken by line range: the helpers `pw` ... `mark`
//! (block 1), `open_packed` (2), `beaver_q` (3), the body of `mod qe` (4), `q_mpow` ...
//! `q_masks` (5), `q_sizes` (6), the lane rule `coords` of `main` (7), `main` step 2 (`[W] = A
//! [Y]`, 8) and step 5 (the opening of `B'`, 9), `main` steps 7 to 8 (entry and online round
//! 1, 10), the Round-1 helpers `gf_lagrange0` ... `MemberSession` (11), `e2_hex` ...
//! `e2_shake32` (12) and `V5_ROW_BITS` (13). The test `frozen_copy_is_verbatim` in
//! `masks_round1_equivalence.rs` checks that each block still occurs in the frozen file, so this
//! module runs the frozen code and nothing else.
//!
//! What is not copied is replaced by test shims, outside the blocks:
//! * `Party` ([`shim::Party`]): the mesh methods the code calls over an in-process endpoint, with
//!   bincode 1 payloads as on the mesh, and a record of every payload sent;
//! * the header of `mod qe` (its imports name the shim `Party` instead of the mesh's);
//! * `e4_os()`, `cpu_s()`: the deterministic test profile, no process statistics;
//! * `rand::random()`: the salt of the leaf, set per thread by the test (the frozen code draws it
//!   from the thread's generator, which is why the harness golden masks the salt);
//! * the allocator (`alloc_qtriples_b`, `alloc_triples`, `alloc_seal`, `alloc_add_qbank`,
//!   `caller`, `gen::q_bank`): a per-thread pool of trusted-dealer F_q triples that records the
//!   phases asked for; a fresh fallback bank is refused;
//! * `DurableLedger` and `DurableReject`: the durable ledger is not opened (`--ledger-dir` absent);
//! * `Cli` and the wrappers, which bind the variables `main` defines before each block and return
//!   what the test compares.

#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments, clippy::all)]

pub mod shim;

use std::cell::RefCell;
use std::collections::HashMap;
use std::path::PathBuf;
use std::time::Instant;

use ::rand::{Rng, SeedableRng};
use anyhow::{anyhow, bail, ensure, Context, Result};
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};
use sha3::{digest::{ExtendableOutput, Update, XofReader}, Shake256};
use talus_bench::net_add::ShareInt;
use talus_bench::net_and::TripleShare;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::params::{N, Q};
use talus_core::types::ThresholdPublicKey;
use talus_mpc::boolean::{bopen, gf_inv, gf_mul, BitShare};
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};
use talus_mpc::nonce_ledger::{sid_from_commitment, ConsumedLedger, LedgerReject};
use talus_mpc::w1_row_decode::decode_reconstructed_w1_bits;
use talus_mpc::w1_sharing_commit::{commit_row, commit_w1_sharing};
use talus_mpc::w1_subset_verify::verify_w1_subset;

pub use shim::Party;

/// The public key of the test committee.
type Pk = ThresholdPublicKey<MlDsa65>;

// ---- shims ----

/// Test shim: the deterministic test profile.
fn e4_os() -> bool {
    false
}

/// Test shim: no process statistics.
fn cpu_s() -> f64 {
    0.0
}

/// Test shim for the frozen code's `rand::random()` (the salt of the leaf) and the `OsRng` path
/// it does not take under the test profile.
mod rand {
    pub use ::rand::{rngs, RngCore};

    thread_local! {
        pub static SALT: std::cell::Cell<[u8; 32]> = const { std::cell::Cell::new([0u8; 32]) };
    }

    /// This thread's salt.
    pub fn random() -> [u8; 32] {
        SALT.with(|s| s.get())
    }
}

/// Test shim: the salt this thread's party draws for its leaf.
pub fn set_salt(salt: [u8; 32]) {
    rand::SALT.with(|s| s.set(salt));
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

/// Test shim for the allocator: the next `count` triples of this thread's pool (one pool for
/// every bank: the test's source of triples does not distinguish the main bank and the reserve).
fn alloc_qtriples_b(_bank: usize, phase: &str, _point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> {
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        ensure!(count <= p.0.len(), "allocator: F_q triple shortage in bank 0 ({count} requested, {} left)", p.0.len());
        p.1.push((phase.to_string(), count));
        Ok(p.0.drain(..count).collect())
    })
}

/// Test shim: no fresh fallback bank.
fn alloc_add_qbank(_q: Vec<(u32, u32, u32)>) -> Result<usize> {
    bail!("test: no fresh fallback bank")
}

/// Test shim: the caller's (entry, attempt).
fn caller() -> (u64, u64) {
    (2, 0)
}

/// Test shim: no fresh fallback bank.
mod gen {
    use super::Party;
    use anyhow::{bail, Result};

    pub async fn q_bank(_party: &Party, _idx: usize, _m: usize, _round: u64, _ctx: &str) -> Result<(Vec<(u32, u32, u32)>, String)> {
        bail!("test: no fresh fallback bank")
    }
}

/// Test shim: the allocator is sealed and its summary empty.
fn alloc_seal(_entry: u64, _attempt: u64) -> Result<String> {
    Ok(String::new())
}

/// Test shim: the sealed allocator refuses.
fn alloc_triples(_phase: &str, _point: u8, _count: usize) -> Result<Vec<TripleShare>> {
    bail!("allocator sealed")
}

/// Test shim: the durable ledger, never opened in this test.
pub struct DurableLedger {
    pub dir: PathBuf,
}

/// Test shim: why the durable ledger refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurableReject {
    PersistFailed(String),
}

impl DurableLedger {
    fn open(_root: &std::path::Path, _party: u32, _key_ctx: &[u8; 32], _cap: usize, _fault: &str) -> std::result::Result<Self, String> {
        Err("test: no durable ledger".into())
    }

    fn try_consume(&mut self, _sid: &[u8; 32], _bound: &[u32], _quorum: &[u32], _mu: &[u8; 64]) -> std::result::Result<(), DurableReject> {
        Err(DurableReject::PersistFailed("test: no durable ledger".into()))
    }

    fn is_spent(&self, _sid: &[u8; 32]) -> bool {
        false
    }
}

/// Test shim: the command-line fields the copied steps read.
pub struct Cli {
    pub kn: usize,
    pub seed: u64,
    pub attempt: u64,
    pub entry_cheat: String,
    pub req_cheat: String,
    pub r1_cheat: String,
    pub ledger_dir: Option<PathBuf>,
}

// ---- the frozen code ----

// BEGIN FROZEN BLOCK 1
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

mod qe {
    use super::Party;
    use anyhow::{anyhow, bail, ensure, Result};
// BEGIN FROZEN BLOCK 4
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
// END FROZEN BLOCK 4
}

// BEGIN FROZEN BLOCK 5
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
// END FROZEN BLOCK 5

// BEGIN FROZEN BLOCK 6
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
// END FROZEN BLOCK 6

// BEGIN FROZEN BLOCK 11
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
// END FROZEN BLOCK 11

// BEGIN FROZEN BLOCK 12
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
// END FROZEN BLOCK 12

// BEGIN FROZEN BLOCK 13
const V5_ROW_BITS: usize = 11;
// END FROZEN BLOCK 13

// ---- wrappers ----

/// The frozen masks (`main` step 3 with `--qmask`): `(bits, values, stage)`; `qcheat` is the
/// frozen switch.
pub async fn frozen_masks(party: &Party, t: usize, k: usize, qcheat: &str) -> Result<(Vec<Vec<u64>>, Vec<u64>, Vec<String>)> {
    let id = party.my_id();
    let idx = (id - 1) as usize;
    let me = id as u8;
    let q = Q as u64;
    let (pr, _) = q_sizes(MlDsa65::GAMMA2 as u64, MlDsa65::BETA as u64).await?;
    let mut stage: Vec<String> = Vec::new();
    let (sel, rq) = q_masks(party, id, idx, me, t, k, q, pr, qcheat, &mut stage).await?;
    Ok((sel, rq, stage))
}

/// The frozen `[W] = A [Y]` and opening of `B'` (`main` steps 2 and 5) on this party's pooled
/// nonce share and mask values: `(w_sh, bp, stage)`.
pub async fn frozen_open_bprime(
    party: &Party,
    t: usize,
    k: usize,
    pk: &Pk,
    pooled: &<MlDsa65 as MlDsaLevel>::S1Vec,
    r_ar: &[u64],
) -> Result<(Vec<u64>, Vec<u64>, Vec<String>)> {
    let id = party.my_id();
    let q = Q as u64;
    let mut stage: Vec<String> = Vec::new();
// BEGIN FROZEN BLOCK 7
    let coords: Vec<(usize, usize)> = (0..k).map(|j| { let c = (j * 97 + 13) % (MlDsa65::K * N); (c / N, c % N) }).collect();
// END FROZEN BLOCK 7
// BEGIN FROZEN BLOCK 8
    // 2. [W] = A [Y] on the pooled share (only after the nonce check)
    let (t0, b0) = (Instant::now(), party.bytes_sent());
    let a = MlDsa65::expand_a(&pk.rho);
    let w_share = MlDsa65::mat_vec_mul(&a, &pooled);
    let w_sh: Vec<u64> = coords.iter().map(|&(i, c)| w_share.poly(i).coeffs[c] as u64 % q).collect();
    mark(&mut stage, "aw", t0, b0, &party);
// END FROZEN BLOCK 8
// BEGIN FROZEN BLOCK 9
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
// END FROZEN BLOCK 9
    Ok((w_sh, bp, stage))
}

/// What the frozen entry and round 1 leave behind at one party.
pub struct FrozenRound1 {
    pub outcome: String,
    pub rows_sent: u64,
    pub preflight_ok: bool,
    pub w1: Option<<MlDsa65 as MlDsaLevel>::S2Vec>,
    pub sid: [u8; 32],
    pub stage: Vec<String>,
    pub state_bytes: usize,
}

/// The frozen entry and online round 1 (`main` steps 7 and 8) with this party's bit shares `ws`
/// of `w1` (lane by lane, lanes in the order of the lane rule).
pub async fn frozen_entry_round1(
    party: &Party,
    cli: &Cli,
    t: usize,
    pk: &Pk,
    ws: Vec<ShareInt>,
    captured_msg: Option<Vec<u8>>,
) -> Result<FrozenRound1> {
    let id = party.my_id();
    let me = id as u8;
    let n = party.peer_ids().len() + 1;
    let k = MlDsa65::K * N;
    let all: Vec<u32> = (1..=n as u32).collect();
    let peers: Vec<u32> = all.iter().copied().filter(|&j| j != id).collect();
    let coords: Vec<(usize, usize)> = (0..k).map(|j| { let c = (j * 97 + 13) % (MlDsa65::K * N); (c / N, c % N) }).collect();
    let cpu_after_gen = 0.0;
    let mut stage: Vec<String> = Vec::new();
// BEGIN FROZEN BLOCK 10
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
        // keys of `rv` are the mesh's TLS-authenticated peer ids (net_mesh routes by the connection, not frame.from)
        let rv: HashMap<u32, TaggedRowReveal> = party.recv_round(5_000_000_011, &others).await.context("recv Round-1 reveals")?;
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
            }
        }
        }
    }
    mark(&mut stage, "round1", t0, b0, &party);
// END FROZEN BLOCK 10
    Ok(FrozenRound1 { outcome, rows_sent, preflight_ok, w1: round1_w1, sid, stage, state_bytes })
}

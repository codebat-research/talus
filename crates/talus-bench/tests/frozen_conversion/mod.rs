//! The frozen harness's conversion circuit, copied verbatim for the equivalence test.
//!
//! The two blocks between the `BEGIN`/`END` markers are byte-for-byte copies of
//! `src/bin/e2e_v651_tags.rs` (`open_packed`, then `beaver_q` and `mod qe`); the test
//! `frozen_copy_is_verbatim` in `decompose_equivalence.rs` checks that each block still occurs
//! in the frozen file, so this module runs the frozen code and nothing else.

#![allow(dead_code, clippy::all)]

use std::collections::HashMap;

use anyhow::{ensure, Result};
use talus_bench::net_mesh::Party;
use talus_core::params::N;
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};

// BEGIN FROZEN BLOCK 1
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
// END FROZEN BLOCK 1

// BEGIN FROZEN BLOCK 2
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
// END FROZEN BLOCK 2

/// The frozen engine and its wire type, for the test.
pub use qe::{lanes as qe_lanes, Eng, W, WI};

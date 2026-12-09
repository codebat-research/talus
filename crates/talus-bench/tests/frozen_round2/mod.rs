//! The frozen harness's GF(2^8) bridge of `w1`, online round 2 with aggregation, and the repeat
//! request, copied verbatim for the equivalence test.
//!
//! The seven blocks between the `BEGIN`/`END` markers are byte-for-byte copies (line endings
//! aside) of `src/bin/e2e_v651_tags.rs`, taken by line range: the helpers `pw` ... `mark`
//! (block 1), `open_packed` (2), `beaver_q` (3), the head of `mod qe` (`QM`, `W`, `WI`, `lane`;
//! 4), the bridge of `main` step 6 (5), `main` steps 9 and 10 with the check between them
//! (round 2, aggregation, the entry check after a preflight rejection, the repeat request; 6)
//! and `struct Req` (7). The test `frozen_copy_is_verbatim` in `round2_equivalence.rs` checks
//! that each block still occurs in the frozen file, so this module runs the frozen code and
//! nothing else.
//!
//! What is not copied is replaced by test shims, outside the blocks:
//! * `Party` (`../frozen_round1/shim.rs`): the mesh methods the code calls over an in-process
//!   endpoint, with bincode 1 payloads as on the mesh, and a record of every payload sent;
//! * the allocator (`alloc_dabits`, `alloc_qtriples`): per-thread trusted-dealer daBits and F_q
//!   triples set by the test;
//! * `DurableLedger` and `DurableReject`: the durable ledger is not opened (`--ledger-dir`
//!   absent);
//! * `Cli` and the wrappers, which bind the variables `main` defines before each block and
//!   return what the test compares.

#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments, clippy::all)]

#[path = "../frozen_round1/shim.rs"]
pub mod shim;

use std::cell::RefCell;
use std::collections::HashMap;
use std::time::Instant;

use ::rand::Rng;
use anyhow::{anyhow, ensure, Context, Result};
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};
use talus_bench::net_add::ShareInt;
use talus_core::level::{MlDsa65, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::{high_bits, sample_challenge_poly};
use talus_core::params::{N, Q};
use talus_core::sharing::lagrange_coefficient;
use talus_core::types::{compute_challenge_hash, ThresholdPublicKey, ThresholdSignature};
use talus_mpc::boolean::BitShare;
use talus_mpc::dkg::{open_coeffs_checked, PartyShare};
use talus_mpc::keygen::MpcSignerState;
use talus_mpc::nonce_ledger::{ConsumedLedger, LedgerReject};
use talus_mpc::sign::compute_partial_response_mpc;

pub use shim::Party;

/// The public key of the test committee.
pub type Pk = ThresholdPublicKey<MlDsa65>;
type W1 = <MlDsa65 as MlDsaLevel>::S2Vec;
type S1 = <MlDsa65 as MlDsaLevel>::S1Vec;

// ---- shims ----

thread_local! {
    static DABITS: RefCell<(Vec<u8>, Vec<u32>)> = const { RefCell::new((Vec::new(), Vec::new())) };
    static TRIPLES: RefCell<Vec<(u32, u32, u32)>> = const { RefCell::new(Vec::new()) };
}

/// Test shim: hand this thread's party its daBits (GF(2^8) and F_q shares) and F_q triples.
pub fn set_bridge_material(binary: Vec<u8>, field: Vec<u32>, triples: Vec<(u32, u32, u32)>) {
    DABITS.with(|d| *d.borrow_mut() = (binary, field));
    TRIPLES.with(|t| *t.borrow_mut() = triples);
}

/// Test shim for the allocator: the next `count` daBits of this thread's pool.
fn alloc_dabits(_phase: &str, _point: u8, count: usize) -> Result<(Vec<u8>, Vec<u32>)> {
    DABITS.with(|d| {
        let mut d = d.borrow_mut();
        ensure!(d.0.len() >= count && d.1.len() >= count, "test pool: daBit shortage");
        Ok((d.0.drain(..count).collect(), d.1.drain(..count).collect()))
    })
}

/// Test shim for the allocator: the next `count` F_q triples of this thread's pool.
fn alloc_qtriples(_phase: &str, _point: u8, count: usize) -> Result<Vec<(u32, u32, u32)>> {
    TRIPLES.with(|t| {
        let mut t = t.borrow_mut();
        ensure!(t.len() >= count, "test pool: triple shortage");
        Ok(t.drain(..count).collect())
    })
}

/// Test shim: the durable ledger, never opened in this test.
pub struct DurableLedger;

/// Test shim: why the durable ledger refused.
#[derive(Debug)]
pub enum DurableReject {
    Replay,
}

impl DurableLedger {
    fn is_spent(&self, _sid: &[u8; 32]) -> bool {
        false
    }

    fn try_consume(&mut self, _sid: &[u8; 32], _bound: &[u32], _quorum: &[u32], _mu: &[u8; 64]) -> std::result::Result<(), DurableReject> {
        Ok(())
    }
}

/// Test shim: the command-line field the copied bridge reads.
pub struct Cli {
    pub qcheat: String,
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
// BEGIN FROZEN BLOCK 4
    pub const QM: u64 = 8380417;
    #[derive(Clone, Debug)]
    pub enum W { P(Vec<u64>), S(Vec<u64>) }
    pub type WI = Vec<W>;
    pub fn lane(w: &W, j: usize) -> u64 { match w { W::P(v) | W::S(v) => v[j] } }
// END FROZEN BLOCK 4
}

// BEGIN FROZEN BLOCK 7
#[derive(Serialize, Deserialize, Clone)]
struct Req {
    sid: [u8; 32],
    quorum: Vec<u32>,
    msg: Vec<u8>,
}
// END FROZEN BLOCK 7

// ---- wrappers ----

/// The frozen bridge (`main` step 6 with `--qmask`, after the accept bit): this party's GF(2^8)
/// shares of the bits `hb[bit][lane]` and the stage marks; `qcheat` is the frozen switch.
pub async fn frozen_bridge(party: &Party, t: usize, k: usize, hb: Vec<Vec<u64>>, qcheat: &str) -> Result<(Vec<ShareInt>, Vec<String>)> {
    let id = party.my_id();
    let me = id as u8;
    let q = Q as u64;
    let cli = Cli { qcheat: qcheat.to_string() };
    let hb: qe::WI = hb.into_iter().map(qe::W::S).collect();
    let mut stage: Vec<String> = Vec::new();
// BEGIN FROZEN BLOCK 5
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
// END FROZEN BLOCK 5
    Ok((ws, stage))
}

/// What the frozen steps 9 and 10 leave behind at one party.
pub struct FrozenRound2 {
    pub outcome: String,
    pub c_hex: String,
    pub fresh_after_reject: String,
    pub repeat: String,
    pub stage: Vec<String>,
}

/// The inputs of the frozen steps 9 and 10 at one party.
pub struct Round2Inputs<'a> {
    pub t: usize,
    pub s_set: Vec<u32>,
    pub pk: &'a Pk,
    pub signer: &'a MpcSignerState<MlDsa65>,
    pub pooled: &'a S1,
    /// `w1` as round 1 decoded it, if it accepted.
    pub round1_w1: Option<W1>,
    /// The outcome text of round 1.
    pub round1_outcome: String,
    pub preflight_ok: bool,
    pub sid: [u8; 32],
    pub msg: &'a [u8],
}

/// The frozen online round 2 and repeat request (`main` steps 9 and 10), after a round 1 that
/// ended as `inputs` says (and consumed the entry in the in-memory ledger if its preflight
/// passed).
pub async fn frozen_round2(party: &Party, inputs: Round2Inputs<'_>) -> Result<FrozenRound2> {
    let id = party.my_id();
    let q = Q as u64;
    let Round2Inputs { t, s_set, pk, signer, pooled, round1_w1, round1_outcome, preflight_ok, sid, msg } = inputs;
    let in_s = s_set.contains(&id);
    let a = MlDsa65::expand_a(&pk.rho);
    let mut outcome = round1_outcome;
    let mut ledger = ConsumedLedger::new(1 << 14);
    if in_s && preflight_ok {
        ledger.try_consume(&sid, &s_set, &s_set).map_err(|e| anyhow!("round 1 consumption: {e:?}"))?;
    }
    let mut durable: Option<DurableLedger> = None;
    let mut durable_note = String::from("durable=none");
    let mut stage: Vec<String> = Vec::new();
// BEGIN FROZEN BLOCK 6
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
// END FROZEN BLOCK 6
    Ok(FrozenRound2 { outcome, c_hex, fresh_after_reject, repeat, stage })
}

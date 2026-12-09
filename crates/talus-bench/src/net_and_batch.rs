//! Batched Beaver AND over INDEPENDENT gates, and a cross-coordinate batched `bit_gt`,
//! both through the EXISTING vector opening [`crate::net_and::open_bits`] (authenticated
//! sender, expected length, full membership, typed per-position reconstruction).
//! OPTIONAL helper: the library sign path does not call it; the `e2e_v651_*` harness does.
//!
//! Equivalence contract (checked by the tests below): for the same inputs and the same
//! logical triple assignment (gate g uses triple g; coordinate j of the comparator uses
//! the slice it would use in the scalar `bit_gt`), every party's output share is
//! byte-identical to the scalar path. Batching changes only how many positions share one
//! frame/barrier; it reuses no mask, changes no gate count and removes no check. A
//! dependent layer runs only after `open_bits` has validated EVERY position of the
//! previous layer. The batch SHAPE (k, and the width l) is public and must be the same at
//! every party. Triples in the tests come from the CENTRAL/PUBLIC-SEED test pool
//! ([`crate::net_and::deal_triples`]); nothing here establishes triple privacy.
//!
//! Domain contract. All checks below run BEFORE any message is sent; a violation is an
//! error, never a silent relabelling or truncation.
//! * `authenticated_and_batch`: `xs`, `ys`, `triples` have one length k; k = 0 returns an
//!   empty vector and uses no round; otherwise it reserves the single round tag `round`.
//!   This party's id converts to a nonzero GF(2^8) point, and every operand and triple
//!   component carries that point.
//! * `bit_gt_batch`: `xs`, `bounds`, `tri` have one length k; k = 0 returns an empty
//!   vector and uses no round. Every coordinate has the same width l with 1 <= l <= 64,
//!   every bound fits in l bits, every `tri[j]` holds at least 3l triples, the k triple
//!   slices do not overlap (so every logical triple is used once), every operand and the
//!   first 3l triples of every slice carry this party's point, and the reserved tags
//!   `[round_base, round_base + 3l)` do not overflow.

use anyhow::{anyhow, ensure, Result};

use talus_mpc::boolean::{gf_mul, BitShare};

use crate::net_and::{field_gates, open_bits, open_field_values, TripleShare};
use crate::net_mesh::Party;

fn own_point(party: &Party, ctx: &str) -> Result<u8> {
    let me =
        u8::try_from(party.my_id()).map_err(|_| anyhow!("{ctx}: own id is not a GF(2^8) point"))?;
    ensure!(me != 0, "{ctx}: own id 0 is not an evaluation point");
    Ok(me)
}

fn triple_aligned(t: &TripleShare, me: u8) -> bool {
    t.a.x == me && t.b.x == me && t.c.x == me
}

/// Batched Beaver AND on `k` independent gates: one vector `[d_0, e_0, d_1, e_1, ...]`
/// through ONE `open_bits` call (round tag `round`), then the exact scalar recombination
/// `[z] = [c] ⊕ e·[a] ⊕ d·[b] ⊕ d·e` per gate. See the module domain contract.
pub async fn authenticated_and_batch(
    party: &Party,
    round: u64,
    xs: &[BitShare],
    ys: &[BitShare],
    triples: &[TripleShare],
    threshold: usize,
) -> Result<Vec<BitShare>> {
    ensure!(
        xs.len() == ys.len() && ys.len() == triples.len(),
        "authenticated_and_batch: {} x-operands, {} y-operands, {} triples",
        xs.len(),
        ys.len(),
        triples.len()
    );
    if xs.is_empty() {
        return Ok(Vec::new());
    }
    let me = own_point(party, "authenticated_and_batch")?;
    for g in 0..xs.len() {
        ensure!(
            xs[g].x == me && ys[g].x == me && triple_aligned(&triples[g], me),
            "authenticated_and_batch: gate {g}: operand/triple points not aligned to this party's point"
        );
    }
    let mut de: Vec<BitShare> = Vec::with_capacity(2 * xs.len());
    for g in 0..xs.len() {
        de.push(BitShare {
            x: me,
            value: xs[g].value ^ triples[g].a.value,
        });
        de.push(BitShare {
            x: me,
            value: ys[g].value ^ triples[g].b.value,
        });
    }
    if field_gates() {
        // TEST: generic field Beaver AND; d, e are arbitrary GF(2^8) values opened by the CHECKED field opening
        let opened = open_field_values(party, round, &de, threshold).await?;
        ensure!(
            opened.len() == de.len(),
            "authenticated_and_batch: opened length mismatch"
        );
        return Ok(triples
            .iter()
            .enumerate()
            .map(|(g, t)| {
                let (d, e) = (opened[2 * g], opened[2 * g + 1]);
                BitShare {
                    x: me,
                    value: t.c.value ^ gf_mul(e, t.a.value) ^ gf_mul(d, t.b.value) ^ gf_mul(d, e),
                }
            })
            .collect());
    }
    let opened = open_bits(party, round, &de, threshold).await?;
    ensure!(
        opened.len() == de.len(),
        "authenticated_and_batch: opened length mismatch"
    );
    let mut out = Vec::with_capacity(xs.len());
    for (g, t) in triples.iter().enumerate() {
        let (d, e) = (opened[2 * g], opened[2 * g + 1]);
        let mut z = t.c.value;
        if e == 1 {
            z ^= t.a.value;
        }
        if d == 1 {
            z ^= t.b.value;
        }
        if (d & e) == 1 {
            z ^= 1;
        }
        out.push(BitShare { x: me, value: z });
    }
    Ok(out)
}

/// Cross-coordinate batched `[[x_j > bound_j]]` for `k` coordinates of the SAME width `l`.
/// Gate-for-gate the scalar `bit_gt` (MSB→LSB scan, three ANDs per bit, in the scalar order
/// t := eq∧xgt; gt := gt⊕t⊕(gt∧t); eq := eq∧xeq), with one stored `(gt, eq)` state per
/// coordinate; each of the three AND layers of a bit position is ONE batched opening over
/// all coordinates. Coordinate `j` uses `tri[j][3s], tri[j][3s+1], tri[j][3s+2]` at scan
/// step `s`, exactly the scalar assignment. Reserves round tags
/// `[round_base, round_base + 3·l)`. See the module domain contract.
#[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
pub async fn bit_gt_batch(
    party: &Party,
    round_base: u64,
    xs: &[Vec<BitShare>],
    bounds: &[u64],
    tri: &[&[TripleShare]],
    threshold: usize,
) -> Result<Vec<BitShare>> {
    let k = xs.len();
    ensure!(
        bounds.len() == k && tri.len() == k,
        "bit_gt_batch: {} coordinates, {} bounds, {} triple slices",
        k,
        bounds.len(),
        tri.len()
    );
    if k == 0 {
        return Ok(Vec::new());
    }
    let l = xs[0].len();
    ensure!(
        (1..=64).contains(&l),
        "bit_gt_batch: width {l} outside 1..=64"
    );
    ensure!(
        xs.iter().all(|x| x.len() == l),
        "bit_gt_batch: coordinates must share one width"
    );
    if l < 64 {
        for (j, &b) in bounds.iter().enumerate() {
            ensure!(
                b >> l == 0,
                "bit_gt_batch: bound of coordinate {j} does not fit in {l} bits"
            );
        }
    }
    ensure!(
        tri.iter().all(|t| t.len() >= 3 * l),
        "bit_gt_batch: each coordinate needs 3·l triples"
    );
    // Unique logical triple use: the k slices must be disjoint.
    let _size = std::mem::size_of::<TripleShare>();
    let mut spans: Vec<(usize, usize)> = tri
        .iter()
        .map(|t| {
            let s = t.as_ptr() as usize;
            (s, s + std::mem::size_of_val(*t))
        })
        .collect();
    spans.sort_unstable();
    for w in spans.windows(2) {
        ensure!(
            w[0].1 <= w[1].0,
            "bit_gt_batch: triple slices of two coordinates overlap"
        );
    }
    round_base
        .checked_add(3 * l as u64)
        .ok_or_else(|| anyhow!("bit_gt_batch: round range overflows"))?;
    let me = own_point(party, "bit_gt_batch")?;
    for j in 0..k {
        ensure!(
            xs[j].iter().all(|b| b.x == me),
            "bit_gt_batch: coordinate {j}: operand point not aligned"
        );
        ensure!(
            tri[j][..3 * l].iter().all(|t| triple_aligned(t, me)),
            "bit_gt_batch: coordinate {j}: triple point not aligned"
        );
    }
    let mut gt = vec![BitShare { x: me, value: 0 }; k];
    let mut eq = vec![BitShare { x: me, value: 1 }; k];
    let mut r = round_base;
    for (s, i) in (0..l).rev().enumerate() {
        let mut xgt = Vec::with_capacity(k);
        let mut xeq = Vec::with_capacity(k);
        for j in 0..k {
            let bi = ((bounds[j] >> i) & 1) as u8;
            let xi = xs[j][i];
            xgt.push(if bi == 0 {
                xi
            } else {
                BitShare { x: me, value: 0 }
            });
            xeq.push(if bi == 1 {
                xi
            } else {
                BitShare {
                    x: me,
                    value: xi.value ^ 1,
                }
            });
        }
        let t1: Vec<TripleShare> = (0..k).map(|j| tri[j][3 * s]).collect();
        let t = authenticated_and_batch(party, r, &eq, &xgt, &t1, threshold).await?;
        r += 1;
        let t2: Vec<TripleShare> = (0..k).map(|j| tri[j][3 * s + 1]).collect();
        let gt_and_t = authenticated_and_batch(party, r, &gt, &t, &t2, threshold).await?;
        r += 1;
        for j in 0..k {
            gt[j] = BitShare {
                x: me,
                value: gt[j].value ^ t[j].value ^ gt_and_t[j].value,
            };
        }
        let t3: Vec<TripleShare> = (0..k).map(|j| tri[j][3 * s + 2]).collect();
        eq = authenticated_and_batch(party, r, &eq, &xeq, &t3, threshold).await?;
        r += 1;
    }
    Ok(gt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_and::{authenticated_and, bit_gt, deal_triples};
    use crate::net_mesh::connect_local_mesh;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use std::time::{Duration, Instant};
    use talus_mpc::boolean::{bopen, bshare};

    const N: usize = 5;
    const T: usize = 3;

    fn certs(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("talus_net_and_batch_{tag}_{}", std::process::id()))
    }

    /// Central fixture: k bit-shared operand pairs and k triples (PUBLIC seed).
    #[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
    fn and_fixture(
        k: usize,
        seed: u64,
    ) -> (
        Vec<Vec<BitShare>>,
        Vec<Vec<BitShare>>,
        Vec<Vec<TripleShare>>,
        Vec<(u8, u8)>,
    ) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let mut xs: Vec<Vec<_>> = (0..N).map(|_| Vec::with_capacity(k)).collect();
        let mut ys: Vec<Vec<_>> = (0..N).map(|_| Vec::with_capacity(k)).collect();
        let mut plain = Vec::with_capacity(k);
        for _ in 0..k {
            let (x, y) = (rng.gen::<u8>() & 1, rng.gen::<u8>() & 1);
            plain.push((x, y));
            let sx = bshare(x, T, N, &mut rng).unwrap();
            let sy = bshare(y, T, N, &mut rng).unwrap();
            for p in 0..N {
                xs[p].push(sx[p]);
                ys[p].push(sy[p]);
            }
        }
        let tri = deal_triples(k, T, N, &mut rng).unwrap();
        (xs, ys, tri, plain)
    }

    /// One AND run on a fresh mesh: scalar (k sequential `authenticated_and`) or batched.
    /// Returns per-party (output shares, bytes sent, wall time of the gate work).
    async fn run_and(
        k: usize,
        batched: bool,
        seed: u64,
        tag: &str,
    ) -> (Vec<Vec<BitShare>>, Vec<u64>, Vec<Duration>, Vec<(u8, u8)>) {
        let (xs, ys, tri, plain) = and_fixture(k, seed);
        let c = certs(tag);
        let parties = connect_local_mesh(N, &c).await.expect("mesh");
        let mut tasks = Vec::new();
        for p in parties {
            let i = (p.my_id() - 1) as usize;
            let (x, y, t) = (xs[i].clone(), ys[i].clone(), tri[i].clone());
            tasks.push(tokio::spawn(async move {
                let b0 = p.bytes_sent();
                let t0 = Instant::now();
                let out = if batched {
                    authenticated_and_batch(&p, 0, &x, &y, &t, T)
                        .await
                        .expect("batch and")
                } else {
                    let mut o = Vec::with_capacity(x.len());
                    for g in 0..x.len() {
                        o.push(
                            authenticated_and(&p, 2 * g as u64, x[g], y[g], &t[g], T)
                                .await
                                .expect("and"),
                        );
                    }
                    o
                };
                (out, p.bytes_sent() - b0, t0.elapsed())
            }));
        }
        let mut outs = Vec::new();
        let mut bytes = Vec::new();
        let mut walls = Vec::new();
        for task in tasks {
            let (o, b, w) = task.await.expect("join");
            outs.push(o);
            bytes.push(b);
            walls.push(w);
        }
        let _ = std::fs::remove_dir_all(&c);
        (outs, bytes, walls, plain)
    }

    #[tokio::test]
    async fn batched_and_equals_scalar_shares() {
        for &k in &[1usize, 4, 16, 128] {
            let (s, _, _, plain) = run_and(k, false, 0xA11 + k as u64, &format!("as{k}")).await;
            let (b, _, _, _) = run_and(k, true, 0xA11 + k as u64, &format!("ab{k}")).await;
            for p in 0..N {
                for g in 0..k {
                    assert_eq!(
                        s[p][g].value,
                        b[p][g].value,
                        "k={k} party {} gate {g}: share differs",
                        p + 1
                    );
                    assert_eq!(s[p][g].x, b[p][g].x);
                }
            }
            for g in 0..k {
                let z: Vec<BitShare> = (0..N).map(|p| b[p][g]).collect();
                assert_eq!(
                    bopen(&z[..T]),
                    plain[g].0 & plain[g].1,
                    "k={k} gate {g}: wrong AND"
                );
            }
        }
    }

    /// Comparator fixture: k coordinates of width l, bit-shared values and bounds, and
    /// 3·l triples per coordinate (PUBLIC seed).
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    #[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
    fn cmp_fixture(
        k: usize,
        l: usize,
        seed: u64,
    ) -> (
        Vec<Vec<Vec<BitShare>>>,
        Vec<u64>,
        Vec<Vec<Vec<TripleShare>>>,
        Vec<u8>,
    ) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let mask = if l >= 64 { u64::MAX } else { (1u64 << l) - 1 };
        let mut xs = vec![vec![Vec::with_capacity(l); k]; N]; // [party][coord][bit]
        let mut bounds = Vec::with_capacity(k);
        let mut plain = Vec::with_capacity(k);
        let mut tri: Vec<Vec<_>> = (0..N).map(|_| Vec::with_capacity(k)).collect(); // [party][coord][triple]
        for j in 0..k {
            let x = rng.gen::<u64>() & mask;
            // every fourth coordinate compares equal, to exercise the eq path
            let bd = if j % 4 == 3 {
                x
            } else {
                rng.gen::<u64>() & mask
            };
            bounds.push(bd);
            plain.push((x > bd) as u8);
            for i in 0..l {
                let sh = bshare(((x >> i) & 1) as u8, T, N, &mut rng).unwrap();
                for p in 0..N {
                    xs[p][j].push(sh[p]);
                }
            }
            let t = deal_triples(3 * l, T, N, &mut rng).unwrap();
            for p in 0..N {
                tri[p].push(t[p].clone());
            }
        }
        (xs, bounds, tri, plain)
    }

    async fn run_cmp(
        k: usize,
        l: usize,
        batched: bool,
        seed: u64,
        tag: &str,
    ) -> (Vec<Vec<BitShare>>, Vec<u64>, Vec<Duration>, Vec<u8>) {
        let (xs, bounds, tri, plain) = cmp_fixture(k, l, seed);
        let c = certs(tag);
        let parties = connect_local_mesh(N, &c).await.expect("mesh");
        let mut tasks = Vec::new();
        for p in parties {
            let i = (p.my_id() - 1) as usize;
            let (x, bd, t) = (xs[i].clone(), bounds.clone(), tri[i].clone());
            tasks.push(tokio::spawn(async move {
                let b0 = p.bytes_sent();
                let t0 = Instant::now();
                let out = if batched {
                    let slices: Vec<&[TripleShare]> = t.iter().map(|v| v.as_slice()).collect();
                    bit_gt_batch(&p, 0, &x, &bd, &slices, T)
                        .await
                        .expect("batch gt")
                } else {
                    let mut o = Vec::with_capacity(x.len());
                    for j in 0..x.len() {
                        let base = (j * 6 * l) as u64;
                        o.push(bit_gt(&p, base, &x[j], bd[j], &t[j], T).await.expect("gt"));
                    }
                    o
                };
                (out, p.bytes_sent() - b0, t0.elapsed())
            }));
        }
        let mut outs = Vec::new();
        let mut bytes = Vec::new();
        let mut walls = Vec::new();
        for task in tasks {
            let (o, b, w) = task.await.expect("join");
            outs.push(o);
            bytes.push(b);
            walls.push(w);
        }
        let _ = std::fs::remove_dir_all(&c);
        (outs, bytes, walls, plain)
    }

    #[tokio::test]
    async fn batched_bit_gt_equals_scalar_shares() {
        let l = 23usize;
        for &k in &[1usize, 4, 16] {
            let (s, _, _, plain) = run_cmp(k, l, false, 0xC11 + k as u64, &format!("cs{k}")).await;
            let (b, _, _, _) = run_cmp(k, l, true, 0xC11 + k as u64, &format!("cb{k}")).await;
            for p in 0..N {
                for j in 0..k {
                    assert_eq!(
                        s[p][j].value,
                        b[p][j].value,
                        "k={k} party {} coord {j}: share differs",
                        p + 1
                    );
                }
            }
            for j in 0..k {
                let z: Vec<BitShare> = (0..N).map(|p| b[p][j]).collect();
                assert_eq!(
                    bopen(&z[..T]),
                    plain[j],
                    "k={k} coord {j}: wrong comparison"
                );
            }
        }
    }

    /// Rejection cases. Party 2 deviates; the honest parties must return an error from
    /// the FIRST layer and never send anything for the dependent second layer.
    /// (a) wrong vector length; (b) a share off the polynomial; (c) a non-bit operand
    /// held consistently by everyone (typed opening); (d) a misaligned triple point,
    /// rejected locally before anything is sent.
    #[tokio::test]
    async fn batched_and_rejects_before_dependent_layer() {
        for case in ["len", "offpoly", "nonbit"] {
            let k = 8usize;
            let (mut xs, ys, tri, _) = and_fixture(k, 0xBAD);
            // fresh, distinct triples for the dependent second layer (no mask reuse)
            let (_, _, tri2, _) = and_fixture(k, 0xBAD2);
            if case == "nonbit" {
                // everyone holds a consistent sharing of the value 2 at gate 3
                let mut rng = ChaCha20Rng::seed_from_u64(77);
                let sh = bshare(2, T, N, &mut rng).unwrap();
                for p in 0..N {
                    xs[p][3] = sh[p];
                }
            }
            let c = certs(&format!("rej_{case}"));
            let parties = connect_local_mesh(N, &c).await.expect("mesh");
            let mut tasks = Vec::new();
            for mut p in parties {
                p.set_round_timeout(Some(Duration::from_secs(3)));
                let i = (p.my_id() - 1) as usize;
                let (x, y, t, t2) = (
                    xs[i].clone(),
                    ys[i].clone(),
                    tri[i].clone(),
                    tri2[i].clone(),
                );
                let case = case.to_string();
                tasks.push(tokio::spawn(async move {
                    let me = p.my_id();
                    let b0 = p.bytes_sent();
                    if me == 2 && case == "len" {
                        // malicious: open a vector one gate short
                        let r = authenticated_and_batch(
                            &p,
                            0,
                            &x[..k - 1],
                            &y[..k - 1],
                            &t[..k - 1],
                            T,
                        )
                        .await;
                        return (me, r.is_ok(), false, p.bytes_sent() - b0);
                    }
                    if me == 2 && case == "offpoly" {
                        // malicious: flip one d share (position 2·5) before broadcasting
                        let mut de: Vec<BitShare> = Vec::new();
                        for g in 0..k {
                            de.push(BitShare {
                                x: x[g].x,
                                value: x[g].value ^ t[g].a.value,
                            });
                            de.push(BitShare {
                                x: y[g].x,
                                value: y[g].value ^ t[g].b.value,
                            });
                        }
                        de[10].value ^= 0x5A;
                        let r = open_bits(&p, 0, &de, T).await;
                        return (me, r.is_ok(), false, p.bytes_sent() - b0);
                    }
                    let r1 = authenticated_and_batch(&p, 0, &x, &y, &t, T).await;
                    if r1.is_err() {
                        return (me, false, false, p.bytes_sent() - b0);
                    }
                    // dependent second layer (only reached if layer 1 fully validated)
                    let z = r1.unwrap();
                    let r2 = authenticated_and_batch(&p, 1, &z, &x, &t2, T).await;
                    (me, true, r2.is_ok(), p.bytes_sent() - b0)
                }));
            }
            let mut layer1_ok = Vec::new();
            for task in tasks {
                layer1_ok.push(task.await.expect("join"));
            }
            let _ = std::fs::remove_dir_all(&c);
            for (me, ok1, reached2, bytes) in &layer1_ok {
                if case != "nonbit" && *me == 2 {
                    continue;
                }
                assert!(!ok1, "case {case}: party {me} accepted layer 1");
                assert!(!reached2, "case {case}: party {me} ran the dependent layer");
                println!("V481REJECT case={case} party={me} layer1_ok={ok1} dependent_layer_run={reached2} bytes_sent={bytes}");
            }
        }
        // (d) misaligned triple point: rejected locally, nothing sent.
        let (xs, ys, mut tri, _) = and_fixture(4, 0xD0);
        tri[0][1].a.x ^= 0x01;
        let c = certs("rej_point");
        let mut parties = connect_local_mesh(N, &c).await.expect("mesh");
        let p = parties.remove(0);
        let b0 = p.bytes_sent();
        let r = authenticated_and_batch(&p, 0, &xs[0], &ys[0], &tri[0], T).await;
        assert!(r.is_err(), "misaligned triple point accepted");
        assert_eq!(
            p.bytes_sent(),
            b0,
            "a frame was sent before the local point check"
        );
        println!("V481REJECT case=point party=1 local_reject=true bytes_sent=0");
        drop(parties);
        let _ = std::fs::remove_dir_all(&c);
    }

    /// Measurement case driven by env vars (run one per process from the harness):
    /// V481_KIND = and|cmp, V481_MODE = scalar|batch|setup, V481_K, V481_L (cmp width).
    #[tokio::test]
    #[ignore]
    async fn bench_case() {
        let kind = std::env::var("V481_KIND").unwrap_or_else(|_| "and".into());
        let mode = std::env::var("V481_MODE").unwrap_or_else(|_| "scalar".into());
        let k: usize = std::env::var("V481_K")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1);
        let l: usize = std::env::var("V481_L")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(23);
        let total = Instant::now();
        if mode == "setup" {
            let c = certs("setup");
            let parties = connect_local_mesh(N, &c).await.expect("mesh");
            drop(parties);
            let _ = std::fs::remove_dir_all(&c);
            println!(
                "V481RESULT kind=setup mode=setup k=0 l=0 total_ms={:.3}",
                total.elapsed().as_secs_f64() * 1e3
            );
            return;
        }
        let batched = mode == "batch";
        let (bytes, walls, ands, openings) = if kind == "and" {
            let (_, b, w, _) = run_and(
                k,
                batched,
                0xE11 + k as u64,
                &format!("bench_and_{mode}_{k}"),
            )
            .await;
            (b, w, k, if batched { 1 } else { k })
        } else {
            let (_, b, w, _) = run_cmp(
                k,
                l,
                batched,
                0xE22 + k as u64,
                &format!("bench_cmp_{mode}_{k}"),
            )
            .await;
            (b, w, 3 * l * k, if batched { 3 * l } else { 3 * l * k })
        };
        let wall_ms: Vec<String> = walls
            .iter()
            .map(|d| format!("{:.3}", d.as_secs_f64() * 1e3))
            .collect();
        let total_bytes: u64 = bytes.iter().sum();
        println!(
            "V481RESULT kind={kind} mode={mode} k={k} l={} logical_ands={ands} triples={ands} openings_per_party={openings} frames_per_party={} frames_global={} bytes_per_party={:?} bytes_global={total_bytes} wall_ms_per_party=[{}] total_ms={:.3}",
            if kind == "cmp" { l } else { 0 },
            openings * (N - 1),
            openings * (N - 1) * N,
            bytes,
            wall_ms.join(","),
            total.elapsed().as_secs_f64() * 1e3
        );
    }

    /// Exact equivalence with the scalar `bit_gt` and the plaintext at widths 1, 19, 23,
    /// 32 and 64, with 0 / max / equal / neighbour boundaries.
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    async fn bit_gt_batch_widths_and_boundaries() {
        for &l in &[1usize, 19, 23, 32, 64] {
            let max = if l == 64 { u64::MAX } else { (1u64 << l) - 1 };
            let mid = max / 3;
            let mut cases: Vec<(u64, u64)> =
                vec![(0, 0), (max, max), (max, 0), (0, max), (mid, mid)];
            if l > 1 {
                cases.push((mid + 1, mid));
                cases.push((mid - 1, mid));
                cases.push((max - 1, max));
            }
            let k = cases.len();
            let mut rng = ChaCha20Rng::seed_from_u64(0x5EED ^ l as u64);
            let mut xs = vec![vec![Vec::with_capacity(l); k]; N];
            let mut tri: Vec<Vec<_>> = (0..N).map(|_| Vec::with_capacity(k)).collect();
            for (j, &(x, _)) in cases.iter().enumerate() {
                for i in 0..l {
                    let sh = bshare(((x >> i) & 1) as u8, T, N, &mut rng).unwrap();
                    for p in 0..N {
                        xs[p][j].push(sh[p]);
                    }
                }
                let t = deal_triples(3 * l, T, N, &mut rng).unwrap();
                for p in 0..N {
                    tri[p].push(t[p].clone());
                }
            }
            let bounds: Vec<u64> = cases.iter().map(|c| c.1).collect();
            let mut results: Vec<Vec<Vec<BitShare>>> = Vec::new();
            for batched in [false, true] {
                let c = certs(&format!("w{l}_{batched}"));
                let parties = connect_local_mesh(N, &c).await.expect("mesh");
                let mut tasks = Vec::new();
                for p in parties {
                    let i = (p.my_id() - 1) as usize;
                    let (x, bd, t) = (xs[i].clone(), bounds.clone(), tri[i].clone());
                    tasks.push(tokio::spawn(async move {
                        if batched {
                            let sl: Vec<&[TripleShare]> = t.iter().map(|v| v.as_slice()).collect();
                            bit_gt_batch(&p, 0, &x, &bd, &sl, T).await.expect("batch")
                        } else {
                            let mut o = Vec::new();
                            for j in 0..x.len() {
                                o.push(
                                    bit_gt(&p, (j * 6 * l) as u64, &x[j], bd[j], &t[j], T)
                                        .await
                                        .expect("scalar"),
                                );
                            }
                            o
                        }
                    }));
                }
                let mut outs = Vec::new();
                for task in tasks {
                    outs.push(task.await.expect("join"));
                }
                let _ = std::fs::remove_dir_all(&c);
                results.push(outs);
            }
            for j in 0..k {
                for p in 0..N {
                    assert_eq!(
                        results[0][p][j].value,
                        results[1][p][j].value,
                        "l={l} case {j} party {}: share differs",
                        p + 1
                    );
                }
                let z: Vec<BitShare> = (0..N).map(|p| results[1][p][j]).collect();
                assert_eq!(
                    bopen(&z[..T]),
                    (cases[j].0 > cases[j].1) as u8,
                    "l={l} case {j}: wrong result"
                );
            }
        }
    }

    /// Domain violations are rejected locally, before anything is sent; empty batches use
    /// no round.
    #[tokio::test]
    async fn batch_domain_rejections_are_local() {
        let c = certs("domain");
        let mut parties = connect_local_mesh(N, &c).await.expect("mesh");
        let p = parties.remove(0);
        let me = p.my_id() as u8;
        let mut rng = ChaCha20Rng::seed_from_u64(0xD0D0);
        let mk = |l: usize, rng: &mut ChaCha20Rng| -> Vec<BitShare> {
            (0..l).map(|_| bshare(1, T, N, rng).unwrap()[0]).collect()
        };
        let tri_all = deal_triples(3 * 64 * 2 + 3, T, N, &mut rng)
            .unwrap()
            .swap_remove(0);
        let b0 = p.bytes_sent();
        // empty batches
        assert!(authenticated_and_batch(&p, 0, &[], &[], &[], T)
            .await
            .unwrap()
            .is_empty());
        assert!(bit_gt_batch(&p, 0, &[], &[], &[], T)
            .await
            .unwrap()
            .is_empty());
        // width 0 and width 65
        let s0: &[TripleShare] = &tri_all[..3];
        assert!(bit_gt_batch(&p, 0, &[vec![]], &[0], &[s0], T)
            .await
            .is_err());
        let x65 = mk(65, &mut rng);
        assert!(bit_gt_batch(&p, 0, &[x65], &[0], &[&tri_all[..195]], T)
            .await
            .is_err());
        // bound does not fit in the width
        let x8 = mk(8, &mut rng);
        assert!(bit_gt_batch(
            &p,
            0,
            std::slice::from_ref(&x8),
            &[256],
            &[&tri_all[..24]],
            T
        )
        .await
        .is_err());
        // mismatched widths
        let x7 = mk(7, &mut rng);
        assert!(bit_gt_batch(
            &p,
            0,
            &[x8.clone(), x7],
            &[1, 1],
            &[&tri_all[..24], &tri_all[24..48]],
            T
        )
        .await
        .is_err());
        // overlapping triple slices
        assert!(bit_gt_batch(
            &p,
            0,
            &[x8.clone(), x8.clone()],
            &[1, 1],
            &[&tri_all[..24], &tri_all[12..36]],
            T
        )
        .await
        .is_err());
        // short triple slice
        assert!(
            bit_gt_batch(&p, 0, std::slice::from_ref(&x8), &[1], &[&tri_all[..23]], T)
                .await
                .is_err()
        );
        // misaligned operand point
        let mut xbad = x8.clone();
        xbad[3].x = me ^ 0x02;
        assert!(bit_gt_batch(&p, 0, &[xbad], &[1], &[&tri_all[..24]], T)
            .await
            .is_err());
        // misaligned triple point inside the used range
        let mut tbad = tri_all[..24].to_vec();
        tbad[10].c.x = me ^ 0x04;
        assert!(
            bit_gt_batch(&p, 0, std::slice::from_ref(&x8), &[1], &[&tbad], T)
                .await
                .is_err()
        );
        // round range overflow
        assert!(bit_gt_batch(
            &p,
            u64::MAX - 5,
            std::slice::from_ref(&x8),
            &[1],
            &[&tri_all[..24]],
            T
        )
        .await
        .is_err());
        // AND: length mismatch
        assert!(
            authenticated_and_batch(&p, 0, &x8[..2], &x8[..1], &tri_all[..2], T)
                .await
                .is_err()
        );
        assert_eq!(
            p.bytes_sent(),
            b0,
            "a frame was sent before a local domain check"
        );
        println!("V483DOMAIN local_rejections=ok bytes_sent=0");
        drop(parties);
        let _ = std::fs::remove_dir_all(&c);
    }
}

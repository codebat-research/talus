//! Regression (repaired engine by default; set NET_PARITY_REPAIRED=0 to run the pre-repair
//! expectations). Networked-engine parity with the monolithic repairs:
//!  (1) net CEF on LEGAL negative-intermediate boundaries (canonical per-dealer decompositions),
//!      ML-DSA-44 and ML-DSA-65, |C| = n = 5, T = 3: BOTH HighBits w1 and the low residue x must
//!      equal the reference; the base is shown to FAIL the boundary before the repair is claimed;
//!  (2) typed Boolean openings at open_bit/open_bits and the networked AND gate.
//! Triples come from `deal_triples` (central TEST pool, public seed); inputs are TEST fixtures.

use std::sync::Arc;

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use talus_bench::net_add::{open_int, share_ints_for_test, ShareInt, Tape};
use talus_bench::net_and::{authenticated_and, deal_triples, open_bit, open_bits, TripleShare};
use talus_bench::net_cef::cef_combine_coord;
use talus_bench::net_mesh::{connect_local_mesh, Party};
use talus_core::level::{MlDsa44, MlDsa65, MlDsaLevel};
use talus_core::mldsa::decompose;
use talus_mpc::boolean::{bshare, BitShare};

const N: usize = 5;
const T: usize = 3;

fn repaired() -> bool {
    // The repaired engine is the default; NET_PARITY_REPAIRED=0 reproduces the pre-repair
    // expectations (meaningful only against a pre-repair build).
    !matches!(std::env::var("NET_PARITY_REPAIRED").as_deref(), Ok("0"))
}

fn wbits(v: u64) -> usize {
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    w
}

fn tmpdir(tag: &str) -> std::path::PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!("talus_t_{}_{tag}_{nanos}", std::process::id()))
}

/// Run the networked CEF on all parties; Ok((w1, x)) if every party opens the same pair.
async fn net_cef(
    tag: &str,
    whs: &[u64],
    rhos: &[u64],
    alpha: u64,
    gamma2: u64,
) -> Result<(u64, u64), String> {
    let q = talus_core::params::Q as u64;
    let m = (q - 1) / alpha;
    let (l_alpha, m_width) = (wbits(alpha - 1), wbits(m));
    let mut b_public = 0u64;
    let mut w1h = Vec::new();
    for (h, &wh) in whs.iter().enumerate() {
        assert!(wh < q && rhos[h] < alpha);
        b_public += wh % alpha + rhos[h];
        w1h.push(wh / alpha);
    }
    let mut srng = ChaCha20Rng::seed_from_u64(0x442);
    let rho_sh = Arc::new(share_ints_for_test(rhos, l_alpha, T, N, &mut srng));
    let w1h_sh = Arc::new(share_ints_for_test(&w1h, m_width, T, N, &mut srng));
    let triples = Arc::new(deal_triples(40_000, T, N, &mut srng).map_err(|e| e.to_string())?);
    let dir = tmpdir(tag);
    let parties = connect_local_mesh(N, &dir)
        .await
        .map_err(|e| e.to_string())?;
    let mut tasks = Vec::new();
    for p in parties {
        let (rho_sh, w1h_sh, triples) = (rho_sh.clone(), w1h_sh.clone(), triples.clone());
        tasks.push(tokio::spawn(async move {
            let idx = (p.my_id() - 1) as usize;
            let mut tape = Tape::new(0);
            let (w1, x) = cef_combine_coord(
                &p,
                &mut tape,
                &rho_sh[idx],
                &w1h_sh[idx],
                b_public,
                alpha,
                q,
                gamma2,
                N,
                &triples[idx],
                T,
            )
            .await
            .map_err(|e| format!("{e:#}"))?;
            let w1v = open_int(&p, 900_000_000, &w1, T)
                .await
                .map_err(|e| format!("{e:#}"))?;
            let xv = open_int(&p, 950_000_000, &x, T)
                .await
                .map_err(|e| format!("{e:#}"))?;
            Ok::<(u64, u64), String>((w1v, xv))
        }));
    }
    let mut outs = Vec::new();
    for t in tasks {
        outs.push(t.await.map_err(|e| e.to_string())??);
    }
    let _ = std::fs::remove_dir_all(&dir);
    if outs.iter().all(|o| *o == outs[0]) {
        Ok(outs[0])
    } else {
        Err(format!("parties disagree: {outs:?}"))
    }
}

fn expected(whs: &[u64], alpha: u64, gamma2: u64) -> (u64, u64) {
    let q = talus_core::params::Q as u64;
    let s = (whs.iter().map(|&v| v as u128).sum::<u128>() % q as u128) as u64;
    (decompose(s as u32, gamma2 as u32).0 as u64, s % alpha)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
#[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
async fn net_cef_signed_boundary_parity() {
    let rep = repaired();
    let q = talus_core::params::Q as u64;
    let (a44, g44) = (MlDsa44::ALPHA, MlDsa44::GAMMA2 as u64);
    let (a65, g65) = (MlDsa65::ALPHA, MlDsa65::GAMMA2 as u64);
    let z = [0u64; 5];
    // the same dealers' values at every level (`alpha` only keeps the closures' shape alike)
    let normal =
        |_alpha: u64| -> Vec<u64> { (0..5u64).map(|h| ((q / 2) + h * 700_003) % q).collect() };
    let mixed_rho =
        |alpha: u64| -> Vec<u64> { (0..5u64).map(|h| (h * 2_654_435_761) % alpha).collect() };
    // (label, level, dealers' canonical ŵ_h, masks ρ_h, is a NEGATIVE-intermediate boundary)
    let cases: Vec<(&str, &str, Vec<u64>, Vec<u64>, bool)> = vec![
        (
            "ML-65 every dealer q-1, zero masks (B=0, k=4)",
            "65",
            vec![q - 1; 5],
            z.to_vec(),
            true,
        ),
        (
            "ML-65 every dealer q-1, one mask = 1 (B=1, k=4)",
            "65",
            vec![q - 1; 5],
            vec![1, 0, 0, 0, 0],
            true,
        ),
        (
            "ML-65 mixed highs [q-1 x4, 15a], zero masks",
            "65",
            vec![q - 1, q - 1, q - 1, q - 1, 15 * a65],
            z.to_vec(),
            true,
        ),
        (
            "ML-65 [q-1 x4, 0], zero masks (k=3)",
            "65",
            vec![q - 1, q - 1, q - 1, q - 1, 0],
            z.to_vec(),
            true,
        ),
        (
            "ML-65 [6a x3, 0, 0], zero masks (near-zero, k=1)",
            "65",
            vec![6 * a65, 6 * a65, 6 * a65, 0, 0],
            z.to_vec(),
            true,
        ),
        (
            "ML-44 every dealer q-1, zero masks (B=0, k=4)",
            "44",
            vec![q - 1; 5],
            z.to_vec(),
            true,
        ),
        (
            "ML-44 [23a, 23a, 0, 0, 0], zero masks (near-zero, k=1)",
            "44",
            vec![23 * a44, 23 * a44, 0, 0, 0],
            z.to_vec(),
            true,
        ),
        (
            "ML-65 normal fixture, mixed masks",
            "65",
            normal(a65),
            mixed_rho(a65),
            false,
        ),
        (
            "ML-44 normal fixture, mixed masks",
            "44",
            normal(a44),
            mixed_rho(a44),
            false,
        ),
    ];
    let mut base_boundary_failures = 0;
    let mut fails = Vec::new();
    for (i, (label, lvl, whs, rhos, boundary)) in cases.iter().enumerate() {
        let (alpha, gamma2) = if *lvl == "65" { (a65, g65) } else { (a44, g44) };
        let want = expected(whs, alpha, gamma2);
        let got = net_cef(&format!("c{i}"), whs, rhos, alpha, gamma2).await;
        let ok = got.as_ref().map(|g| *g == want).unwrap_or(false);
        println!(
            "CEF [{}] {label}: got {:?} want (w1,x) {:?}",
            if ok { "MATCH" } else { "MISMATCH" },
            got,
            want
        );
        if rep && !ok {
            fails.push(label.to_string());
        }
        if !rep && !ok && *boundary {
            base_boundary_failures += 1;
        }
        if !rep && !ok && !*boundary {
            fails.push(format!("base fails a NORMAL case: {label}"));
        }
    }
    if rep {
        // public-parameter guard (repaired engine only): an out-of-range committee is rejected up front.
        let dir = tmpdir("guard");
        let parties = connect_local_mesh(N, &dir).await.unwrap();
        let p = &parties[0];
        let mut tape = Tape::new(0);
        let r = cef_combine_coord(p, &mut tape, &[], &[], 0, a44, q, g44, 100, &[], T).await;
        assert!(r.is_err() && format!("{:#}", r.err().unwrap()).contains("out of supported range"));
        let r0 = cef_combine_coord(p, &mut tape, &[], &[], 0, 0, q, g44, 5, &[], T).await;
        assert!(r0.is_err());
        drop(parties);
        let _ = std::fs::remove_dir_all(&dir);
        println!(
            "CEF [PASS] repaired engine rejects out-of-range public parameters (|C|=100; alpha=0)"
        );
        assert!(fails.is_empty(), "mismatches: {fails:?}");
        println!("CEF RESULT: all legal boundary and normal cases match (w1 AND x)");
    } else {
        assert!(fails.is_empty(), "{fails:?}");
        assert!(
            base_boundary_failures > 0,
            "the base must FAIL at least one legal boundary case before the repair is claimed"
        );
        println!("CEF RESULT base: {base_boundary_failures} legal boundary case(s) FAIL; normal cases match");
    }
}

/// Run `f` on every party of a fresh n=5 mesh; collect the per-party results.
async fn on_mesh<F, Fut, R>(tag: &str, f: F) -> Vec<R>
where
    F: Fn(Party, usize) -> Fut + Send + Sync + Clone + 'static,
    Fut: std::future::Future<Output = R> + Send + 'static,
    R: Send + 'static,
{
    let dir = tmpdir(tag);
    let parties = connect_local_mesh(N, &dir).await.unwrap();
    let mut tasks = Vec::new();
    for p in parties {
        let f = f.clone();
        let idx = (p.my_id() - 1) as usize;
        tasks.push(tokio::spawn(async move { f(p, idx).await }));
    }
    let mut out = Vec::new();
    for t in tasks {
        out.push(t.await.unwrap());
    }
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn sh(v: u8, seed: u64) -> Arc<Vec<BitShare>> {
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    Arc::new(bshare(v, T, N, &mut rng).unwrap())
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn typed_boolean_openings() {
    let rep = repaired();
    // a. legal bits open unchanged (open_bit and open_bits)
    for bit in [0u8, 1] {
        let s = sh(bit, 10 + bit as u64);
        let r = on_mesh("leg", move |p, i| {
            let s = s.clone();
            async move {
                open_bit(&p, 7, &s[i], T)
                    .await
                    .map_err(|e| format!("{e:#}"))
            }
        })
        .await;
        assert!(
            r.iter().all(|x| x.as_ref().ok() == Some(&bit)),
            "legal bit {bit}: {r:?}"
        );
    }
    let bits = [0u8, 1, 1, 0];
    let shs: Vec<Arc<Vec<BitShare>>> = bits
        .iter()
        .enumerate()
        .map(|(j, &b)| sh(b, 20 + j as u64))
        .collect();
    let shs = Arc::new(shs);
    let r = on_mesh("legs", {
        let shs = shs.clone();
        move |p, i| {
            let shs = shs.clone();
            async move {
                let mine: Vec<BitShare> = shs.iter().map(|s| s[i]).collect();
                open_bits(&p, 9, &mine, T)
                    .await
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    assert!(
        r.iter().all(|x| x.as_ref().ok() == Some(&bits.to_vec())),
        "legal open_bits: {r:?}"
    );
    println!("TYPED [PASS] legal bits open unchanged (open_bit 0/1, open_bits [0,1,1,0])");

    // b. a CONSISTENT sharing of the non-bit secret 2
    let s2 = sh(2, 30);
    let r = on_mesh("nb", {
        let s2 = s2.clone();
        move |p, i| {
            let s2 = s2.clone();
            async move {
                open_bit(&p, 11, &s2[i], T)
                    .await
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    if rep {
        assert!(
            r.iter()
                .all(|x| x.as_ref().err().is_some_and(|e| e.contains("not in {0,1}"))),
            "must reject secret 2: {r:?}"
        );
        println!("TYPED [PASS] consistent sharing of 2 rejected as ill-typed (open_bit)");
    } else {
        println!(
            "TYPED [BASE] consistent sharing of 2 via open_bit -> {:?} (accepted: the gap)",
            r[0]
        );
        assert!(
            r.iter().all(|x| x.as_ref().ok() == Some(&2)),
            "base accepts 2: {r:?}"
        );
    }
    let mixed = Arc::new(vec![sh(1, 31), sh(2, 32)]);
    let r = on_mesh("nbs", {
        let mixed = mixed.clone();
        move |p, i| {
            let mixed = mixed.clone();
            async move {
                let mine: Vec<BitShare> = mixed.iter().map(|s| s[i]).collect();
                open_bits(&p, 13, &mine, T)
                    .await
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    if rep {
        assert!(
            r.iter().all(|x| x
                .as_ref()
                .err()
                .is_some_and(|e| e.contains("open_bits[1]") && e.contains("not in {0,1}"))),
            "{r:?}"
        );
        println!("TYPED [PASS] open_bits position 1 = 2 rejected as ill-typed");
    } else {
        println!("TYPED [BASE] open_bits [1, 2] -> {:?}", r[0]);
    }

    // c. inconsistent sharing of a legal bit: party 5's share off the polynomial
    let mut bad = (*sh(1, 40)).clone();
    bad[4].value ^= 0x10;
    let bad = Arc::new(bad);
    let r = on_mesh("inc", {
        let bad = bad.clone();
        move |p, i| {
            let bad = bad.clone();
            async move {
                open_bit(&p, 15, &bad[i], T)
                    .await
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    assert!(
        r.iter().all(|x| x
            .as_ref()
            .err()
            .is_some_and(|e| e.contains("InconsistentShares"))),
        "inconsistency kept distinct: {r:?}"
    );
    println!("TYPED [PASS] inconsistent sharing still reported as InconsistentShares (both)");

    // d. gate level: AND with a non-bit operand (secret 2) and a legal operand
    let mut rng = ChaCha20Rng::seed_from_u64(50);
    let tri = Arc::new(deal_triples(8, T, N, &mut rng).unwrap());
    let (x2, y1, x1) = (sh(2, 51), sh(1, 52), sh(1, 53));
    let r = on_mesh("gate", {
        let (tri, x2, y1) = (tri.clone(), x2.clone(), y1.clone());
        move |p, i| {
            let (tri, x2, y1) = (tri.clone(), x2.clone(), y1.clone());
            async move {
                authenticated_and(&p, 100, x2[i], y1[i], &tri[i][0], T)
                    .await
                    .map(|z| z.value)
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    if rep {
        assert!(
            r.iter()
                .all(|x| x.as_ref().err().is_some_and(|e| e.contains("not in {0,1}"))),
            "gate must reject a non-bit operand: {r:?}"
        );
        println!("TYPED [PASS] AND with a non-bit operand rejected at the gate (before any nonlinear output)");
    } else {
        assert!(r.iter().all(|x| x.is_ok()), "base gate accepts: {r:?}");
        println!("TYPED [BASE] AND with a non-bit operand -> accepted (the gap)");
    }
    let r = on_mesh("gate1", {
        let (tri, x1, y1) = (tri.clone(), x1.clone(), y1.clone());
        move |p, i| {
            let (tri, x1, y1) = (tri.clone(), x1.clone(), y1.clone());
            async move {
                let z = authenticated_and(&p, 200, x1[i], y1[i], &tri[i][1], T)
                    .await
                    .map_err(|e| format!("{e:#}"))?;
                open_bit(&p, 300, &z, T).await.map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    assert!(
        r.iter().all(|x| x.as_ref().ok() == Some(&1)),
        "legal AND 1&1: {r:?}"
    );
    println!("TYPED [PASS] legal AND 1&1 = 1 unchanged");

    // e. operand/triple point alignment (guard)
    let r = on_mesh("align", {
        let (tri, x1, y1) = (tri.clone(), x1.clone(), y1.clone());
        move |p, i| {
            let (tri, x1, y1) = (tri.clone(), x1.clone(), y1.clone());
            async move {
                // party 1 aborts locally; the others must not wait forever for its share
                let mut p = p;
                p.set_round_timeout(Some(std::time::Duration::from_secs(5)));
                let mut t: TripleShare = tri[i][2];
                if i == 0 {
                    t.a.x = 9;
                } // party 1's triple share carries a foreign point
                authenticated_and(&p, 400, x1[i], y1[i], &t, T)
                    .await
                    .map(|z| z.value)
                    .map_err(|e| format!("{e:#}"))
            }
        }
    })
    .await;
    if rep {
        assert!(
            r[0].as_ref()
                .err()
                .is_some_and(|e| e.contains("not aligned")),
            "party 1 must reject: {:?}",
            r[0]
        );
        println!("TYPED [PASS] misaligned triple point rejected locally at party 1");
    } else {
        println!(
            "TYPED [BASE] misaligned triple point at party 1 -> {:?}",
            r[0]
        );
    }
    let _: Option<ShareInt> = None;
}

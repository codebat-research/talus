//! Networked authenticated Beaver AND + `bit_gt` over the
//! [`crate::net_mesh`] mesh.
//!
//! The CEF's one non-linear gate is the authenticated Beaver AND
//! ([`talus_mpc::cef_and::authenticated_and`]); every secure comparison
//! (`talus_mpc::bitltc::bit_gt`, crate-private outside test builds, used by `F_Rand`'s `d = 1[r > 2·eta]` and the
//! CEF) is a circuit of them. Distributing the AND is exactly: **open `d = x⊕a`
//! and `e = y⊕b`** (two boolean `F_Open`s over the mesh, honest-majority
//! consistency check, which aborts on an off-polynomial share) and then recombine locally — `[z] = [c] ⊕ e·[a] ⊕ d·[b] ⊕
//! d·e`. Each party runs the SAME per-share arithmetic as the single-process
//! gadget on its OWN share, so the opened value and the result are identical to
//! the reference — now over real mTLS.
//!
//! The Beaver triple itself is non-interactive in the paper (pairwise-seed PRSS),
//! so it costs no round; here it is modeled by pre-distributing triples from a
//! CENTRAL test pool ([`deal_triples`], reusing [`talus_mpc::cef_and`]'s single-process
//! generator: correct `c = a∧b`, but dealt by one process from the caller's seed — the
//! CI tests and the demo binary pass a PUBLIC seed, so every party can know all triple
//! masks). A PRSS derivation from pairwise seeds is the paper's model and is NOT
//! implemented here; the on-mesh cost — the two 1-bit openings per AND — would be the same.
//!
//! `bit_gt` mirrors the single-process circuit gate-for-gate: an MSB→LSB scan
//! maintaining `[[gt]]` and `[[eq]]`, three networked ANDs per bit. It is
//! deliberately un-optimized (matching the reference); batching the comparisons
//! across coordinates is a throughput optimisation, not a correctness
//! change.

use std::collections::{BTreeMap, HashMap};

use anyhow::{anyhow, ensure, Context, Result};
use rand::Rng;
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};

use talus_core::sharing::PartyId;
use talus_mpc::boolean::{bshare, gf_inv, gf_mul, BitShare};
use talus_mpc::cef_and::{bopen_bit, gen_and_triple};

use crate::net_mesh::Party;

/// Wire form of a [`BitShare`] (both fields are `u8`; a tiny explicit type keeps
/// the mesh payloads self-describing).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
struct WireBit {
    x: u8,
    value: u8,
}

impl From<BitShare> for WireBit {
    fn from(s: BitShare) -> Self {
        WireBit {
            x: s.x,
            value: s.value,
        }
    }
}
impl From<WireBit> for BitShare {
    fn from(w: WireBit) -> Self {
        BitShare {
            x: w.x,
            value: w.value,
        }
    }
}

/// One party's share of a Beaver AND triple `([a],[b],[c=a∧b])`.
#[derive(Debug, Clone, Copy)]
pub struct TripleShare {
    pub a: BitShare,
    pub b: BitShare,
    pub c: BitShare,
}

/// TEST / reference helper standing in for non-interactive PRSS: generate `count`
/// Beaver triples from the single-process generator and split each into per-party
/// shares. `out[j][k]` is party `j+1`'s share of triple `k`. This is a CENTRAL dealer:
/// whoever knows `rng`'s seed knows every triple (callers here use public seeds). The
/// pairwise-seed derivation the paper assumes is not implemented.
pub fn deal_triples(
    count: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Vec<Vec<TripleShare>>> {
    let mut out: Vec<Vec<TripleShare>> = vec![Vec::with_capacity(count); n];
    if field_gates() {
        // TEST: generic GF(2^8) field triples (a, b uniform in the field, c = a*b), same dealer and seed discipline
        for _ in 0..count {
            let (av, bv): (u8, u8) = (rng.gen(), rng.gen());
            let cv = gf_mul(av, bv);
            let (sa, sb, sc) = (
                bshare(av, threshold, n, rng).map_err(|e| anyhow!("bshare: {e:?}"))?,
                bshare(bv, threshold, n, rng).map_err(|e| anyhow!("bshare: {e:?}"))?,
                bshare(cv, threshold, n, rng).map_err(|e| anyhow!("bshare: {e:?}"))?,
            );
            for (j, party) in out.iter_mut().enumerate() {
                party.push(TripleShare {
                    a: sa[j],
                    b: sb[j],
                    c: sc[j],
                });
            }
        }
        return Ok(out);
    }
    for _ in 0..count {
        let t = gen_and_triple(threshold, n, rng).map_err(|e| anyhow!("gen_and_triple: {e:?}"))?;
        for (j, party) in out.iter_mut().enumerate() {
            party.push(TripleShare {
                a: t.a[j],
                b: t.b[j],
                c: t.c[j],
            });
        }
    }
    Ok(out)
}

/// Networked boolean bit-VSS (one mesh round): every committee party bit-shares
/// its OWN `my_value` (its low `width` bits) to the whole committee — per bit a
/// degree-`(T-1)` boolean sharing, sending each peer that peer's share — and
/// collects the share it holds of every OTHER dealer's value. Returns
/// `{dealer_id → this party's `width`-bit ShareInt of that dealer's value}`.
///
/// This is how a party that KNOWS a plaintext value (e.g. its own `⌊ŵ_h/α⌋` or
/// mask `ρ_h`, derived locally from its private `ŷ_h`) hands the CEF a boolean
/// sharing to compute on — the bridge from the per-party Phase-A outputs to the
/// shared Phase-B CEF inputs.
pub async fn bit_deal(
    party: &Party,
    round: u64,
    my_value: u64,
    width: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<BTreeMap<PartyId, Vec<BitShare>>> {
    let me = party.my_id();
    // Per peer j, assemble j's `width`-bit share of my value.
    let mut per_peer: HashMap<PartyId, Vec<BitShare>> = (1..=n as u32)
        .map(|j| (j, Vec::with_capacity(width)))
        .collect();
    for b in 0..width {
        let bit = ((my_value >> b) & 1) as u8;
        let shares = bshare(bit, threshold, n, rng).map_err(|e| anyhow!("bshare: {e:?}"))?;
        for (j, sh) in shares.into_iter().enumerate() {
            per_peer.get_mut(&((j + 1) as u32)).unwrap().push(sh);
        }
    }

    // Send each peer its share-row; keep my own.
    for &j in party.peers() {
        let row: Vec<WireBit> = per_peer[&j].iter().map(|&s| WireBit::from(s)).collect();
        party.send_to(round, j, &row).await?;
    }

    let inbound: HashMap<PartyId, Vec<WireBit>> = party
        .recv_from_all(round)
        .await
        .context("recv bit_deal rows")?;

    let mut held: BTreeMap<PartyId, Vec<BitShare>> = BTreeMap::new();
    held.insert(me, per_peer.remove(&me).unwrap());
    for (dealer, row) in inbound {
        held.insert(dealer, row.into_iter().map(BitShare::from).collect());
    }
    Ok(held)
}

/// `λ_i(0)` over `GF(2^8)` for the point set `ids` (used to Lagrange-reduce a
/// degree-`2(T-1)` product back to the secret at `0`). Mirrors `boolean`'s
/// internal helper using the public `gf_mul`/`gf_inv`.
fn lagrange0_coeff(ids: &[u8], i: usize) -> u8 {
    let xi = ids[i];
    let mut num = 1u8;
    let mut den = 1u8;
    for (j, &xj) in ids.iter().enumerate() {
        if j == i {
            continue;
        }
        num = gf_mul(num, xj); // (0 - xj) = xj  in char 2
        den = gf_mul(den, xi ^ xj); // xi - xj = xi ^ xj
    }
    gf_mul(num, gf_inv(den))
}

/// Generate ONE Beaver AND triple `([a],[b],[c=a∧b])` JOINTLY over the mesh — the
/// real-privacy replacement for the seed-derived [`deal_triples`]: `a, b` are
/// uniform and NO single party knows them (or `c`). Honest-majority DN07/GRR
/// multiplication (needs `n ≥ 2T-1`), three mesh rounds (`round..round+3`):
///   1. each party contributes a random bit to `[a]` and `[b]` via [`bit_deal`],
///      summed on shares → jointly-uniform `[a]`, `[b]`;
///   2. LOCAL product `π = a_i·b_i` lands on the degree-`2(T-1)` product
///      polynomial; each party re-shares its `π` (a fresh degree-`(T-1)` sharing);
///   3. `[c] = Σ_{i=1}^{2T-1} λ_i·[π_i]` — the public Lagrange reduction of the
///      product poly at `0`, a linear combination of the re-sharings.
///
/// Returns this party's [`TripleShare`]. Correct-by-construction: `c = a∧b`.
pub async fn gen_triple_distributed(
    party: &Party,
    round: u64,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<TripleShare> {
    if n < 2 * threshold - 1 {
        return Err(anyhow!("distributed triple needs n >= 2T-1"));
    }
    let me = party.my_id();

    // 1. Jointly-uniform [a], [b]: each party bit-deals a random bit; sum on shares.
    let ca = (rng.gen::<u8>() & 1) as u64;
    let cb = (rng.gen::<u8>() & 1) as u64;
    let a_held = bit_deal(party, round, ca, 1, threshold, n, rng).await?;
    let b_held = bit_deal(party, round + 1, cb, 1, threshold, n, rng).await?;
    let a_val = a_held.values().fold(0u8, |acc, row| acc ^ row[0].value);
    let b_val = b_held.values().fold(0u8, |acc, row| acc ^ row[0].value);

    // 2. Local product π = a_i·b_i (a share on the degree-2(T-1) product poly), then
    //    re-share π as a fresh degree-(T-1) sharing to the committee.
    let pi = gf_mul(a_val, b_val);
    let pi_shares = bshare(pi, threshold, n, rng).map_err(|e| anyhow!("reshare pi: {e:?}"))?;
    for &j in party.peers() {
        party
            .send_to(round + 2, j, &WireBit::from(pi_shares[(j - 1) as usize]))
            .await?;
    }
    let inbound: HashMap<PartyId, WireBit> = party
        .recv_from_all(round + 2)
        .await
        .context("recv pi re-shares")?;
    let mut held_pi: HashMap<PartyId, u8> = HashMap::new();
    held_pi.insert(me, pi_shares[(me - 1) as usize].value);
    for (dealer, wb) in inbound {
        held_pi.insert(dealer, wb.value);
    }

    // 3. [c]_me = Σ_{i=1}^{2T-1} λ_i · [π_i]_me  (Lagrange at 0 over the first 2T-1 points).
    let ids: Vec<u8> = (1..=(2 * threshold - 1) as u8).collect();
    let mut c_val = 0u8;
    for (idx, &j) in ids.iter().enumerate() {
        let lam = lagrange0_coeff(&ids, idx);
        c_val ^= gf_mul(lam, held_pi[&(j as u32)]);
    }

    Ok(TripleShare {
        a: BitShare {
            x: me as u8,
            value: a_val,
        },
        b: BitShare {
            x: me as u8,
            value: b_val,
        },
        c: BitShare {
            x: me as u8,
            value: c_val,
        },
    })
}

/// Batch-generate `count` jointly generated Beaver triples, interface-compatible with
/// the offline [`deal_triples`] pool (`gen_triples_distributed(party, base, count, t, n,
/// rng).await?` in place of a slice of `deal_triples(...)[idx]`). Each triple is
/// generated over the mesh (`c=a∧b`; with honest parties' private randomness, `a,b` are
/// not known to any single party in the semi-honest setting) and uses 3 rounds, so the
/// batch occupies `[round_base, round_base + 4·count)`. Qualifier: functional
/// interchangeability is demonstrated; malicious security, seed secrecy and its use
/// as a production triple source are NOT established here. Slow — each triple is a
/// full sub-protocol.
pub async fn gen_triples_distributed(
    party: &Party,
    round_base: u64,
    count: usize,
    threshold: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Vec<TripleShare>> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let round = round_base + (i as u64) * 4;
        out.push(gen_triple_distributed(party, round, threshold, n, rng).await?);
    }
    Ok(out)
}

/// Jointly sample a uniform `ρ ∈ [0, α)` as a boolean sharing over the mesh (the
/// networked low-part mask, replacing a locally-chosen mask): by rejection, sample a
/// jointly-uniform `l`-bit value (`l = ⌈log2 α⌉`; each party bit-deals random bits,
/// summed on shares so no party knows the result, given secret triples and honest
/// parties' private randomness; not with the public-seed test pool), open `[r ≥ α]` via `bit_gt`, and
/// resample if set. Every party opens the SAME reject flag, so they agree on
/// accept/reject and stay in lockstep; the accepted `[r]` is a fresh degree-`(T-1)`
/// boolean sharing of a uniform `ρ ∈ [0, α)` that no single party learns. Consumes
/// `3·l` triples per rejection round (globally, so none is reused).
pub async fn sample_rho(
    party: &Party,
    round_base: u64,
    alpha: u64,
    threshold: usize,
    n: usize,
    triples: &[TripleShare],
    rng: &mut ChaCha20Rng,
) -> Result<Vec<BitShare>> {
    let me = party.my_id() as u8;
    let mut l = 1usize;
    while (1u64 << l) < alpha {
        l += 1;
    } // smallest l with 2^l ≥ α, so 2^l ∈ [α, 2α) ⇒ accept prob > 1/2
    let mut gti = 0usize; // global triple index — never reuse a triple across rounds
    let mut iter = 0u64;
    loop {
        let base = round_base + iter * (6 * l as u64 + 8);

        // 1. jointly-uniform [r] on l bits: each party bit-deals l random bits, XOR on shares.
        let cr = rng.gen::<u64>() & ((1u64 << l) - 1);
        let held = bit_deal(party, base, cr, l, threshold, n, rng).await?;
        let mut r_share: Vec<BitShare> = (0..l).map(|_| BitShare { x: me, value: 0 }).collect();
        for row in held.values() {
            for b in 0..l {
                r_share[b].value ^= row[b].value;
            }
        }

        // 2. reject flag [r ≥ α] = [r > α-1]; open it (all parties agree).
        if gti + 3 * l > triples.len() {
            return Err(anyhow!("sample_rho: triple pool exhausted"));
        }
        let flag_share = bit_gt(
            party,
            base + 1,
            &r_share,
            alpha - 1,
            &triples[gti..],
            threshold,
        )
        .await?;
        gti += 3 * l;
        let flag = open_bit(party, base + 1 + 6 * l as u64, &flag_share, threshold).await?;
        if flag == 0 {
            return Ok(r_share); // accepted: ρ = r ∈ [0, α)
        }
        iter += 1;
        if iter > 64 {
            return Err(anyhow!("sample_rho: too many rejections"));
        }
    }
}

/// Networked boolean `F_Open` (one mesh round): every party broadcasts its
/// `GF(2^8)` share and each reconstructs by degree-`(T-1)` honest-majority
/// consistency check ([`talus_mpc::cef_and::bopen_checked`]). Returns the opened bit, or an
/// `InconsistentShares` error (abort; its party id is a diagnostic, not an attribution) if a
/// broadcast share is off the polynomial. TYPED opening ([`bopen_bit`]):
/// after the consistency check and reconstruction, a reconstructed value outside
/// `{0,1}` is rejected as ill-typed (individual shares are never range-checked). Use
/// only for BOOLEAN secrets; arithmetic openings go through `net_vss`.
pub async fn open_bit(
    party: &Party,
    round: u64,
    my_share: &BitShare,
    threshold: usize,
) -> Result<u8> {
    let me = u8::try_from(party.my_id())
        .map_err(|_| anyhow!("open_bit: own id is not a GF(2^8) point"))?;
    ensure!(
        my_share.x == me,
        "open_bit: own share point != own authenticated id"
    );
    party.broadcast(round, &WireBit::from(*my_share)).await?;
    // `recv_from_all` returns exactly the configured peers, keyed by the TLS-authenticated link id
    // (net_mesh: try_take keeps only expected senders; reader_loop drops frames whose `from` != link).
    let inbound: HashMap<PartyId, WireBit> = party
        .recv_from_all(round)
        .await
        .context("recv open_bit shares")?;
    ensure!(
        inbound.len() == party.peers().len(),
        "open_bit: missing peer share"
    );
    let mut all: Vec<BitShare> = Vec::with_capacity(inbound.len() + 1);
    all.push(*my_share);
    for (pid, wb) in inbound {
        // Input contract: the evaluation point is the authenticated sender id (checked
        // u32 -> u8), never the self-declared `WireBit.x`; a mismatch is rejected.
        let px =
            u8::try_from(pid).map_err(|_| anyhow!("open_bit: sender id is not a GF(2^8) point"))?;
        ensure!(
            wb.x == px,
            "open_bit: declared point != authenticated sender"
        );
        all.push(BitShare {
            x: px,
            value: wb.value,
        });
    }
    bopen_bit(&all, threshold).map_err(|e| anyhow!("open_bit: {e:?}"))
}

/// Batched `F_Open`: reconstruct `k` INDEPENDENT bits in ONE broadcast + ONE
/// barrier (a single frame carrying all `k` shares), instead of `k` separate
/// `open_bit` rounds. Reconstruction is identical per position, so the opened
/// bits are byte-for-byte the same as `k` sequential `open_bit`s — this only
/// coalesces the framing (the measured cost driver), it changes no value. Used
/// wherever several bits are ready to open together (an AND's `d,e`; every bit of
/// an integer `open_int`).
pub async fn open_bits(
    party: &Party,
    round: u64,
    my_shares: &[BitShare],
    threshold: usize,
) -> Result<Vec<u8>> {
    let me = u8::try_from(party.my_id())
        .map_err(|_| anyhow!("open_bits: own id is not a GF(2^8) point"))?;
    ensure!(
        my_shares.iter().all(|s| s.x == me),
        "open_bits: own share point != own authenticated id"
    );
    let wire: Vec<WireBit> = my_shares.iter().map(|s| WireBit::from(*s)).collect();
    party.broadcast(round, &wire).await?;
    let inbound: HashMap<PartyId, Vec<WireBit>> = party
        .recv_from_all(round)
        .await
        .context("recv open_bits shares")?;
    ensure!(
        inbound.len() == party.peers().len(),
        "open_bits: missing peer shares"
    );
    let k = my_shares.len();
    // Input contract: exactly k shares per peer, every declared point equal to the
    // authenticated sender id (checked u32 -> u8).
    let mut checked: Vec<Vec<BitShare>> = Vec::with_capacity(inbound.len());
    for (pid, wv) in inbound {
        let px = u8::try_from(pid)
            .map_err(|_| anyhow!("open_bits: sender id is not a GF(2^8) point"))?;
        ensure!(
            wv.len() == k,
            "open_bits: wrong number of shares from a peer"
        );
        ensure!(
            wv.iter().all(|w| w.x == px),
            "open_bits: declared point != authenticated sender"
        );
        checked.push(
            wv.into_iter()
                .map(|w| BitShare {
                    x: px,
                    value: w.value,
                })
                .collect(),
        );
    }
    let mut out = Vec::with_capacity(k);
    for j in 0..k {
        let mut all: Vec<BitShare> = Vec::with_capacity(checked.len() + 1);
        all.push(my_shares[j]);
        for wv in &checked {
            all.push(wv[j]);
        }
        // TYPED opening: every position is a BOOLEAN secret (an AND's d,e; a bit of an
        // integer in `open_int`), so a reconstructed value outside {0,1} is rejected.
        out.push(bopen_bit(&all, threshold).map_err(|e| anyhow!("open_bits[{j}]: {e:?}"))?);
    }
    Ok(out)
}

/// Networked authenticated Beaver AND: from this party's shares `x_i`, `y_i` and
/// its triple share, open `d = x⊕a` and `e = y⊕b` (two boolean `F_Open`s over the
/// mesh, using rounds `round` and `round+1`), then return this party's share of
/// `x∧y` = `[c] ⊕ e·[a] ⊕ d·[b] ⊕ d·e`. The two masked openings reveal nothing
/// about `x, y` (uniform `a, b`); the recombination is the exact per-share
/// arithmetic of the single-process gadget.
pub async fn authenticated_and(
    party: &Party,
    round: u64,
    x_i: BitShare,
    y_i: BitShare,
    triple: &TripleShare,
    threshold: usize,
) -> Result<BitShare> {
    let me = x_i.x;
    // Input contract (the monolithic `check_points_exact`): the operands and all three triple
    // components must carry THIS party's point before the sharewise XOR; `open_bits` then checks
    // the point equals the authenticated own id.
    ensure!(
        y_i.x == me && triple.a.x == me && triple.b.x == me && triple.c.x == me,
        "authenticated_and: operand/triple points not aligned to this party's point"
    );
    let d_i = BitShare {
        x: me,
        value: x_i.value ^ triple.a.value,
    };
    let e_i = BitShare {
        x: me,
        value: y_i.value ^ triple.b.value,
    };
    // d and e are both ready before either opens, so open them in ONE round/frame
    // instead of two (round+1 is left unused; callers already space ANDs ≥2 apart).
    let de = open_bits(party, round, &[d_i, e_i], threshold).await?;
    let (d, e) = (de[0], de[1]);

    // [z] = [c] ⊕ e·[a] ⊕ d·[b] ⊕ d·e, evaluated on THIS party's shares. e·[a] is
    // [a] when e=1 (else 0); d·e is a public constant added into every party's
    // share (the all-`p` degree-0 sharing reconstructs to `p`).
    let mut z = triple.c.value;
    if e == 1 {
        z ^= triple.a.value;
    }
    if d == 1 {
        z ^= triple.b.value;
    }
    if (d & e) == 1 {
        z ^= 1;
    }
    Ok(BitShare { x: me, value: z })
}

/// Networked `[[ 1 if x > bound else 0 ]]`, where `x` is given as this party's
/// bit-shares (`x_bits[i]` = this party's share of bit `i`, LSB-first) and `bound`
/// is public. Mirrors the single-process circuit gate-for-gate: an MSB→LSB scan
/// maintaining `[[gt]]`/`[[eq]]` with three authenticated ANDs per bit. Consumes
/// `3 * x_bits.len()` pre-distributed `triples` (in order) and mesh rounds
/// `[round_base, round_base + 6·x_bits.len())`.
pub async fn bit_gt(
    party: &Party,
    round_base: u64,
    x_bits: &[BitShare],
    bound: u64,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<BitShare> {
    let me = party.my_id() as u8;
    if triples.len() < 3 * x_bits.len() {
        return Err(anyhow!(
            "bit_gt needs 3·{} triples, got {}",
            x_bits.len(),
            triples.len()
        ));
    }
    let c0 = BitShare { x: me, value: 0 };
    let mut gt = BitShare { x: me, value: 0 };
    let mut eq = BitShare { x: me, value: 1 };
    let mut r = round_base;
    let mut ti = 0usize;

    for i in (0..x_bits.len()).rev() {
        let bi = ((bound >> i) & 1) as u8;
        let xi = x_bits[i];
        // "x_i > b_i" here: x_i when b_i==0, else 0.
        let xi_gt = if bi == 0 { xi } else { c0 };
        // "x_i == b_i": x_i when b_i==1, else NOT x_i (= x_i ⊕ public 1).
        let xi_eq = if bi == 1 {
            xi
        } else {
            BitShare {
                x: me,
                value: xi.value ^ 1,
            }
        };

        // gt := gt OR (eq AND xi_gt);  eq := eq AND xi_eq.  (authenticated ANDs)
        let t = authenticated_and(party, r, eq, xi_gt, &triples[ti], threshold).await?;
        r += 2;
        ti += 1;
        let gt_and_t = authenticated_and(party, r, gt, t, &triples[ti], threshold).await?;
        r += 2;
        ti += 1;
        // gt OR t = gt ⊕ t ⊕ (gt ∧ t) — all local after the AND.
        gt = BitShare {
            x: me,
            value: gt.value ^ t.value ^ gt_and_t.value,
        };
        eq = authenticated_and(party, r, eq, xi_eq, &triples[ti], threshold).await?;
        r += 2;
        ti += 1;
    }
    Ok(gt)
}

/// TEST-ONLY switch (default OFF; no default flow sets it): when ON, `deal_triples` deals generic GF(2^8) field
/// triples and `authenticated_and_batch` opens d, e with the CHECKED field opening and recombines with field products.
/// Typed openings elsewhere (link bits, range/accept flags) are unchanged.
static FIELD_GATES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub fn set_field_gates(on: bool) {
    FIELD_GATES.store(on, std::sync::atomic::Ordering::SeqCst);
}
pub static FIELD_OPENED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static FIELD_NONBIT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub fn field_gates() -> bool {
    FIELD_GATES.load(std::sync::atomic::Ordering::SeqCst)
}

/// Checked FIELD opening (one mesh round), as `open_bits` but returning arbitrary GF(2^8) values: every peer's share is
/// bound to its authenticated point, all shares must lie on one degree-(T-1) polynomial; no bit typing.
pub async fn open_field_values(
    party: &Party,
    round: u64,
    my_shares: &[BitShare],
    threshold: usize,
) -> Result<Vec<u8>> {
    let me = u8::try_from(party.my_id())
        .map_err(|_| anyhow!("open_field_values: own id is not a GF(2^8) point"))?;
    ensure!(
        my_shares.iter().all(|s| s.x == me),
        "open_field_values: own share point != own authenticated id"
    );
    let wire: Vec<WireBit> = my_shares.iter().map(|s| WireBit::from(*s)).collect();
    party.broadcast(round, &wire).await?;
    let inbound: HashMap<PartyId, Vec<WireBit>> = party
        .recv_from_all(round)
        .await
        .context("recv open_field_values shares")?;
    ensure!(
        inbound.len() == party.peers().len(),
        "open_field_values: missing peer shares"
    );
    let k = my_shares.len();
    let mut checked: Vec<Vec<BitShare>> = Vec::with_capacity(inbound.len());
    for (pid, wv) in inbound {
        let px = u8::try_from(pid)
            .map_err(|_| anyhow!("open_field_values: sender id is not a GF(2^8) point"))?;
        ensure!(
            wv.len() == k,
            "open_field_values: wrong number of shares from a peer"
        );
        ensure!(
            wv.iter().all(|w| w.x == px),
            "open_field_values: declared point != authenticated sender"
        );
        checked.push(
            wv.into_iter()
                .map(|w| BitShare {
                    x: px,
                    value: w.value,
                })
                .collect(),
        );
    }
    let mut out = Vec::with_capacity(k);
    for j in 0..k {
        let mut all: Vec<BitShare> = Vec::with_capacity(checked.len() + 1);
        all.push(my_shares[j]);
        for wv in &checked {
            all.push(wv[j]);
        }
        let v = talus_mpc::cef_and::bopen_checked(&all, threshold)
            .map_err(|e| anyhow!("open_field_values[{j}]: {e:?}"))?;
        FIELD_OPENED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if v > 1 {
            FIELD_NONBIT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        out.push(v);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use talus_mpc::boolean::{bopen, bshare};

    /// Jointly-generated distributed triples are correct: `c = a∧b` for every triple,
    /// and both values of `a, b` appear. Checked over a real n=5/T=3 TLS mesh; this test
    /// does not establish secrecy or malicious security.
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    async fn distributed_triples_are_real_beaver_triples() {
        let (n, t) = (5usize, 3usize);
        let k = 8usize; // triples per party
        let certs = std::env::temp_dir().join(format!("talus_dtrip_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            tasks.push(tokio::spawn(async move {
                let mut rng = ChaCha20Rng::seed_from_u64(9000 + p.my_id() as u64);
                let mut out = Vec::with_capacity(k);
                for g in 0..k {
                    let base = 10 + g as u64 * 4; // each triple uses 3 rounds
                    out.push(
                        gen_triple_distributed(&p, base, t, n, &mut rng)
                            .await
                            .expect("triple"),
                    );
                }
                out
            }));
        }
        let mut per_party: Vec<Vec<TripleShare>> = Vec::new();
        for task in tasks {
            per_party.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        let (mut saw_a0, mut saw_a1, mut saw_b0, mut saw_b1) = (false, false, false, false);
        for g in 0..k {
            let a_sh: Vec<BitShare> = (0..n).map(|i| per_party[i][g].a).collect();
            let b_sh: Vec<BitShare> = (0..n).map(|i| per_party[i][g].b).collect();
            let c_sh: Vec<BitShare> = (0..n).map(|i| per_party[i][g].c).collect();
            let a = bopen(&a_sh[..t]);
            let b = bopen(&b_sh[..t]);
            let c = bopen(&c_sh[..t]);
            assert_eq!(c, a & b, "triple {g}: c={c} != a&b (a={a},b={b})");
            // Consistency across ANY threshold subset (over-determined check).
            assert_eq!(
                bopen(&c_sh[1..1 + t]),
                c,
                "triple {g}: c not degree-(T-1) consistent"
            );
            match a {
                0 => saw_a0 = true,
                _ => saw_a1 = true,
            }
            match b {
                0 => saw_b0 = true,
                _ => saw_b1 = true,
            }
        }
        assert!(
            saw_a0 && saw_a1 && saw_b0 && saw_b1,
            "a,b not jointly uniform across {k} triples"
        );
    }

    /// Jointly-sampled `ρ` is uniform on `[0, α)` and no single party knows it —
    /// every opened sample is in range and the samples vary. Real n=5/T=3 mesh.
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    async fn networked_rho_sampler_in_range_and_varies() {
        let (n, t) = (5usize, 3usize);
        let alpha = 5u64; // ρ ∈ {0,1,2,3,4}
        let k = 10usize;
        let mut rng = ChaCha20Rng::seed_from_u64(0x54321);
        let triples = deal_triples(4096, t, n, &mut rng).expect("triples");
        let triples = std::sync::Arc::new(triples);
        let certs = std::env::temp_dir().join(format!("talus_rho_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let triples = triples.clone();
            tasks.push(tokio::spawn(async move {
                let mut rng = ChaCha20Rng::seed_from_u64(11_000 + p.my_id() as u64);
                let tri = &triples[(p.my_id() - 1) as usize];
                let mut samples = Vec::with_capacity(k);
                for g in 0..k {
                    let base = 100 + g as u64 * 4096;
                    samples.push(
                        sample_rho(&p, base, alpha, t, n, tri, &mut rng)
                            .await
                            .expect("rho"),
                    );
                }
                samples
            }));
        }
        let mut per_party: Vec<Vec<Vec<BitShare>>> = Vec::new();
        for task in tasks {
            per_party.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        let mut seen = std::collections::HashSet::new();
        for g in 0..k {
            let l = per_party[0][g].len();
            let mut rho = 0u64;
            for b in 0..l {
                let bit_sh: Vec<BitShare> = (0..n).map(|i| per_party[i][g][b]).collect();
                rho |= (bopen(&bit_sh[..t]) as u64) << b;
            }
            assert!(rho < alpha, "sample {g}: ρ={rho} not in [0,{alpha})");
            seen.insert(rho);
        }
        assert!(
            seen.len() >= 2,
            "ρ did not vary across {k} samples (got {seen:?})"
        );
    }

    /// `gen_triples_distributed` can replace the offline pool functionally: sample ρ
    /// with ZERO `deal_triples` — every triple `sample_rho` consumes is jointly
    /// generated over the mesh — and the opened ρ is still in `[0,α)`. This shows
    /// interchangeability end-to-end, not a security property.
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    async fn distributed_triples_feed_sample_rho_zero_pool() {
        let (n, t) = (5usize, 3usize);
        let alpha = 5u64; // ρ ∈ {0,1,2,3,4}
        let certs = std::env::temp_dir().join(format!("talus_dtri_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            tasks.push(tokio::spawn(async move {
                let mut rng = ChaCha20Rng::seed_from_u64(21_000 + p.my_id() as u64);
                // NO deal_triples: the whole pool is generated over the mesh.
                let tri = gen_triples_distributed(&p, 0, 180, t, n, &mut rng)
                    .await
                    .expect("gen triples");
                let base = 10_000; // past the triple-gen rounds [0, 4·180)
                sample_rho(&p, base, alpha, t, n, &tri, &mut rng)
                    .await
                    .expect("rho")
            }));
        }
        let mut per_party: Vec<Vec<BitShare>> = Vec::new();
        for task in tasks {
            per_party.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);

        let l = per_party[0].len();
        let mut rho = 0u64;
        for b in 0..l {
            let bit_sh: Vec<BitShare> = (0..n).map(|i| per_party[i][b]).collect();
            rho |= (bopen(&bit_sh[..t]) as u64) << b;
        }
        assert!(rho < alpha, "zero-pool ρ={rho} not in [0,{alpha})");
    }

    /// Run one networked `bit_gt(x > bound)` at width `l` bits on a fresh n=5/T=3
    /// mesh and return the opened result bit.
    async fn run_bit_gt(x: u64, bound: u64, l: usize, tag: &str) -> u8 {
        let (n, t) = (5usize, 3usize);
        let mut rng = ChaCha20Rng::seed_from_u64(0xC203 ^ (x << 8) ^ bound);

        // Central setup (models the offline pool): bit-share x, deal 3·l triples.
        let x_bit_shares: Vec<Vec<BitShare>> = (0..l)
            .map(|i| bshare(((x >> i) & 1) as u8, t, n, &mut rng).unwrap())
            .collect();
        let triples = deal_triples(3 * l, t, n, &mut rng).expect("triples");

        let certs = std::env::temp_dir().join(format!("talus_and_{tag}_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let idx = (p.my_id() - 1) as usize;
            let my_bits: Vec<BitShare> = x_bit_shares.iter().map(|sh| sh[idx]).collect();
            let my_triples = triples[idx].clone();
            tasks.push(tokio::spawn(async move {
                let gt = bit_gt(&p, 0, &my_bits, bound, &my_triples, t)
                    .await
                    .expect("bit_gt");
                // Open the result (rounds so far used 0..6l; open on a later tag).
                open_bit(&p, 1_000, &gt, t).await.expect("open result")
            }));
        }
        let mut bits = Vec::new();
        for task in tasks {
            bits.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);
        // Every honest party reconstructs the same bit.
        assert!(
            bits.iter().all(|&b| b == bits[0]),
            "parties disagree on bit_gt result"
        );
        bits[0]
    }

    /// Networked `bit_gt` matches the plaintext comparison across the ordering
    /// cases (greater / less / equal), end-to-end over a real TLS mesh.
    #[tokio::test]
    async fn networked_bit_gt_matches_plaintext() {
        assert_eq!(run_bit_gt(13, 10, 5, "gt").await, 1, "13 > 10");
        assert_eq!(run_bit_gt(10, 13, 5, "lt").await, 0, "10 < 13");
        assert_eq!(run_bit_gt(7, 7, 5, "eq").await, 0, "7 == 7 is not >");
    }

    /// The `F_Rand` rejection shape `d = 1[r > 2·eta]` (eta=2 ⇒ bound 4) over the
    /// mesh — the exact gate the distributed nonce sampler needs.
    #[tokio::test]
    async fn networked_bit_gt_rejection_bound_2eta() {
        assert_eq!(run_bit_gt(5, 4, 3, "rej_hi").await, 1, "5 > 4 ⇒ reject");
        assert_eq!(run_bit_gt(3, 4, 3, "rej_lo").await, 0, "3 <= 4 ⇒ keep");
    }
}

//! OPTIONAL lane-batched networked CEF: [`crate::net_cef::cef_combine_coord`] vectorised over k
//! INDEPENDENT coordinates ("lanes"). The library sign path does not call it; the
//! `e2e_v651_*` harness does.
//!
//! Mechanical port, gadget by gadget and line by line, of `net_add` (`add_bits`, `sum_tree`),
//! `net_compare` (`sub_borrow`, `sub_bits`, `less_than_shared`, `mul_const`, `geq_const`,
//! `floor_div_small`, `mod_const_small`) and `net_cef::cef_combine_coord` (signed-boundary
//! offset, shared-quotient reuse, same public-parameter guards). Every scalar Beaver AND becomes one
//! lane-vector AND over the k coordinates through
//! [`crate::net_and_batch::authenticated_and_batch`], and every scalar `bit_gt` becomes
//! [`crate::net_and_batch::bit_gt_batch`] with the same public bound in every lane. Lane j uses
//! the triple at the SAME tape index as the scalar run of coordinate j on its own slice, so the
//! logical triple assignment is unchanged. The two ANDs of one full adder (a∧b, cin∧(a⊕b)) or
//! full subtractor ((¬x)∧(y⊕bin), y∧bin) have inputs fixed before either opens, so they share one
//! vector call; nothing else is reordered.
//!
//! Public-domain contract (all checked BEFORE any message is sent; violations are errors, never
//! truncation or relabelling):
//! * k = 0 lanes returns an empty result and sends nothing.
//! * Every lane has exactly `committee` dealer inputs in `rho_bits` and `w1h_bits`; the width of
//!   each dealer's input agrees across lanes; every input bit carries this party's point.
//! * All lanes have the same public B width (true for every legal B); otherwise the caller uses
//!   the scalar path (grouping by public shape is the caller's choice).
//! * The k original triple slices are disjoint; each holds at least the number of triples the
//!   circuit uses (derived by a DRY RUN of the same circuit code, which sends nothing), and those
//!   triples carry this party's point.
//! * The round range `[round_base, round_base + rounds)` (rounds from the same dry run) does not
//!   overflow; tape counters and public products/shifts use checked arithmetic.

use anyhow::{anyhow, bail, ensure, Result};

use talus_mpc::boolean::BitShare;

use crate::net_and::TripleShare;
use crate::net_and_batch::{authenticated_and_batch, bit_gt_batch};
use crate::net_mesh::Party;

/// One bit position across the k lanes.
pub type VBit = Vec<BitShare>;
/// An integer across the k lanes, LSB first: `v[bit][lane]`.
pub type VInt = Vec<VBit>;

/// Round / triple / vector-call bookkeeping shared by all lanes.
#[derive(Debug, Clone)]
pub struct VTape {
    round: u64,
    triple: usize,
    calls: usize,
    rounds_used: u64,
}

impl VTape {
    pub fn new(round_base: u64) -> Self {
        VTape {
            round: round_base,
            triple: 0,
            calls: 0,
            rounds_used: 0,
        }
    }
    /// Logical triples used PER LANE (equals the scalar tape's count for one coordinate).
    pub fn triples_used(&self) -> usize {
        self.triple
    }
    /// `open_bits` vector calls issued by this party.
    pub fn vector_calls(&self) -> usize {
        self.calls
    }
    /// Round tags consumed.
    pub fn rounds_used(&self) -> u64 {
        self.rounds_used
    }
    fn advance(&mut self, rounds: u64, triples: usize, calls: usize) -> Result<()> {
        self.round = self
            .round
            .checked_add(rounds)
            .ok_or_else(|| anyhow!("cef batch: round counter overflow"))?;
        self.rounds_used = self
            .rounds_used
            .checked_add(rounds)
            .ok_or_else(|| anyhow!("cef batch: round counter overflow"))?;
        self.triple = self
            .triple
            .checked_add(triples)
            .ok_or_else(|| anyhow!("cef batch: triple counter overflow"))?;
        self.calls = self
            .calls
            .checked_add(calls)
            .ok_or_else(|| anyhow!("cef batch: call counter overflow"))?;
        Ok(())
    }
}

struct Ctx<'a> {
    /// `None` = dry run: count triples/rounds/calls, send nothing, return zero shares.
    party: Option<&'a Party>,
    tri: &'a [&'a [TripleShare]],
    threshold: usize,
    k: usize,
    me: u8,
}

impl<'a> Ctx<'a> {
    fn konst(&self, b: u8) -> VBit {
        vec![
            BitShare {
                x: self.me,
                value: b
            };
            self.k
        ]
    }
    fn lane_triples(&self, idx: usize) -> Result<Vec<TripleShare>> {
        (0..self.k)
            .map(|j| {
                self.tri[j]
                    .get(idx)
                    .copied()
                    .ok_or_else(|| anyhow!("lane {j}: triple pool exhausted at {idx}"))
            })
            .collect()
    }
}

fn vxor(a: &VBit, b: &VBit) -> Result<VBit> {
    ensure!(
        a.len() == b.len(),
        "cef batch: lane count mismatch in xor ({} vs {})",
        a.len(),
        b.len()
    );
    Ok(a.iter()
        .zip(b)
        .map(|(x, y)| BitShare {
            x: x.x,
            value: x.value ^ y.value,
        })
        .collect())
}

fn vnot(a: &VBit) -> VBit {
    a.iter()
        .map(|x| BitShare {
            x: x.x,
            value: x.value ^ 1,
        })
        .collect()
}

/// Two independent lane-vector ANDs (a∧b with triple index t, c∧d with t+1) in ONE call.
async fn vand2(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    a: &VBit,
    b: &VBit,
    c: &VBit,
    d: &VBit,
) -> Result<(VBit, VBit)> {
    let k = cx.k;
    ensure!(
        a.len() == k && b.len() == k && c.len() == k && d.len() == k,
        "cef batch: lane count mismatch in AND"
    );
    let party = match cx.party {
        None => {
            tape.advance(1, 2, 1)?;
            return Ok((cx.konst(0), cx.konst(0)));
        }
        Some(p) => p,
    };
    let mut xs = a.clone();
    xs.extend_from_slice(c);
    let mut ys = b.clone();
    ys.extend_from_slice(d);
    let mut ts = cx.lane_triples(tape.triple)?;
    ts.extend(
        cx.lane_triples(
            tape.triple
                .checked_add(1)
                .ok_or_else(|| anyhow!("triple index overflow"))?,
        )?,
    );
    let z = authenticated_and_batch(party, tape.round, &xs, &ys, &ts, cx.threshold).await?;
    tape.advance(1, 2, 1)?;
    Ok((z[..k].to_vec(), z[k..].to_vec()))
}

async fn full_adder(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    a: &VBit,
    b: &VBit,
    cin: &VBit,
) -> Result<(VBit, VBit)> {
    let axb = vxor(a, b)?;
    let sum = vxor(&axb, cin)?;
    let (ab, cin_axb) = vand2(cx, tape, a, b, cin, &axb).await?;
    Ok((sum, vxor(&ab, &cin_axb)?))
}

async fn add_bits(cx: &Ctx<'_>, tape: &mut VTape, x: &VInt, y: &VInt) -> Result<VInt> {
    let zero = cx.konst(0);
    let len = x.len().max(y.len());
    let mut carry = zero.clone();
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..len {
        let xi = if i < x.len() {
            x[i].clone()
        } else {
            zero.clone()
        };
        let yi = if i < y.len() {
            y[i].clone()
        } else {
            zero.clone()
        };
        let (s, c) = full_adder(cx, tape, &xi, &yi, &carry).await?;
        out.push(s);
        carry = c;
    }
    out.push(carry);
    Ok(out)
}

async fn sum_tree(cx: &Ctx<'_>, tape: &mut VTape, values: &[VInt]) -> Result<VInt> {
    if values.is_empty() {
        bail!("sum_tree: empty input");
    }
    let mut layer: Vec<VInt> = values.to_vec();
    while layer.len() > 1 {
        let mut next: Vec<VInt> = Vec::with_capacity(layer.len().div_ceil(2));
        let mut i = 0;
        while i < layer.len() {
            if i + 1 < layer.len() {
                next.push(add_bits(cx, tape, &layer[i], &layer[i + 1]).await?);
                i += 2;
            } else {
                next.push(layer[i].clone());
                i += 1;
            }
        }
        layer = next;
    }
    Ok(layer.into_iter().next().unwrap())
}

async fn full_subtractor(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    x: &VBit,
    y: &VBit,
    bin: &VBit,
) -> Result<(VBit, VBit)> {
    let yb = vxor(y, bin)?;
    let diff = vxor(x, &yb)?;
    let notx = vnot(x);
    let (t1, t2) = vand2(cx, tape, &notx, &yb, y, bin).await?;
    Ok((diff, vxor(&t1, &t2)?))
}

async fn sub_borrow(cx: &Ctx<'_>, tape: &mut VTape, x: &VInt, y: &VInt) -> Result<(VInt, VBit)> {
    let zero = cx.konst(0);
    let len = x.len().max(y.len());
    let mut borrow = zero.clone();
    let mut diff = Vec::with_capacity(len);
    for i in 0..len {
        let xi = if i < x.len() {
            x[i].clone()
        } else {
            zero.clone()
        };
        let yi = if i < y.len() {
            y[i].clone()
        } else {
            zero.clone()
        };
        let (d, b) = full_subtractor(cx, tape, &xi, &yi, &borrow).await?;
        diff.push(d);
        borrow = b;
    }
    Ok((diff, borrow))
}

async fn sub_bits(cx: &Ctx<'_>, tape: &mut VTape, x: &VInt, y: &VInt) -> Result<VInt> {
    Ok(sub_borrow(cx, tape, x, y).await?.0)
}

async fn less_than_shared(cx: &Ctx<'_>, tape: &mut VTape, x: &VInt, y: &VInt) -> Result<VBit> {
    Ok(sub_borrow(cx, tape, x, y).await?.1)
}

async fn mul_const(cx: &Ctx<'_>, tape: &mut VTape, q: &VInt, kc: u64) -> Result<VInt> {
    let zero = cx.konst(0);
    ensure!(
        q.len() <= 64,
        "mul_const: multiplicand width {} > 64",
        q.len()
    );
    let mut terms: Vec<VInt> = Vec::new();
    for (i, qbit) in q.iter().enumerate() {
        let ki = (kc as u128) << i; // i < 64, so no bits of a u64 constant are lost
        if ki == 0 {
            continue;
        }
        let width = 128 - ki.leading_zeros() as usize;
        let term: VInt = (0..width)
            .map(|j| {
                if (ki >> j) & 1 == 1 {
                    qbit.clone()
                } else {
                    zero.clone()
                }
            })
            .collect();
        terms.push(term);
    }
    if terms.is_empty() {
        return Ok(vec![zero]);
    }
    sum_tree(cx, tape, &terms).await
}

/// Lane-vector `bit_gt(v, bound)` at the scalar tape position: lane j uses
/// `tri[j][tape.triple .. tape.triple + 3l]`; advances the triple index by 3l.
async fn vbit_gt(cx: &Ctx<'_>, tape: &mut VTape, v: &VInt, bound: u64) -> Result<VBit> {
    let l = v.len();
    ensure!((1..=64).contains(&l), "bit_gt: width {l} outside 1..=64");
    if l < 64 {
        ensure!(
            bound >> l == 0,
            "bit_gt: public bound {bound} does not fit in {l} bits"
        );
    }
    let need = l
        .checked_mul(3)
        .ok_or_else(|| anyhow!("bit_gt: triple count overflow"))?;
    let party = match cx.party {
        None => {
            tape.advance(need as u64, need, need)?;
            return Ok(cx.konst(0));
        }
        Some(p) => p,
    };
    let lanes: Vec<Vec<BitShare>> = (0..cx.k)
        .map(|j| v.iter().map(|b| b[j]).collect())
        .collect();
    let end = tape
        .triple
        .checked_add(need)
        .ok_or_else(|| anyhow!("bit_gt: triple index overflow"))?;
    let slices: Vec<&[TripleShare]> = cx
        .tri
        .iter()
        .map(|t| {
            t.get(tape.triple..end)
                .ok_or_else(|| anyhow!("bit_gt: triple pool exhausted"))
        })
        .collect::<Result<_>>()?;
    let bounds = vec![bound; cx.k];
    let out = bit_gt_batch(party, tape.round, &lanes, &bounds, &slices, cx.threshold).await?;
    tape.advance(need as u64, need, need)?;
    Ok(out)
}

async fn geq_const(cx: &Ctx<'_>, tape: &mut VTape, v: &VInt, c: u64) -> Result<VBit> {
    if c == 0 {
        return Ok(cx.konst(1));
    }
    vbit_gt(cx, tape, v, c - 1).await
}

async fn floor_div_small(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    v: &VInt,
    alpha: u64,
    q_max: u64,
) -> Result<VInt> {
    if q_max <= 1 {
        return Ok(vec![cx.konst(0)]);
    }
    let mut indicators: Vec<VInt> = Vec::with_capacity((q_max - 1) as usize);
    for j in 1..q_max {
        let c = j
            .checked_mul(alpha)
            .ok_or_else(|| anyhow!("floor_div_small: j*alpha overflows"))?;
        let ind = geq_const(cx, tape, v, c).await?;
        indicators.push(vec![ind]);
    }
    sum_tree(cx, tape, &indicators).await
}

async fn mod_const_small(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    v: &VInt,
    alpha: u64,
    q_max: u64,
) -> Result<VInt> {
    let q = floor_div_small(cx, tape, v, alpha, q_max).await?;
    let qa = mul_const(cx, tape, &q, alpha).await?;
    sub_bits(cx, tape, v, &qa).await
}

fn wbits(v: u64) -> Result<usize> {
    ensure!(v < (1u64 << 62), "wbits: public value {v} too large");
    let mut w = 1usize;
    while (1u64 << w) <= v {
        w += 1;
    }
    Ok(w)
}

/// Per-lane public integers as constant shares (local; no rounds, no triples).
fn share_public_lanes(cx: &Ctx<'_>, vals: &[u64], width: usize) -> VInt {
    (0..width)
        .map(|i| {
            vals.iter()
                .map(|v| BitShare {
                    x: cx.me,
                    value: if i < 64 { ((v >> i) & 1) as u8 } else { 0 },
                })
                .collect()
        })
        .collect()
}

/// Transpose this party's per-coordinate inputs `[lane][member][bit]` to `[member][bit][lane]`.
fn to_lanes(per_coord: &[Vec<Vec<BitShare>>]) -> Result<Vec<VInt>> {
    let k = per_coord.len();
    let members = per_coord[0].len();
    let mut out = Vec::with_capacity(members);
    for h in 0..members {
        let w = per_coord[0][h].len();
        ensure!(
            per_coord.iter().all(|c| c[h].len() == w),
            "cef batch: lanes disagree on the width of dealer {h}"
        );
        out.push(
            (0..w)
                .map(|i| (0..k).map(|j| per_coord[j][h][i]).collect())
                .collect(),
        );
    }
    Ok(out)
}

fn from_lanes(v: &VInt, k: usize) -> Vec<Vec<BitShare>> {
    (0..k).map(|j| v.iter().map(|b| b[j]).collect()).collect()
}

/// The circuit of `net_cef::cef_combine_coord`, lane-vectorised. Runs dry when `cx.party` is None.
#[allow(clippy::too_many_arguments)]
async fn cef_body(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    rho: &[VInt],
    w1h: &[VInt],
    b_public: &[u64],
    b_width: usize,
    alpha: u64,
    q: u64,
    gamma2: u64,
    cc: u64,
    m: u64,
) -> Result<(VInt, VInt)> {
    let k = cx.k;
    let s_rho = sum_tree(cx, tape, rho).await?;
    let b_shared = share_public_lanes(cx, b_public, b_width);
    let s_r = sub_bits(cx, tape, &b_shared, &s_rho).await?;

    let s_h = sum_tree(cx, tape, w1h).await?;
    let s_h_alpha = mul_const(cx, tape, &s_h, alpha).await?;
    let w_int = add_bits(cx, tape, &s_h_alpha, &s_r).await?;
    let kq = floor_div_small(cx, tape, &w_int, q, cc + 1).await?;

    let kappa_rho = floor_div_small(cx, tape, &s_rho, alpha, cc + 1).await?;

    let alpha_pub = share_public_lanes(cx, &vec![alpha; k], b_width);
    let b_plus = add_bits(cx, tape, &b_shared, &alpha_pub).await?;
    let b_minus_k = sub_bits(cx, tape, &b_plus, &kq).await?;
    let floor_bmk = floor_div_small(cx, tape, &b_minus_k, alpha, 2 * cc + 3).await?;
    let fa = mul_const(cx, tape, &floor_bmk, alpha).await?;
    let bmk_mod = sub_bits(cx, tape, &b_minus_k, &fa).await?;
    let ka = mul_const(cx, tape, &kappa_rho, alpha).await?;
    let s_rho_mod = sub_bits(cx, tape, &s_rho, &ka).await?;

    let borrow_b = less_than_shared(cx, tape, &bmk_mod, &s_rho_mod).await?;

    let s_r_plus = add_bits(cx, tape, &s_r, &alpha_pub).await?;
    let s_r_star = sub_bits(cx, tape, &s_r_plus, &kq).await?;
    let x = mod_const_small(cx, tape, &s_r_star, alpha, cc + 2).await?;
    let delta = vbit_gt(cx, tape, &x, gamma2).await?;

    let m_minus_1 = share_public_lanes(cx, &vec![m - 1; k], wbits(m)?);
    let mut acc = add_bits(cx, tape, &s_h, &floor_bmk).await?;
    acc = add_bits(cx, tape, &acc, &vec![delta]).await?;
    acc = add_bits(cx, tape, &acc, &m_minus_1).await?;
    acc = sub_bits(cx, tape, &acc, &kappa_rho).await?;
    acc = sub_bits(cx, tape, &acc, &vec![borrow_b]).await?;
    let w1 = mod_const_small(cx, tape, &acc, m, 2 * cc + 4).await?;
    Ok((w1, x))
}

/// Shape-only requirements of the lane-batched CEF for the given public shape: the triples
/// needed per lane, the round tags and the vector calls (one dry run of the circuit code).
#[allow(clippy::too_many_arguments)]
pub async fn cef_batch_requirements(
    rho_widths: &[usize],
    w1h_widths: &[usize],
    b_width: usize,
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
) -> Result<VTape> {
    let (cc, m) = check_params(alpha, q, committee)?;
    let me = 1u8;
    let none: [&[TripleShare]; 1] = [&[]];
    let cx = Ctx {
        party: None,
        tri: &none,
        threshold: 0,
        k: 1,
        me,
    };
    let rho: Vec<VInt> = rho_widths
        .iter()
        .map(|&w| vec![vec![BitShare { x: me, value: 0 }]; w])
        .collect();
    let w1h: Vec<VInt> = w1h_widths
        .iter()
        .map(|&w| vec![vec![BitShare { x: me, value: 0 }]; w])
        .collect();
    let mut tape = VTape::new(0);
    cef_body(
        &cx,
        &mut tape,
        &rho,
        &w1h,
        &[0],
        b_width,
        alpha,
        q,
        gamma2,
        cc,
        m,
    )
    .await?;
    Ok(tape)
}

fn check_params(alpha: u64, q: u64, committee: usize) -> Result<(u64, u64)> {
    if alpha == 0 || q == 0 || committee < 1 {
        bail!("cef_combine_coord: require alpha>0, q>0, committee>=1");
    }
    let m = (q - 1) / alpha;
    let cc = committee as u64;
    let b_max = 2u128 * cc as u128 * (alpha - 1) as u128;
    if cc >= alpha || m < cc + 1 || b_max >= q as u128 {
        bail!("cef_combine_coord: public params out of supported range (need |C|<α, m≥|C|+1, 2|C|(α−1)<q)");
    }
    Ok((cc, m))
}

/// The networked CEF combine for k coordinates at once. `rho_bits[j][h]` / `w1h_bits[j][h]` are
/// THIS party's shares for coordinate j and committee member h; `b_public[j] = B_j`; `tri[j]` is
/// the triple slice coordinate j would use in the scalar call. Returns, per coordinate, this
/// party's shares of `[w1]` and `[x]`, plus the tape. See the module public-domain contract.
#[allow(clippy::too_many_arguments)]
pub async fn cef_combine_coords_batch(
    party: &Party,
    round_base: u64,
    rho_bits: &[Vec<Vec<BitShare>>],
    w1h_bits: &[Vec<Vec<BitShare>>],
    b_public: &[u64],
    alpha: u64,
    q: u64,
    gamma2: u64,
    committee: usize,
    tri: &[&[TripleShare]],
    threshold: usize,
) -> Result<(Vec<(Vec<BitShare>, Vec<BitShare>)>, VTape)> {
    let k = b_public.len();
    ensure!(
        rho_bits.len() == k && w1h_bits.len() == k && tri.len() == k,
        "cef batch: {} B values, {} rho lanes, {} w1h lanes, {} triple slices",
        k,
        rho_bits.len(),
        w1h_bits.len(),
        tri.len()
    );
    if k == 0 {
        return Ok((Vec::new(), VTape::new(round_base)));
    }
    let (cc, m) = check_params(alpha, q, committee)?;
    let me = u8::try_from(party.my_id())
        .map_err(|_| anyhow!("cef batch: own id is not a GF(2^8) point"))?;
    ensure!(me != 0, "cef batch: own id 0 is not an evaluation point");
    // Dealer counts, per-dealer widths, raw input points (before any XOR/NOT).
    for j in 0..k {
        ensure!(
            rho_bits[j].len() == committee && w1h_bits[j].len() == committee,
            "cef batch: lane {j} has {} / {} dealer inputs, committee is {committee}",
            rho_bits[j].len(),
            w1h_bits[j].len()
        );
        for v in rho_bits[j].iter().chain(w1h_bits[j].iter()) {
            ensure!(
                v.iter().all(|b| b.x == me),
                "cef batch: lane {j}: an input bit does not carry this party's point"
            );
        }
    }
    let rho = to_lanes(rho_bits)?;
    let w1h = to_lanes(w1h_bits)?;
    // Disjoint original triple slices (unique logical triple use), before any cloning.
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
            "cef batch: triple slices of two lanes overlap"
        );
    }
    // Common public B width.
    let two_cc_alpha = 2u64
        .checked_mul(cc)
        .and_then(|v| v.checked_mul(alpha))
        .ok_or_else(|| anyhow!("cef batch: 2|C|alpha overflows"))?;
    let b_width = wbits(b_public[0].max(two_cc_alpha))? + 1;
    for (j, &b) in b_public.iter().enumerate() {
        ensure!(
            wbits(b.max(two_cc_alpha))? + 1 == b_width,
            "cef batch: lane {j} has a different public B width; use the scalar path"
        );
    }
    // Required triples and rounds from a dry run of the same circuit code.
    let rho_w: Vec<usize> = rho.iter().map(|v| v.len()).collect();
    let w1h_w: Vec<usize> = w1h.iter().map(|v| v.len()).collect();
    let need = cef_batch_requirements(&rho_w, &w1h_w, b_width, alpha, q, gamma2, committee).await?;
    round_base
        .checked_add(need.rounds_used())
        .ok_or_else(|| anyhow!("cef batch: round range overflows"))?;
    for (j, t) in tri.iter().enumerate() {
        ensure!(
            t.len() >= need.triples_used(),
            "cef batch: lane {j} has {} triples, needs {}",
            t.len(),
            need.triples_used()
        );
        ensure!(
            t[..need.triples_used()]
                .iter()
                .all(|x| x.a.x == me && x.b.x == me && x.c.x == me),
            "cef batch: lane {j}: a triple does not carry this party's point"
        );
    }
    let cx = Ctx {
        party: Some(party),
        tri,
        threshold,
        k,
        me,
    };
    let mut tape = VTape::new(round_base);
    let (w1, x) = cef_body(
        &cx, &mut tape, &rho, &w1h, b_public, b_width, alpha, q, gamma2, cc, m,
    )
    .await?;
    ensure!(
        tape.triples_used() == need.triples_used() && tape.rounds_used() == need.rounds_used(),
        "cef batch: dry-run shape disagrees with the run"
    );
    let w1l = from_lanes(&w1, k);
    let xl = from_lanes(&x, k);
    Ok((w1l.into_iter().zip(xl).collect(), tape))
}

// ───────────── Lane-batched BCC_F (used by the e2e harness) ─────────────

/// Lane-vector ANDs of independent pairs at consecutive triple indices, in ONE call.
async fn vand_many(cx: &Ctx<'_>, tape: &mut VTape, pairs: &[(VBit, VBit)]) -> Result<Vec<VBit>> {
    let k = cx.k;
    let n = pairs.len();
    ensure!(n >= 1, "vand_many: no pairs");
    let party = cx
        .party
        .ok_or_else(|| anyhow!("vand_many: no dry run here"))?;
    let mut xs = Vec::with_capacity(n * k);
    let mut ys = Vec::with_capacity(n * k);
    let mut ts = Vec::with_capacity(n * k);
    for (g, (a, b)) in pairs.iter().enumerate() {
        ensure!(
            a.len() == k && b.len() == k,
            "vand_many: lane count mismatch"
        );
        xs.extend_from_slice(a);
        ys.extend_from_slice(b);
        ts.extend(cx.lane_triples(tape.triple + g)?);
    }
    let z = authenticated_and_batch(party, tape.round, &xs, &ys, &ts, cx.threshold).await?;
    tape.advance(1, n, 1)?;
    Ok((0..n).map(|g| z[g * k..(g + 1) * k].to_vec()).collect())
}

/// Lane-vector AND tree with the scalar pairing order; each layer is one call.
async fn vand_tree(cx: &Ctx<'_>, tape: &mut VTape, bits: &[VBit]) -> Result<VBit> {
    ensure!(!bits.is_empty(), "and_tree: empty input");
    let mut layer = bits.to_vec();
    while layer.len() > 1 {
        let pairs: Vec<(VBit, VBit)> = layer
            .chunks(2)
            .filter(|c| c.len() == 2)
            .map(|c| (c[0].clone(), c[1].clone()))
            .collect();
        let odd = if layer.len() % 2 == 1 {
            Some(layer[layer.len() - 1].clone())
        } else {
            None
        };
        let mut next = vand_many(cx, tape, &pairs).await?;
        if let Some(o) = odd {
            next.push(o);
        }
        layer = next;
    }
    Ok(layer.into_iter().next().unwrap())
}

/// Lane-batched per-coordinate `BCC_F` pass bits (mechanical port of `talus_mpc::legacy_cef::bcc::coord_pass_f`
/// on the networked primitives): `lo = [x < γ2−β]`, `hi = [x > γ2+β]` (two `bit_gt`s, in that order),
/// `pass_c = lo ⊕ hi`, `fix = [x = γ2+β+1] ∧ [w1 = 0]` (AND tree over the bits), result
/// `pass_c ⊕ (pass_c ∧ fix)`. Lane j uses `tri[j]` from index 0. Nothing is opened.
#[allow(clippy::too_many_arguments)] // the step's inputs, one argument each
pub async fn bcc_f_lanes_batch(
    party: &Party,
    round_base: u64,
    x: &[Vec<BitShare>],
    w1: &[Vec<BitShare>],
    gamma2: u64,
    beta: u64,
    tri: &[&[TripleShare]],
    threshold: usize,
) -> Result<(Vec<BitShare>, VTape)> {
    let k = x.len();
    ensure!(
        w1.len() == k && tri.len() == k && k >= 1,
        "bcc batch: shape mismatch"
    );
    let me = u8::try_from(party.my_id()).map_err(|_| anyhow!("bcc batch: own id"))?;
    let lx = x[0].len();
    let lw = w1[0].len();
    ensure!(
        x.iter().all(|v| v.len() == lx) && w1.iter().all(|v| v.len() == lw),
        "bcc batch: lanes disagree on widths"
    );
    ensure!(gamma2 > beta, "bcc batch: gamma2 <= beta");
    let cx = Ctx {
        party: Some(party),
        tri,
        threshold,
        k,
        me,
    };
    let mut tape = VTape::new(round_base);
    let xv: VInt = (0..lx).map(|i| (0..k).map(|j| x[j][i]).collect()).collect();
    let wv: VInt = (0..lw)
        .map(|i| (0..k).map(|j| w1[j][i]).collect())
        .collect();
    let lo = vnot(&geq_const(&cx, &mut tape, &xv, gamma2 - beta).await?);
    let hi = geq_const(&cx, &mut tape, &xv, gamma2 + beta + 1).await?;
    let pass_c = vxor(&lo, &hi)?;
    let c = gamma2 + beta + 1;
    if lx < 64 && (c >> lx) != 0 {
        return Ok((pass_c, tape));
    }
    let mut bits: Vec<VBit> = Vec::with_capacity(lx + lw);
    for (i, b) in xv.iter().enumerate() {
        let ci = if i < 64 { ((c >> i) & 1) as u8 } else { 0 };
        bits.push(if ci == 1 { b.clone() } else { vnot(b) });
    }
    for b in &wv {
        bits.push(vnot(b));
    }
    let fix = vand_tree(&cx, &mut tape, &bits).await?;
    let both = vand_many(&cx, &mut tape, &[(pass_c.clone(), fix)])
        .await?
        .remove(0);
    Ok((vxor(&pass_c, &both)?, tape))
}

/// Aggregate AND tree over coordinate pass bits (scalar pairing order, one call per layer),
/// with its own triple slice; returns this party's share of the accept bit and the calls used.
pub async fn bcc_aggregate_batch(
    party: &Party,
    round_base: u64,
    passes: &[BitShare],
    tree_tri: &[TripleShare],
    threshold: usize,
) -> Result<(BitShare, usize, usize)> {
    ensure!(!passes.is_empty(), "aggregate: empty");
    let mut layer = passes.to_vec();
    let (mut ti, mut r, mut calls) = (0usize, round_base, 0usize);
    while layer.len() > 1 {
        let npairs = layer.len() / 2;
        let xs: Vec<BitShare> = (0..npairs).map(|g| layer[2 * g]).collect();
        let ys: Vec<BitShare> = (0..npairs).map(|g| layer[2 * g + 1]).collect();
        let ts = tree_tri
            .get(ti..ti + npairs)
            .ok_or_else(|| anyhow!("aggregate: tree pool exhausted"))?;
        let mut next = authenticated_and_batch(party, r, &xs, &ys, ts, threshold).await?;
        if layer.len() % 2 == 1 {
            next.push(layer[layer.len() - 1]);
        }
        ti += npairs;
        r += 1;
        calls += 1;
        layer = next;
    }
    Ok((layer[0], ti, calls))
}

// ===================== Full-field masked conversion (used by the e2e harness) =====================
// Full-field masked conversion, dry-run shape only: open B' = (W + R) mod q, then on Boolean
// shares W = (B' - R) mod q and FIPS HighBits / residue. Built from the SAME private gadgets as
// `cef_body` above (sub_borrow, sub_bits, add_bits, mul_const, geq_const, vbit_gt), so the
// triple / round / call counts are matched to the CEF dry run. The library sign path does not
// call this section; the counts are measured, not certified costs.

/// Matched dry-run counts of one circuit.
#[derive(Debug, Clone)]
pub struct CircuitCounts {
    pub triples: usize,
    pub rounds: u64,
    pub calls: usize,
    pub w1_width: usize,
    pub x_width: usize,
}

fn check_word_params(q: u64, alpha: u64, gamma2: u64) -> Result<()> {
    ensure!(
        q == (1u64 << 23) - 8191
            && alpha == 512 * 1023
            && 2 * gamma2 == alpha
            && (q - 1) / alpha == 16,
        "conversion: only q = 2^23 - 8191 with alpha = 512*1023 (ML-DSA-65/87)"
    );
    Ok(())
}

/// `(a - r) mod q` for a, r in [0, q) given as 23-bit words: 23-bit subtraction, then subtract
/// 8191 when it borrowed (q = 2^23 - 8191; under a borrow the 23-bit difference is >= 8192).
async fn sub_mod_q(cx: &Ctx<'_>, tape: &mut VTape, a: &VInt, r: &VInt) -> Result<VInt> {
    ensure!(
        a.len() == 23 && r.len() == 23,
        "conversion: operands must be 23-bit words"
    );
    let (d, borrow) = sub_borrow(cx, tape, a, r).await?;
    let corr = mul_const(cx, tape, &vec![borrow], 8191).await?; // 13 copies of the borrow, no AND
    let w = sub_bits(cx, tape, &d, &corr).await?;
    Ok(w[..23].to_vec())
}

/// FIPS HighBits and residue of W in [0, q) for alpha = 512*1023:
/// W = 512 t + s, t = 1024 u + v; floor(W/alpha) = u + e with e = [u + v >= 1023];
/// t mod 1023 = u + v - 1023 e; x = W mod alpha = 512 (t mod 1023) + s;
/// HighBits = (u + e + [x > gamma2]) mod 16 (the FIPS r - r0 = q - 1 case is the mod 16).
async fn decompose_bits(
    cx: &Ctx<'_>,
    tape: &mut VTape,
    w: &VInt,
    gamma2: u64,
) -> Result<(VInt, VInt)> {
    ensure!(w.len() == 23, "conversion: W must be a 23-bit word");
    let s = w[..9].to_vec();
    let v = w[9..19].to_vec();
    let u = w[19..23].to_vec();
    let uv = add_bits(cx, tape, &u, &v).await?; // 11 bits, value <= 1038
    let e = geq_const(cx, tape, &uv, 1023).await?;
    let qt = add_bits(cx, tape, &u, &vec![e.clone()]).await?; // 5 bits, value <= 16
    let ce = mul_const(cx, tape, &vec![e], 1023).await?; // 10 copies of e, no AND
    let rho = sub_bits(cx, tape, &uv, &ce).await?; // value < 1023
    let mut x = s;
    x.extend_from_slice(&rho[..10]);
    let delta = vbit_gt(cx, tape, &x, gamma2).await?;
    let hb = add_bits(cx, tape, &qt, &vec![delta]).await?;
    Ok((hb[..4].to_vec(), x))
}

/// Dry run of the conversion with `masks` linked Boolean mask words (1 = one jointly generated
/// full-field word; |C| = per-dealer masks subtracted one after another, each reduced mod q).
/// Canonical masks (< q) are a PREMISE here; their range checks are counted separately.
pub async fn conversion_requirements(
    masks: usize,
    q: u64,
    alpha: u64,
    gamma2: u64,
) -> Result<CircuitCounts> {
    check_word_params(q, alpha, gamma2)?;
    ensure!(masks >= 1, "conversion: at least one mask");
    let me = 1u8;
    let none: [&[TripleShare]; 1] = [&[]];
    let cx = Ctx {
        party: None,
        tri: &none,
        threshold: 0,
        k: 1,
        me,
    };
    let mut tape = VTape::new(0);
    let mut cur = share_public_lanes(&cx, &[0], 23); // public B'
    for _ in 0..masks {
        let r: VInt = vec![vec![BitShare { x: me, value: 0 }]; 23];
        cur = sub_mod_q(&cx, &mut tape, &cur, &r).await?;
    }
    let (w1, x) = decompose_bits(&cx, &mut tape, &cur, gamma2).await?;
    Ok(CircuitCounts {
        triples: tape.triples_used(),
        rounds: tape.rounds_used(),
        calls: tape.vector_calls(),
        w1_width: w1.len(),
        x_width: x.len(),
    })
}

/// Dry run of the existing CEF body (shared-quotient form) (same call as `cef_batch_requirements`), also
/// returning the widths of its outputs (w1, x), which fix the cost of BCC_F downstream.
pub async fn cef_counts(
    committee: usize,
    alpha: u64,
    q: u64,
    gamma2: u64,
) -> Result<CircuitCounts> {
    let (cc, m) = check_params(alpha, q, committee)?;
    let me = 1u8;
    let none: [&[TripleShare]; 1] = [&[]];
    let cx = Ctx {
        party: None,
        tri: &none,
        threshold: 0,
        k: 1,
        me,
    };
    let rho: Vec<VInt> = (0..committee)
        .map(|_| vec![vec![BitShare { x: me, value: 0 }]; wbits(alpha - 1).unwrap()])
        .collect();
    let w1h: Vec<VInt> = (0..committee)
        .map(|_| vec![vec![BitShare { x: me, value: 0 }]; wbits(m).unwrap()])
        .collect();
    let b_width = wbits(2 * cc * alpha)? + 1;
    let mut tape = VTape::new(0);
    let (w1, x) = cef_body(
        &cx,
        &mut tape,
        &rho,
        &w1h,
        &[0],
        b_width,
        alpha,
        q,
        gamma2,
        cc,
        m,
    )
    .await?;
    Ok(CircuitCounts {
        triples: tape.triples_used(),
        rounds: tape.rounds_used(),
        calls: tape.vector_calls(),
        w1_width: w1.len(),
        x_width: x.len(),
    })
}

/// Shape of one `bcc_f_lanes_batch` lane (same gadget order, counted without a party):
/// two bit_gt of width lx (3 lx triples and rounds each), then, if gamma2+beta+1 fits in lx bits,
/// an AND tree over lx + lw bits (one call per layer) and one final AND.
pub fn clearance_counts(lx: usize, lw: usize, gamma2: u64, beta: u64) -> (usize, u64, usize) {
    let mut t = 6 * lx;
    let mut r = 6 * lx as u64;
    let mut c = 6 * lx;
    let cst = gamma2 + beta + 1;
    if lx < 64 && (cst >> lx) != 0 {
        return (t, r, c);
    }
    let mut layer = lx + lw;
    while layer > 1 {
        t += layer / 2;
        r += 1;
        c += 1;
        layer = layer / 2 + layer % 2;
    }
    (t + 1, r + 1, c + 1)
}

/// bit_gt range check of one 23-bit mask word against q - 1 (as in rho_mask/F_Rand rejection).
pub fn range_check_counts(width: usize) -> (usize, u64) {
    (3 * width, 3 * width as u64)
}
/// TEST-ONLY: the full-field conversion on the mesh, lane-batched, from `masks` dealt Boolean
/// 23-bit words per lane (`r_bits[lane][dealer][bit]`, canonical < q is a PREMISE checked by the
/// caller's range check) and the public opened B' per lane. Same circuit code as
/// `conversion_requirements` (the dry run fixes the triple count); returns (w1 4 bits, x 19 bits).
#[allow(clippy::too_many_arguments)]
pub async fn convert_batch(
    party: &Party,
    round_base: u64,
    r_bits: &[Vec<Vec<BitShare>>],
    b_public: &[u64],
    q: u64,
    alpha: u64,
    gamma2: u64,
    tri: &[&[TripleShare]],
    threshold: usize,
) -> Result<(Vec<(Vec<BitShare>, Vec<BitShare>)>, VTape)> {
    check_word_params(q, alpha, gamma2)?;
    let k = b_public.len();
    ensure!(
        k >= 1 && r_bits.len() == k && tri.len() == k,
        "convert_batch: shape mismatch"
    );
    let masks = r_bits[0].len();
    ensure!(masks >= 1, "convert_batch: no masks");
    let me = u8::try_from(party.my_id()).map_err(|_| anyhow!("convert_batch: own id"))?;
    for (j, lane) in r_bits.iter().enumerate() {
        ensure!(lane.len() == masks, "convert_batch: lane {j} mask count");
        for w in lane {
            ensure!(
                w.len() == 23 && w.iter().all(|b| b.x == me),
                "convert_batch: lane {j}: mask word width or point"
            );
        }
    }
    ensure!(
        b_public.iter().all(|&b| b < q),
        "convert_batch: public B' must be < q"
    );
    let need = conversion_requirements(masks, q, alpha, gamma2).await?;
    for (j, t) in tri.iter().enumerate() {
        ensure!(
            t.len() >= need.triples,
            "convert_batch: lane {j} has {} triples, needs {}",
            t.len(),
            need.triples
        );
        ensure!(
            t[..need.triples]
                .iter()
                .all(|x| x.a.x == me && x.b.x == me && x.c.x == me),
            "convert_batch: lane {j}: triple point"
        );
    }
    let rl = to_lanes(r_bits)?;
    let cx = Ctx {
        party: Some(party),
        tri,
        threshold,
        k,
        me,
    };
    let mut tape = VTape::new(round_base);
    let mut cur = share_public_lanes(&cx, b_public, 23);
    for r in &rl {
        cur = sub_mod_q(&cx, &mut tape, &cur, r).await?;
    }
    let (w1, x) = decompose_bits(&cx, &mut tape, &cur, gamma2).await?;
    ensure!(
        tape.triples_used() == need.triples && tape.rounds_used() == need.rounds,
        "convert_batch: dry-run shape disagrees with the run"
    );
    let w1l = from_lanes(&w1, k);
    let xl = from_lanes(&x, k);
    Ok((w1l.into_iter().zip(xl).collect(), tape))
}
/// TEST-ONLY: lane-batched sigma = (beta - R) mod q on Boolean shares (same 23-bit gadget as the
/// conversion) and the flag \[sigma > bound\], for the masked nonce input check. 161 triples per lane.
#[allow(clippy::too_many_arguments)]
pub async fn sigma_flags(
    party: &Party,
    round_base: u64,
    r_bits: &[Vec<BitShare>],
    beta_pub: &[u64],
    q: u64,
    bound: u64,
    tri: &[&[TripleShare]],
    threshold: usize,
) -> Result<(Vec<BitShare>, VTape)> {
    let k = beta_pub.len();
    ensure!(
        k >= 1 && r_bits.len() == k && tri.len() == k,
        "sigma_flags: shape mismatch"
    );
    ensure!(
        q == (1u64 << 23) - 8191 && bound < q,
        "sigma_flags: parameters"
    );
    let me = u8::try_from(party.my_id()).map_err(|_| anyhow!("sigma_flags: own id"))?;
    for (j, w) in r_bits.iter().enumerate() {
        ensure!(
            w.len() == 23 && w.iter().all(|b| b.x == me),
            "sigma_flags: lane {j}: mask width or point"
        );
    }
    ensure!(
        beta_pub.iter().all(|&b| b < q),
        "sigma_flags: opened value must be < q"
    );
    let need = 92 + 69;
    for (j, t) in tri.iter().enumerate() {
        ensure!(
            t.len() >= need
                && t[..need]
                    .iter()
                    .all(|x| x.a.x == me && x.b.x == me && x.c.x == me),
            "sigma_flags: lane {j}: triples"
        );
    }
    let rl: VInt = (0..23)
        .map(|i| (0..k).map(|j| r_bits[j][i]).collect())
        .collect();
    let cx = Ctx {
        party: Some(party),
        tri,
        threshold,
        k,
        me,
    };
    let mut tape = VTape::new(round_base);
    let bp = share_public_lanes(&cx, beta_pub, 23);
    let sigma = sub_mod_q(&cx, &mut tape, &bp, &rl).await?;
    let flag = vbit_gt(&cx, &mut tape, &sigma, bound).await?;
    ensure!(
        tape.triples_used() == need,
        "sigma_flags: triple count {} != {need}",
        tape.triples_used()
    );
    Ok((flag, tape))
}
// =================== end of the full-field conversion section ===================

/// The name under which the frozen paper harness (`e2e_v651_tags`, `e2e_v651_latency`) imports
/// [`convert_batch`]; kept so that the frozen files stay byte-identical.
pub use convert_batch as v503_convert_batch;
/// The name under which the frozen paper harness imports [`sigma_flags`]; kept so that the
/// frozen files stay byte-identical.
pub use sigma_flags as v505_sigma_flags;
#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_add::{share_ints_for_test, ShareInt, Tape};
    use crate::net_and::deal_triples;
    use crate::net_cef::cef_combine_coord;
    use crate::net_mesh::connect_local_mesh;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use talus_mpc::boolean::bopen;

    const N: usize = 5;
    const T: usize = 3;
    // ML-DSA-65 constants.
    const GAMMA2: u64 = 261_888;
    const ALPHA: u64 = 2 * GAMMA2;
    const Q: u64 = 8_380_417;

    fn wb(v: u64) -> usize {
        wbits(v).unwrap()
    }

    struct Fix {
        rho: Vec<Vec<ShareInt>>, // [party][dealer]
        w1h: Vec<Vec<ShareInt>>,
        b: u64,
        w1: u64,
        x: u64,
    }

    /// Coordinate fixtures: wrap, sum = q-1, B = 0 with k = 4 (negative B-k), sum = 0, random.
    fn fixture(c: usize, seed: u64) -> Fix {
        let m = (Q - 1) / ALPHA;
        let mut rng = ChaCha20Rng::seed_from_u64(seed ^ ((c as u64) << 16));
        let what: Vec<u64> = match c % 5 {
            0 => (0..N).map(|h| (Q / 2) + (h as u64) * 700_003).collect(),
            1 | 3 => {
                let mut v: Vec<u64> = (0..N - 1).map(|_| rng.gen_range(0..Q)).collect();
                let s: u128 = v.iter().map(|&x| x as u128).sum();
                let target = if c % 5 == 1 { Q - 1 } else { 0 } as u128;
                v.push(((target + Q as u128 * N as u128 - s % Q as u128) % Q as u128) as u64);
                v
            }
            2 => vec![ALPHA * (m - 1); N],
            _ => (0..N).map(|_| rng.gen_range(0..Q)).collect(),
        };
        let rho: Vec<u64> = if c % 5 == 2 {
            vec![0; N]
        } else {
            (0..N).map(|_| rng.gen_range(0..ALPHA)).collect()
        };
        let w1h: Vec<u64> = what.iter().map(|&v| v / ALPHA).collect();
        let b: u64 = what.iter().zip(&rho).map(|(&v, &r)| v % ALPHA + r).sum();
        let r = (what.iter().map(|&v| v as u128).sum::<u128>() % Q as u128) as u64;
        let w1 = talus_core::mldsa::decompose(r as u32, GAMMA2 as u32).0 as u64;
        Fix {
            rho: share_ints_for_test(&rho, wb(ALPHA - 1), T, N, &mut rng),
            w1h: share_ints_for_test(&w1h, wb(m), T, N, &mut rng),
            b,
            w1,
            x: r % ALPHA,
        }
    }

    fn certs(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("talus_net_cef_batch_{tag}_{}", std::process::id()))
    }

    /// Byte-identical w1/x shares vs the scalar CEF, FIPS HighBits and residue, and the exact
    /// Count of 4,428 ANDs per coordinate (ML-DSA-65, |C| = 5).
    #[tokio::test]
    #[allow(clippy::needless_range_loop)] // the index is the party number
    async fn cef_batch_equals_scalar_and_counts() {
        let k = 5usize;
        let fx: Vec<Fix> = (0..k).map(|c| fixture(c, 0xCEF5)).collect();
        let mut rng = ChaCha20Rng::seed_from_u64(0x7A1);
        let tri: Vec<Vec<Vec<TripleShare>>> = (0..k)
            .map(|_| deal_triples(4_500, T, N, &mut rng).unwrap())
            .collect(); // [coord][party]
        let need = cef_batch_requirements(
            &[wb(ALPHA - 1); N],
            &[wb((Q - 1) / ALPHA); N],
            wb(2 * N as u64 * ALPHA) + 1,
            ALPHA,
            Q,
            GAMMA2,
            N,
        )
        .await
        .unwrap();
        assert_eq!(need.triples_used(), 4_428, "CEF AND count");
        let mut results = Vec::new();
        for batched in [false, true] {
            let c = certs(&format!("eq_{batched}"));
            let parties = connect_local_mesh(N, &c).await.expect("mesh");
            let mut tasks = Vec::new();
            for p in parties {
                let i = (p.my_id() - 1) as usize;
                let rho: Vec<Vec<ShareInt>> = fx.iter().map(|f| f.rho[i].clone()).collect();
                let w1h: Vec<Vec<ShareInt>> = fx.iter().map(|f| f.w1h[i].clone()).collect();
                let bs: Vec<u64> = fx.iter().map(|f| f.b).collect();
                let tr: Vec<Vec<TripleShare>> = tri.iter().map(|t| t[i].clone()).collect();
                tasks.push(tokio::spawn(async move {
                    if batched {
                        let sl: Vec<&[TripleShare]> = tr.iter().map(|v| v.as_slice()).collect();
                        cef_combine_coords_batch(
                            &p, 0, &rho, &w1h, &bs, ALPHA, Q, GAMMA2, N, &sl, T,
                        )
                        .await
                        .expect("batch")
                        .0
                    } else {
                        let mut o = Vec::new();
                        for j in 0..rho.len() {
                            let mut tape = Tape::new((j as u64) * 1_000_000);
                            o.push(
                                cef_combine_coord(
                                    &p, &mut tape, &rho[j], &w1h[j], bs[j], ALPHA, Q, GAMMA2, N,
                                    &tr[j], T,
                                )
                                .await
                                .expect("scalar"),
                            );
                            assert_eq!(tape.triples_used(), 4_428);
                        }
                        o
                    }
                }));
            }
            let mut outs = Vec::new();
            for t in tasks {
                outs.push(t.await.expect("join"));
            }
            let _ = std::fs::remove_dir_all(&c);
            results.push(outs);
        }
        for j in 0..k {
            for p in 0..N {
                let (a, b) = (&results[0][p][j], &results[1][p][j]);
                assert!(
                    a.0.iter()
                        .zip(&b.0)
                        .all(|(u, v)| u.x == v.x && u.value == v.value)
                        && a.0.len() == b.0.len(),
                    "w1 share differs, coord {j}"
                );
                assert!(
                    a.1.iter()
                        .zip(&b.1)
                        .all(|(u, v)| u.x == v.x && u.value == v.value)
                        && a.1.len() == b.1.len(),
                    "x share differs, coord {j}"
                );
            }
            let open = |bits: &dyn Fn(usize) -> Vec<BitShare>| -> u64 {
                let l = bits(0).len();
                (0..l).fold(0u64, |acc, i| {
                    let sh: Vec<BitShare> = (0..N).map(|p| bits(p)[i]).collect();
                    acc | ((bopen(&sh[..T]) as u64) << i)
                })
            };
            let w1 = open(&|p| results[1][p][j].0.clone());
            let x = open(&|p| results[1][p][j].1.clone());
            assert_eq!(w1, fx[j].w1, "coord {j}: w1 != FIPS HighBits");
            assert_eq!(x, fx[j].x, "coord {j}: x != r mod alpha");
        }
    }

    /// Public-configuration failures are rejected before any message (0 bytes sent).
    #[tokio::test]
    async fn cef_batch_preflight_rejects_locally() {
        let c = certs("pre");
        let mut parties = connect_local_mesh(N, &c).await.expect("mesh");
        let p = parties.remove(0);
        let f = fixture(4, 0xBEEF);
        let mut rng = ChaCha20Rng::seed_from_u64(0x99);
        let pool = deal_triples(9_000, T, N, &mut rng).unwrap().swap_remove(0);
        let rho = vec![f.rho[0].clone()];
        let w1h = vec![f.w1h[0].clone()];
        let b0 = p.bytes_sent();
        let ok_sl: Vec<&[TripleShare]> = vec![&pool[..4_428]];
        // empty lanes
        let (o, _) = cef_combine_coords_batch(&p, 0, &[], &[], &[], ALPHA, Q, GAMMA2, N, &[], T)
            .await
            .unwrap();
        assert!(o.is_empty());
        // wrong raw input point
        let mut bad = rho.clone();
        bad[0][2][5].x ^= 0x08;
        assert!(cef_combine_coords_batch(
            &p,
            0,
            &bad,
            &w1h,
            &[f.b],
            ALPHA,
            Q,
            GAMMA2,
            N,
            &ok_sl,
            T
        )
        .await
        .is_err());
        // mismatched dealer count
        let short = vec![rho[0][..N - 1].to_vec()];
        assert!(cef_combine_coords_batch(
            &p,
            0,
            &short,
            &w1h,
            &[f.b],
            ALPHA,
            Q,
            GAMMA2,
            N,
            &ok_sl,
            T
        )
        .await
        .is_err());
        // mismatched widths across lanes
        let mut wide = rho[0].clone();
        let extra = wide[1][0];
        wide[1].push(extra);
        let two_rho = vec![rho[0].clone(), wide];
        let two_w1h = vec![w1h[0].clone(), w1h[0].clone()];
        let two_sl: Vec<&[TripleShare]> = vec![&pool[..4_428], &pool[4_428..8_856]];
        assert!(cef_combine_coords_batch(
            &p,
            0,
            &two_rho,
            &two_w1h,
            &[f.b, f.b],
            ALPHA,
            Q,
            GAMMA2,
            N,
            &two_sl,
            T
        )
        .await
        .is_err());
        // overlapping original triple slices
        let ov: Vec<&[TripleShare]> = vec![&pool[..4_428], &pool[100..4_528]];
        let same_rho = vec![rho[0].clone(), rho[0].clone()];
        assert!(cef_combine_coords_batch(
            &p,
            0,
            &same_rho,
            &two_w1h,
            &[f.b, f.b],
            ALPHA,
            Q,
            GAMMA2,
            N,
            &ov,
            T
        )
        .await
        .is_err());
        // short pool
        let sh: Vec<&[TripleShare]> = vec![&pool[..4_427]];
        assert!(
            cef_combine_coords_batch(&p, 0, &rho, &w1h, &[f.b], ALPHA, Q, GAMMA2, N, &sh, T)
                .await
                .is_err()
        );
        // near-u64::MAX round base
        assert!(cef_combine_coords_batch(
            &p,
            u64::MAX - 100,
            &rho,
            &w1h,
            &[f.b],
            ALPHA,
            Q,
            GAMMA2,
            N,
            &ok_sl,
            T
        )
        .await
        .is_err());
        // misaligned triple point inside the used range
        let mut tb = pool[..4_428].to_vec();
        tb[4_000].b.x ^= 0x10;
        let tbs: Vec<&[TripleShare]> = vec![&tb];
        assert!(
            cef_combine_coords_batch(&p, 0, &rho, &w1h, &[f.b], ALPHA, Q, GAMMA2, N, &tbs, T)
                .await
                .is_err()
        );
        // unsupported public parameters (|C| >= alpha is impossible here; use m < |C|+1)
        assert!(
            cef_combine_coords_batch(&p, 0, &rho, &w1h, &[f.b], Q, Q, GAMMA2, N, &ok_sl, T)
                .await
                .is_err()
        );
        assert_eq!(
            p.bytes_sent(),
            b0,
            "a frame was sent before a public-configuration check"
        );
        drop(parties);
        let _ = std::fs::remove_dir_all(&c);
    }
}

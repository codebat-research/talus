//! The networked boolean adder, the arithmetic atom of
//! the CEF (`cef_adder`), over the [`crate::net_mesh`] mesh.
//!
//! `cef_combine_coord` (the CEF) is a boolean circuit, and EVERY non-linear gate in
//! it — the ripple adders (`add_bits`/`sum_tree`), the subtractors, `mul_const`,
//! `floor_div_small`, `mod_const_small`, `less_than_shared`, `bit_gt` — reduces to
//! the authenticated Beaver AND plus local XORs. So distributing the CEF is
//! distributing that atom, which `net_and` already does ([`crate::net_and`]); this brick
//! wires it into the full adder and the ripple/tree adders the CEF is built on.
//!
//! A full adder is `sum = a⊕b⊕cin` (local) and `cout = (a∧b) ⊕ (cin∧(a⊕b))` (two
//! networked authenticated ANDs). [`add_bits`] ripples it LSB→MSB; [`sum_tree`]
//! trees `add_bits` over the `|C|` operands the CEF sums (`Σ_h ρ_h`, `Σ_h w_{1,h}`).
//! Each party runs the exact per-share arithmetic of `cef_adder` on its own share,
//! so the opened result equals the single-process reference — over real mTLS. The
//! Beaver triples are pre-distributed (PRSS-modeled, as in `net_and`).

use anyhow::{anyhow, Result};

use talus_mpc::boolean::BitShare;

use crate::net_and::{authenticated_and, TripleShare};
use crate::net_mesh::Party;

/// This party's share of an integer, LSB-first (one [`BitShare`] per bit).
pub type ShareInt = Vec<BitShare>;

/// A running position in the round schedule + triple pool, advanced as gates are
/// consumed. Every party runs the identical circuit, so their tapes stay in lock-
/// step and the round tags/triple indices match across the mesh.
pub struct Tape {
    round: u64,
    triple: usize,
}

impl Tape {
    /// Start at `round_base`, consuming triples from index 0.
    pub fn new(round_base: u64) -> Self {
        Tape {
            round: round_base,
            triple: 0,
        }
    }
    /// Triples consumed so far (lets the caller size the pool / assert coverage).
    pub fn triples_used(&self) -> usize {
        self.triple
    }
    /// Current round tag (for gadgets in other modules that thread the same tape).
    pub fn round(&self) -> u64 {
        self.round
    }
    /// Current triple index into the shared pool.
    pub fn triple(&self) -> usize {
        self.triple
    }
    /// Advance past a gadget that consumed `rounds` round tags and `triples` triples.
    pub fn advance(&mut self, rounds: u64, triples: usize) {
        self.round += rounds;
        self.triple += triples;
    }
}

/// Local XOR of two `GF(2^8)` shares (share-wise; XOR is addition in char 2).
pub(crate) fn xor_bit(a: BitShare, b: BitShare) -> BitShare {
    BitShare {
        x: a.x,
        value: a.value ^ b.value,
    }
}

/// Networked full adder: `sum = a⊕b⊕cin` (local) and `cout = (a∧b) ⊕ (cin∧(a⊕b))`
/// (two networked authenticated ANDs). Consumes two triples and rounds
/// `[tape.round, tape.round+4)`.
async fn full_adder(
    party: &Party,
    tape: &mut Tape,
    a: BitShare,
    b: BitShare,
    cin: BitShare,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<(BitShare, BitShare)> {
    let axb = xor_bit(a, b);
    let sum = xor_bit(axb, cin);
    let ab = authenticated_and(party, tape.round, a, b, &triples[tape.triple], threshold).await?;
    let cin_axb = authenticated_and(
        party,
        tape.round + 2,
        cin,
        axb,
        &triples[tape.triple + 1],
        threshold,
    )
    .await?;
    tape.round += 4;
    tape.triple += 2;
    let cout = xor_bit(ab, cin_axb);
    Ok((sum, cout))
}

/// Add two LSB-first shared integers by ripple carry (output length
/// `max(|x|,|y|)+1`; shorter operand zero-padded). Consumes `2·max(|x|,|y|)`
/// triples. Each party runs the exact per-share `cef_adder::add_bits` circuit on
/// its own share.
pub async fn add_bits(
    party: &Party,
    tape: &mut Tape,
    x: &ShareInt,
    y: &ShareInt,
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    let me = party.my_id() as u8;
    let zero = BitShare { x: me, value: 0 }; // public 0 (reconstructs to 0)
    let len = x.len().max(y.len());
    if tape.triple + 2 * len > triples.len() {
        return Err(anyhow!("add_bits needs {} more triples", 2 * len));
    }
    let mut carry = zero;
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..len {
        let xi = if i < x.len() { x[i] } else { zero };
        let yi = if i < y.len() { y[i] } else { zero };
        let (s, c) = full_adder(party, tape, xi, yi, carry, triples, threshold).await?;
        out.push(s);
        carry = c;
    }
    out.push(carry);
    Ok(out)
}

/// Sum a list of LSB-first shared integers by a balanced tree of [`add_bits`]
/// (`⌈log2 k⌉` adder rounds). This is `Σ_h ρ_h` / `Σ_h w_{1,h}` in the CEF.
pub async fn sum_tree(
    party: &Party,
    tape: &mut Tape,
    values: &[ShareInt],
    triples: &[TripleShare],
    threshold: usize,
) -> Result<ShareInt> {
    if values.is_empty() {
        return Err(anyhow!("sum_tree: empty input"));
    }
    let mut layer: Vec<ShareInt> = values.to_vec();
    while layer.len() > 1 {
        let mut next: Vec<ShareInt> = Vec::with_capacity(layer.len().div_ceil(2));
        let mut i = 0;
        while i < layer.len() {
            if i + 1 < layer.len() {
                next.push(
                    add_bits(party, tape, &layer[i], &layer[i + 1], triples, threshold).await?,
                );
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

/// Networked boolean `F_Open` of a whole shared integer: open every bit and pack
/// the result LSB-first. Rounds `[round_base, round_base + |bits|)`.
pub async fn open_int(
    party: &Party,
    round_base: u64,
    bits: &ShareInt,
    threshold: usize,
) -> Result<u64> {
    // All bits of the integer are independent → open them in ONE round/frame.
    let opened = crate::net_and::open_bits(party, round_base, bits, threshold).await?;
    let mut v = 0u64;
    for (i, b) in opened.iter().enumerate() {
        v |= (*b as u64) << i;
    }
    Ok(v)
}

/// Distribute `count` known integers of `width` bits as per-party bit-shares:
/// `out[party_idx]` is that party's `ShareInt` for each value, in order. (Central
/// helper for the tests / offline pool; mirrors the CEF's `share_int`.)
pub fn share_ints_for_test(
    values: &[u64],
    width: usize,
    threshold: usize,
    n: usize,
    rng: &mut rand_chacha::ChaCha20Rng,
) -> Vec<Vec<ShareInt>> {
    use talus_mpc::boolean::bshare;
    let mut out: Vec<Vec<ShareInt>> = vec![Vec::with_capacity(values.len()); n];
    for &v in values {
        let per_bit: Vec<Vec<BitShare>> = (0..width)
            .map(|i| bshare(((v >> i) & 1) as u8, threshold, n, rng).unwrap())
            .collect();
        for (party, slot) in out.iter_mut().enumerate() {
            slot.push((0..width).map(|i| per_bit[i][party]).collect());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net_and::deal_triples;
    use crate::net_mesh::connect_local_mesh;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// Networked ripple `add_bits` matches the plaintext sum, over a real TLS mesh.
    #[tokio::test]
    async fn networked_add_bits_matches_plaintext() {
        let (n, t) = (5usize, 3usize);
        let (x, y, w) = (13u64, 27u64, 6usize);
        let mut rng = ChaCha20Rng::seed_from_u64(0xADD);
        let xs = share_ints_for_test(&[x], w, t, n, &mut rng);
        let ys = share_ints_for_test(&[y], w, t, n, &mut rng);
        let triples = deal_triples(2 * w, t, n, &mut rng).expect("triples");

        let certs = std::env::temp_dir().join(format!("talus_add_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let idx = (p.my_id() - 1) as usize;
            let xi = xs[idx][0].clone();
            let yi = ys[idx][0].clone();
            let tri = triples[idx].clone();
            tasks.push(tokio::spawn(async move {
                let mut tape = Tape::new(0);
                let s = add_bits(&p, &mut tape, &xi, &yi, &tri, t)
                    .await
                    .expect("add");
                open_int(&p, 10_000, &s, t).await.expect("open")
            }));
        }
        let mut got = Vec::new();
        for task in tasks {
            got.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);
        assert!(
            got.iter().all(|&v| v == x + y),
            "add_bits {x}+{y} = {got:?}, want {}",
            x + y
        );
    }

    /// Networked `sum_tree` over the committee matches the plaintext sum.
    #[tokio::test]
    async fn networked_sum_tree_matches_plaintext() {
        let (n, t) = (5usize, 3usize);
        let vals = [3u64, 5, 7, 11, 2];
        let want: u64 = vals.iter().sum();
        let w = 4usize;
        let mut rng = ChaCha20Rng::seed_from_u64(0x5017);
        let shared = share_ints_for_test(&vals, w, t, n, &mut rng);
        let triples = deal_triples(256, t, n, &mut rng).expect("triples");

        let certs = std::env::temp_dir().join(format!("talus_sum_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        let mut tasks = Vec::new();
        for p in parties {
            let idx = (p.my_id() - 1) as usize;
            let my_vals = shared[idx].clone();
            let tri = triples[idx].clone();
            tasks.push(tokio::spawn(async move {
                let mut tape = Tape::new(0);
                let s = sum_tree(&p, &mut tape, &my_vals, &tri, t)
                    .await
                    .expect("sum_tree");
                open_int(&p, 50_000, &s, t).await.expect("open")
            }));
        }
        let mut got = Vec::new();
        for task in tasks {
            got.push(task.await.expect("join"));
        }
        let _ = std::fs::remove_dir_all(&certs);
        assert!(
            got.iter().all(|&v| v == want),
            "sum_tree = {got:?}, want {want}"
        );
    }
}

//! Hiding-and-binding commitment to the SHARING `⟨w1⟩`, the companion to
//! [`crate::w1_commit`] (which commits to the reconstructed `w1`).
//!
//! In the distributed profile the offline phase must NOT reconstruct `w1` — an
//! adversary running preprocessing before choosing the message would then see `w1`
//! (the ROS / commit-before-message setting). The intended use is that each committee
//! member commits to its OWN share-row of `⟨w1⟩` and the aggregate is a domain-separated
//! hash of the per-party row commitments. This module is only the byte API: it can be
//! called on rows that one process knows centrally (as the single-process reference
//! does), and by itself it is not a distributed protocol.
//!
//! In online Round 1 , after `μ` is fixed, the parties reveal their rows and
//! openings, reconstruct `w1`, and every row commitment is checked — a party that
//! equivocates its share (or reuses a different opening) fails, which is the
//! anti-rushing / anti-equivocation binding the two-round design relies on.
//!
//! ## Security boundary (conditional)
//! Binding: in the random-oracle model, two different openings that pass are a collision
//! of the hash on a row or on the aggregate (paper: Lemma com-binding, eps_bind).
//! Hiding: conditional on each row's opening being a FRESH uniform 32-byte salt that is not
//! disclosed and on the random-oracle model (paper: Lemma com-hiding-2, with its salt-hit
//! and collision terms); a deterministic function of the rows alone would not hide them.
//! A minority of rows of a proper degree-(T-1) sharing does not determine `w1`, but the
//! commitment does not prove that the rows form such a sharing, that they are the circuit
//! outputs, or that any T holders reconstruct one value. Not a production guarantee.

use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};

/// One committee member's commitment to its share-row of `⟨w1⟩`:
/// `H("TALUS-w1-row" ‖ party_id ‖ row_bytes ‖ opening)`.
pub fn commit_row(party_id: u32, row_bytes: &[u8], opening: &[u8; 32]) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"TALUS-w1-row\x00");
    h.update(&party_id.to_le_bytes());
    h.update(&(row_bytes.len() as u64).to_le_bytes());
    h.update(row_bytes);
    h.update(opening);
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// The aggregate commitment to `⟨w1⟩`: `H("TALUS-w1-com" ‖ com_1 ‖ … ‖ com_n)` over
/// the per-party row commitments (in party order).
pub fn commit_w1_sharing(row_coms: &[[u8; 32]]) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"TALUS-w1-com\x00");
    h.update(&(row_coms.len() as u64).to_le_bytes());
    for c in row_coms {
        h.update(c);
    }
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// Round-1 verification: recompute each row commitment from the revealed
/// `(party_id, row_bytes, opening)` and the aggregate, and compare to `com`.
/// A single equivocated row (or wrong opening) fails.
pub fn verify_w1_sharing(revealed: &[(u32, Vec<u8>, [u8; 32])], com: &[u8; 32]) -> bool {
    let row_coms: Vec<[u8; 32]> = revealed
        .iter()
        .map(|(pid, row, op)| commit_row(*pid, row, op))
        .collect();
    let recomputed = commit_w1_sharing(&row_coms);
    let mut diff = 0u8;
    for k in 0..32 {
        diff |= recomputed[k] ^ com[k];
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    #[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
    fn setup(n: usize, seed: u64) -> (Vec<(u32, Vec<u8>, [u8; 32])>, [u8; 32]) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let mut revealed = Vec::new();
        let mut row_coms = Vec::new();
        for pid in 1..=n as u32 {
            let row: Vec<u8> = (0..24).map(|_| rng.gen()).collect();
            let opening: [u8; 32] = rng.gen();
            row_coms.push(commit_row(pid, &row, &opening));
            revealed.push((pid, row, opening));
        }
        (revealed, commit_w1_sharing(&row_coms))
    }

    #[test]
    fn honest_open_verifies() {
        let (revealed, com) = setup(4, 1);
        assert!(
            verify_w1_sharing(&revealed, &com),
            "honest opening must verify"
        );
    }

    #[test]
    fn equivocated_row_is_caught() {
        let (mut revealed, com) = setup(4, 2);
        // Party 3 tries to open a DIFFERENT share-row than it committed.
        revealed[2].1[0] ^= 0xff;
        assert!(
            !verify_w1_sharing(&revealed, &com),
            "equivocated row must fail"
        );
    }

    #[test]
    fn wrong_opening_is_caught() {
        let (mut revealed, com) = setup(4, 3);
        revealed[1].2[0] ^= 0x01; // reuse a different opening for party 2
        assert!(
            !verify_w1_sharing(&revealed, &com),
            "wrong opening must fail"
        );
    }

    #[test]
    fn commitment_is_hiding_across_openings() {
        // Two different sharings/openings give unrelated commitments (no structure
        // leaks): a sanity check that com depends on the committed bytes.
        let (_, com_a) = setup(4, 10);
        let (_, com_b) = setup(4, 11);
        assert_ne!(com_a, com_b);
    }
}

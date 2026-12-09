//! OPTIONAL helper (not called by the library sign path; used by the `e2e_v651_*` harness; no new message or stored protocol object):
//! subset verification of the EXISTING,
//! UNCHANGED row and aggregate commitments of [`crate::w1_sharing_commit`].
//!
//! [`crate::w1_sharing_commit::verify_w1_sharing`] recomputes the aggregate from the ENTIRE revealed
//! list, so it verifies only a full reveal. This helper verifies a SUBSET of revealed rows against
//! a full ordered roster of row commitments and the expected aggregate. It changes no commitment
//! bytes: leaves are `commit_row(id, row, opening)` and the aggregate is
//! `commit_w1_sharing(roster)`, exactly as before.
//!
//! Input contract (everything below is supplied by the CALLER):
//! * `holder_ids`: the trusted expected holder-id ordering; position `k` of the roster belongs to
//!   `holder_ids[k]`. Non-empty, pairwise distinct.
//! * `roster`: the full ordered list of row commitments, one per holder, in that order.
//! * `com`: the expected aggregate; the roster must hash to it.
//! * `expected_subset`: the ids whose reveals the caller expects. Non-empty, pairwise distinct,
//!   each in `holder_ids`. An empty expectation is rejected (convention: nothing to verify is an
//!   error, not a success).
//! * `revealed`: `(id, row_bytes, opening)` where `id` is the AUTHENTICATED sender id from the
//!   caller's transport. Hashing does not authenticate a claimed id: it only binds the leaf to the
//!   id that the caller passes in.
//!
//! What this does NOT establish: that the rows interpolate to one polynomial of degree < T, that
//! any secret is a bit, that the rows were generated properly, or that any T holders reconstruct
//! the same value. Those are separate obligations.

use crate::w1_sharing_commit::{commit_row, commit_w1_sharing};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubsetError {
    EmptyHolders,
    DuplicateHolder(u32),
    RosterCountMismatch { roster: usize, holders: usize },
    AggregateMismatch,
    EmptyExpectation,
    DuplicateExpected(u32),
    ExpectedNotAHolder(u32),
    RevealCountMismatch { revealed: usize, expected: usize },
    DuplicateReveal(u32),
    UnexpectedReveal(u32),
    MissingReveal(u32),
    LeafMismatch(u32),
}

#[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
pub fn verify_w1_subset(
    holder_ids: &[u32],
    roster: &[[u8; 32]],
    com: &[u8; 32],
    expected_subset: &[u32],
    revealed: &[(u32, Vec<u8>, [u8; 32])],
) -> Result<(), SubsetError> {
    use std::collections::{BTreeMap, BTreeSet};
    if holder_ids.is_empty() {
        return Err(SubsetError::EmptyHolders);
    }
    let mut pos: BTreeMap<u32, usize> = BTreeMap::new();
    for (k, &id) in holder_ids.iter().enumerate() {
        if pos.insert(id, k).is_some() {
            return Err(SubsetError::DuplicateHolder(id));
        }
    }
    if roster.len() != holder_ids.len() {
        return Err(SubsetError::RosterCountMismatch {
            roster: roster.len(),
            holders: holder_ids.len(),
        });
    }
    // The full ordered roster must hash to the expected aggregate (catches a changed, missing,
    // extra or reordered leaf and a changed aggregate).
    let agg = commit_w1_sharing(roster);
    let mut diff = 0u8;
    for k in 0..32 {
        diff |= agg[k] ^ com[k];
    }
    if diff != 0 {
        return Err(SubsetError::AggregateMismatch);
    }
    if expected_subset.is_empty() {
        return Err(SubsetError::EmptyExpectation);
    }
    let mut exp: BTreeSet<u32> = BTreeSet::new();
    for &id in expected_subset {
        if !pos.contains_key(&id) {
            return Err(SubsetError::ExpectedNotAHolder(id));
        }
        if !exp.insert(id) {
            return Err(SubsetError::DuplicateExpected(id));
        }
    }
    if revealed.len() != exp.len() {
        return Err(SubsetError::RevealCountMismatch {
            revealed: revealed.len(),
            expected: exp.len(),
        });
    }
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    for (id, _, _) in revealed {
        if !exp.contains(id) {
            return Err(SubsetError::UnexpectedReveal(*id));
        }
        if !seen.insert(*id) {
            return Err(SubsetError::DuplicateReveal(*id));
        }
    }
    if let Some(&m) = exp.difference(&seen).next() {
        return Err(SubsetError::MissingReveal(m));
    }
    // Every revealed row against its indexed leaf; the id is hashed into the leaf, so a row
    // presented under another holder's id fails.
    for (id, row, opening) in revealed {
        let k = pos[id];
        let leaf = commit_row(*id, row, opening);
        let mut d = 0u8;
        for b in 0..32 {
            d |= leaf[b] ^ roster[k][b];
        }
        if d != 0 {
            return Err(SubsetError::LeafMismatch(*id));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::w1_sharing_commit::verify_w1_sharing;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    /// Fixed public TEST fixture (rows and salts from a public seed; not a hiding argument).
    #[allow(clippy::type_complexity)] // a fixture's tuple, spelt out where it is used
    fn fixture(
        n: usize,
        seed: u64,
    ) -> (
        Vec<u32>,
        Vec<(u32, Vec<u8>, [u8; 32])>,
        Vec<[u8; 32]>,
        [u8; 32],
    ) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let ids: Vec<u32> = (1..=n as u32).collect();
        let mut revealed = Vec::new();
        let mut roster = Vec::new();
        for &id in &ids {
            let row: Vec<u8> = (0..24).map(|_| rng.gen()).collect();
            let opening: [u8; 32] = rng.gen();
            roster.push(commit_row(id, &row, &opening));
            revealed.push((id, row, opening));
        }
        let com = commit_w1_sharing(&roster);
        (ids, revealed, roster, com)
    }

    fn subsets(n: usize, k: usize) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        let mut cur = Vec::new();
        fn rec(start: u32, n: u32, k: usize, cur: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
            if cur.len() == k {
                out.push(cur.clone());
                return;
            }
            for i in start..=n {
                cur.push(i);
                rec(i + 1, n, k, cur, out);
                cur.pop();
            }
        }
        rec(1, n as u32, k, &mut cur, &mut out);
        out
    }

    fn pick(all: &[(u32, Vec<u8>, [u8; 32])], ids: &[u32]) -> Vec<(u32, Vec<u8>, [u8; 32])> {
        ids.iter()
            .map(|id| all.iter().find(|r| r.0 == *id).unwrap().clone())
            .collect()
    }

    #[test]
    fn all_three_subsets_verify_n5_and_n8_and_full_list_agrees() {
        for &n in &[5usize, 8] {
            let (ids, revealed, roster, com) = fixture(n, 0x5B5 + n as u64);
            let subs = subsets(n, 3);
            assert_eq!(subs.len(), if n == 5 { 10 } else { 56 });
            for s in &subs {
                assert_eq!(
                    verify_w1_subset(&ids, &roster, &com, s, &pick(&revealed, s)),
                    Ok(()),
                    "n={n} subset {s:?}"
                );
            }
            // Full set: the subset helper and the unchanged full-list verifier agree.
            assert!(verify_w1_sharing(&revealed, &com));
            assert_eq!(
                verify_w1_subset(&ids, &roster, &com, &ids, &revealed),
                Ok(())
            );
            // The unchanged full-list verifier rejects a 3-row subset (it recomputes from the list).
            assert!(!verify_w1_sharing(&pick(&revealed, &subs[0]), &com));
        }
    }

    #[test]
    fn rejections() {
        let (ids, revealed, roster, com) = fixture(5, 0xBAD);
        let s = vec![1u32, 3, 5];
        let good = pick(&revealed, &s);
        assert_eq!(verify_w1_subset(&ids, &roster, &com, &s, &good), Ok(()));
        // duplicate reveal (same id twice, one expected id missing)
        let mut dup = good.clone();
        dup[1] = dup[0].clone();
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &dup),
            Err(SubsetError::DuplicateReveal(1))
        );
        // missing reveal
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &good[..2]),
            Err(SubsetError::RevealCountMismatch {
                revealed: 2,
                expected: 3
            })
        );
        // extra reveal
        let mut extra = good.clone();
        extra.push(pick(&revealed, &[2])[0].clone());
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &extra),
            Err(SubsetError::RevealCountMismatch {
                revealed: 4,
                expected: 3
            })
        );
        // unexpected id in place of an expected one
        let mut swap = good.clone();
        swap[2] = pick(&revealed, &[2])[0].clone();
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &swap),
            Err(SubsetError::UnexpectedReveal(2))
        );
        // mislabelled id: holder 2's row presented as holder 3's
        let mut mis = good.clone();
        let r2 = pick(&revealed, &[2])[0].clone();
        mis[1] = (3, r2.1, r2.2);
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &mis),
            Err(SubsetError::LeafMismatch(3))
        );
        // changed row, changed salt
        let mut row = good.clone();
        row[0].1[0] ^= 1;
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &row),
            Err(SubsetError::LeafMismatch(1))
        );
        let mut salt = good.clone();
        salt[2].2[5] ^= 0x80;
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &s, &salt),
            Err(SubsetError::LeafMismatch(5))
        );
        // changed leaf in the roster, reordered roster, changed aggregate
        let mut r = roster.clone();
        r[3][0] ^= 1;
        assert_eq!(
            verify_w1_subset(&ids, &r, &com, &s, &good),
            Err(SubsetError::AggregateMismatch)
        );
        let mut ro = roster.clone();
        ro.swap(0, 1);
        assert_eq!(
            verify_w1_subset(&ids, &ro, &com, &s, &good),
            Err(SubsetError::AggregateMismatch)
        );
        let mut c2 = com;
        c2[31] ^= 1;
        assert_eq!(
            verify_w1_subset(&ids, &roster, &c2, &s, &good),
            Err(SubsetError::AggregateMismatch)
        );
        // roster/count mismatch
        assert_eq!(
            verify_w1_subset(&ids, &roster[..4], &com, &s, &good),
            Err(SubsetError::RosterCountMismatch {
                roster: 4,
                holders: 5
            })
        );
        // malformed expectations: empty holders, duplicate holder, empty subset, duplicate expected, unknown expected
        assert_eq!(
            verify_w1_subset(&[], &roster, &com, &s, &good),
            Err(SubsetError::EmptyHolders)
        );
        assert_eq!(
            verify_w1_subset(&[1, 2, 2, 4, 5], &roster, &com, &s, &good),
            Err(SubsetError::DuplicateHolder(2))
        );
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &[], &[]),
            Err(SubsetError::EmptyExpectation)
        );
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &[1, 1, 3], &good),
            Err(SubsetError::DuplicateExpected(1))
        );
        assert_eq!(
            verify_w1_subset(&ids, &roster, &com, &[1, 3, 9], &good),
            Err(SubsetError::ExpectedNotAHolder(9))
        );
    }
}

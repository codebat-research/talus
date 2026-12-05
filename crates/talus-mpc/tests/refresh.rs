//! Integration test: proactive share refresh (reshare-of-zero).
//!
//! Proves that after `refresh_shares` the signing-key *shares* have rotated but
//! the reconstructed secret and the public key are unchanged, and that a
//! T-quorum of the refreshed shares still produces signatures valid under the
//! SAME, byte-identical `pk`.
//!
//! Mechanism: the paper's discussion of the signing-lifetime cap and key rotation
//! (degree-`(T-1)` sharing over all N points), realized as the HJKY95 proactive-secret-sharing reshare-of-zero.

use std::collections::HashMap;

use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

use talus_core::{
    level::{MlDsa65, MlDsaLevel, PolyVecOps},
    mldsa::sample_challenge_poly,
    params::N,
    sharing::{lagrange_coefficient, mod_add, mod_mul, PartyId},
    types::compute_challenge_hash,
};
use talus_mpc::{
    keygen::{dealer_free_keygen, MpcCoordinatorState, MpcSignerState},
    preprocess::batch_preprocess_mpc,
    refresh_shares,
    sign::{compute_partial_response_mpc, mpc_online_sign, MpcSignResult},
};

type L = MlDsa65;

/// Coefficient-wise Lagrange reconstruction of the s1 secret from a quorum of
/// (party_id, share) pairs.
fn reconstruct(shares: &[(PartyId, <L as MlDsaLevel>::S1Vec)]) -> <L as MlDsaLevel>::S1Vec {
    let ids: Vec<PartyId> = shares.iter().map(|(p, _)| *p).collect();
    let lambdas: Vec<u32> = ids
        .iter()
        .map(|&pid| lagrange_coefficient(pid, &ids).expect("valid party IDs"))
        .collect();
    let mut secret = L::s1_zero();
    for (i, (_, share)) in shares.iter().enumerate() {
        for l in 0..L::L {
            for k in 0..N {
                let c = mod_mul(share.poly(l).coeffs[k], lambdas[i]);
                let acc = secret.poly_mut(l);
                acc.coeffs[k] = mod_add(acc.coeffs[k], c);
            }
        }
    }
    secret
}

fn s1_equal(a: &<L as MlDsaLevel>::S1Vec, b: &<L as MlDsaLevel>::S1Vec) -> bool {
    (0..L::L).all(|l| a.poly(l).coeffs == b.poly(l).coeffs)
}

fn quorum_shares(
    signers: &[MpcSignerState<L>],
    set: &[PartyId],
) -> Vec<(PartyId, <L as MlDsaLevel>::S1Vec)> {
    set.iter()
        .map(|&pid| {
            let s = signers.iter().find(|s| s.party_id == pid).expect("party present");
            (pid, s.s1_share.clone())
        })
        .collect()
}

/// Run the full TALUS-MPC signing flow with `signing_set` and return whether a
/// signature was produced AND verified under `coord.pk`.
fn sign_and_verify(
    coord: &MpcCoordinatorState<L>,
    signers: &[MpcSignerState<L>],
    signing_set: &[PartyId],
    message: &[u8],
    rng: &mut ChaCha20Rng,
) -> bool {
    let nonces = batch_preprocess_mpc::<L>(coord, signing_set, 8, rng);
    for nonce in &nonces {
        let c_tilde = compute_challenge_hash::<L>(&nonce.w1, message, &coord.pk);
        let c_poly = sample_challenge_poly(c_tilde.as_ref(), L::TAU);

        let mut z_shares: HashMap<PartyId, <L as MlDsaLevel>::S1Vec> = HashMap::new();
        for &pid in signing_set {
            let signer = signers.iter().find(|s| s.party_id == pid).expect("signer present");
            let y_i = nonce.y_shares.get(&pid).expect("nonce share present");
            let z_i = compute_partial_response_mpc::<L>(signer, y_i, &c_poly);
            z_shares.insert(pid, z_i);
        }

        if let MpcSignResult::Success(sig) = mpc_online_sign::<L>(nonce, message, &z_shares, coord) {
            return sig.verify(&coord.pk, message);
        }
    }
    false
}

#[test]
#[ignore = "signs via the real on-shares MPC preprocess (minutes/nonce); run on demand"]
fn refresh_preserves_pk_and_signing() {
    let mut rng = ChaCha20Rng::seed_from_u64(2025);
    let threshold = 3usize;
    let num_parties = 5usize;

    let (coord, mut signers) = dealer_free_keygen::<L>(threshold, num_parties, &mut rng);

    let pk_before = coord.pk.to_bytes();
    let msg_same: &[u8] = b"TALUS C.5 - message signed before and after refresh";
    let msg_fresh: &[u8] = b"TALUS C.5 - a fresh message signed only after refresh";

    // ── 1. Original shares sign+verify under pk.
    assert!(
        sign_and_verify(&coord, &signers, &[1, 2, 3], msg_same, &mut rng),
        "pre-refresh T-quorum signing failed"
    );

    // Snapshot every original share and the secret reconstructed from a quorum.
    let orig: Vec<(PartyId, <L as MlDsaLevel>::S1Vec)> =
        signers.iter().map(|s| (s.party_id, s.s1_share.clone())).collect();
    let s1_before = reconstruct(&quorum_shares(&signers, &[1, 2, 3]));

    // ── 2. Proactive refresh over all N parties.
    refresh_shares::<L>(&mut signers, threshold, &mut rng).expect("refresh_shares failed");

    // ── 3. Every share CHANGED.
    for s in &signers {
        let old = &orig.iter().find(|(p, _)| *p == s.party_id).unwrap().1;
        assert!(
            !s1_equal(&s.s1_share, old),
            "share for party {} did not change after refresh",
            s.party_id
        );
    }

    // ── 4. Reconstructed secret IDENTICAL, from two distinct refreshed quorums.
    let s1_after_a = reconstruct(&quorum_shares(&signers, &[1, 2, 3]));
    let s1_after_b = reconstruct(&quorum_shares(&signers, &[1, 3, 5]));
    assert!(s1_equal(&s1_before, &s1_after_a), "secret changed (quorum {{1,2,3}})");
    assert!(s1_equal(&s1_before, &s1_after_b), "secret changed (quorum {{1,3,5}})");

    // ── 5. Public key BYTE-IDENTICAL (coordinator and every signer copy).
    assert_eq!(pk_before, coord.pk.to_bytes(), "coordinator pk changed after refresh");
    for s in &signers {
        assert_eq!(pk_before, s.pk.to_bytes(), "signer {} pk changed after refresh", s.party_id);
    }

    // ── 6. Refreshed shares sign the SAME message → verify under the SAME pk.
    assert!(
        sign_and_verify(&coord, &signers, &[1, 2, 3], msg_same, &mut rng),
        "post-refresh signing of the same message failed"
    );

    // ── 7. Refreshed shares (a DIFFERENT quorum) sign a FRESH message → verify.
    assert!(
        sign_and_verify(&coord, &signers, &[2, 3, 4], msg_fresh, &mut rng),
        "post-refresh signing of a fresh message failed"
    );

    // ── 8. Mobile-adversary boundary: T-1 OLD shares captured in the previous
    //       epoch, combined with a single REFRESHED share, reconstruct the WRONG
    //       secret — stale captures are useless once the epoch turns.
    let old1 = orig.iter().find(|(p, _)| *p == 1).unwrap().clone();
    let old2 = orig.iter().find(|(p, _)| *p == 2).unwrap().clone();
    let new3 = (3, signers.iter().find(|s| s.party_id == 3).unwrap().s1_share.clone());
    let mixed = reconstruct(&[old1, old2, new3]);
    assert!(
        !s1_equal(&mixed, &s1_before),
        "mixing pre/post-refresh shares must NOT recover the secret"
    );
}

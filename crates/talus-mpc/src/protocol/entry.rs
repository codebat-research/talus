//! The entry: this member's committed row of `w1` bit shares, the leaf, and the commitment
//! echo (paper: protocol, the end of preprocessing; the commitment that online round 1 opens).
//!
//! **What.** [`commit_entry`] builds this member's row (its GF(2^8) shares of the bits of
//! `w1`, coordinate by coordinate), commits to it with a salted hash (the leaf), exchanges the
//! leaves, and checks by an echo that every member holds the same aggregate commitment `com`.
//! The session id of the entry is derived from `com`.
//!
//! **How to use.** After the decomposition has given this member its shares of the `w1` bits
//! of every coordinate, every member calls [`commit_entry`] with the same public inputs
//! ([`EntryInput`]: public key, parameter-set name, entry index, signing set, rounds), its own
//! bit shares and a fresh secret salt. The returned [`Entry`] is what online round 1 reveals
//! (`super::online::round1`). Fails with [`ProtocolError::Unsupported`] for a committee whose
//! ids are not `1..=n` or that is larger than the GF(2^8) evaluation points allow, with
//! [`ProtocolError::Shape`] if the lanes do not cover every coefficient of `w1` once or a lane
//! has more bits than the row layout, with [`ProtocolError::Malformed`] for a peer's leaf or
//! echo of the wrong length, with [`ProtocolError::CheckFailed`] if an echo differs (abort),
//! and with [`ProtocolError::Transport`] on a transport failure.
//!
//! **How it works.** The row has [`ROW_BITS_PER_COORDINATE`] positions per coordinate in
//! coefficient order; positions above the width of `w1` hold the public-zero sharing (value 0
//! at every point). The row is prefixed with the entry context ([`entry_context`]: public key,
//! parameter set, `(n, T)`, entry index, signing set), so a row cannot be replayed under
//! another context. The leaf is `commit_row(id, context || row, salt)`; the aggregate is
//! `commit_w1_sharing` over the leaves in id order, and `com = H(context, aggregate)`. Nothing
//! about `w1` is reconstructed here. The row is offered to the fault injector before its leaf
//! is computed (`FaultPoint::Round1Row`).

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

use super::bank::params::MAX_COMMITTEE_SIZE;
use super::committee::Level;
use super::{tamper, Ctx, ProtocolError};
use crate::nonce_ledger::{sid_from_commitment, Sid};
use crate::transport::{Round, Transport};
use crate::w1_sharing_commit::{commit_row, commit_w1_sharing};
use talus_core::level::MlDsaLevel;
use talus_core::params::N;
use talus_core::sharing::PartyId;

/// Positions of the row per coordinate. Source: the row layout of the networked run (the
/// harness's `V5_ROW_BITS`), which the decoder of the reconstructed row
/// (`w1_row_decode::decode_reconstructed_w1_bits`) reads; it is at least the width of `w1` at
/// every parameter set.
pub const ROW_BITS_PER_COORDINATE: usize = 11;

/// Bytes of a hash value (leaf, aggregate, commitment, context, salt).
pub const HASH_BYTES: usize = 32;

/// Domain-separation prefix of the entry context. Source: the networked run (kept byte for
/// byte, since it is hashed into every leaf).
const CONTEXT_DOMAIN: &[u8] = b"TALUS-v535-ctx\x00";
/// Domain-separation prefix of the commitment `com`. Source: as [`CONTEXT_DOMAIN`].
const COMMITMENT_DOMAIN: &[u8] = b"TALUS-v535-com\x00";

/// The rounds of the entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntryRounds {
    /// Every member sends its leaf to every other member.
    pub leaves: Round,
    /// Every member broadcasts the commitment it computed (the echo).
    pub echo: Round,
}

impl EntryRounds {
    /// The rounds of the networked signing run (the harness's round numbers).
    pub const NETWORKED_RUN: EntryRounds = EntryRounds {
        leaves: 5_000_000_000,
        echo: 5_000_000_001,
    };
}

/// The inputs of one entry at one member.
pub struct EntryInput<'a> {
    /// The encoded public key.
    pub public_key: &'a [u8],
    /// The name of the parameter set, as hashed into the context (for example `ML-DSA-65`).
    pub level_name: &'a str,
    /// The index of the entry in the pool.
    pub entry_index: u64,
    /// The signing set bound to the entry, in ascending id order.
    pub signing_set: &'a [PartyId],
    /// Per lane, this member's GF(2^8) shares of the bits of `w1` (least significant first).
    pub w1_bits: &'a [Vec<u8>],
    /// The coefficient of `w1` each lane holds (`super::masked_opening::commitment_lanes`).
    pub lanes: &'a [usize],
    /// This member's fresh secret salt of the leaf.
    pub salt: [u8; HASH_BYTES],
    /// The rounds.
    pub rounds: EntryRounds,
}

/// One member's committed entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The entry context.
    pub context: [u8; HASH_BYTES],
    /// The committed row with its context prefix: `context || row`.
    pub row: Vec<u8>,
    /// The salt of this member's leaf.
    pub salt: [u8; HASH_BYTES],
    /// Every member's leaf, in id order.
    pub roster: Vec<[u8; HASH_BYTES]>,
    /// `commit_w1_sharing(roster)`.
    pub aggregate: [u8; HASH_BYTES],
    /// `com = H(context, aggregate)`, the same at every member.
    pub commitment: [u8; HASH_BYTES],
    /// The session id derived from `com`.
    pub sid: Sid,
    /// The committee's ids in ascending order (the holders of the rows).
    pub holders: Vec<PartyId>,
}

/// The entry context: `H(domain, pk, level, n, T, entry index, |S|, S)` with SHAKE256.
pub fn entry_context(
    public_key: &[u8],
    level_name: &str,
    committee: (usize, usize),
    entry_index: u64,
    signing_set: &[PartyId],
) -> [u8; HASH_BYTES] {
    let (n, t) = committee;
    let mut h = Shake256::default();
    h.update(CONTEXT_DOMAIN);
    h.update(public_key);
    h.update(level_name.as_bytes());
    h.update(&(n as u32).to_le_bytes());
    h.update(&(t as u32).to_le_bytes());
    h.update(&entry_index.to_le_bytes());
    h.update(&(signing_set.len() as u32).to_le_bytes());
    for &s in signing_set {
        h.update(&s.to_le_bytes());
    }
    squeeze(h)
}

/// `com = H(domain, context, aggregate)` with SHAKE256.
fn commitment(context: &[u8; HASH_BYTES], aggregate: &[u8; HASH_BYTES]) -> [u8; HASH_BYTES] {
    let mut h = Shake256::default();
    h.update(COMMITMENT_DOMAIN);
    h.update(context);
    h.update(aggregate);
    squeeze(h)
}

/// The first [`HASH_BYTES`] bytes of the XOF output.
fn squeeze(h: Shake256) -> [u8; HASH_BYTES] {
    let mut out = [0u8; HASH_BYTES];
    h.finalize_xof().read(&mut out);
    out
}

/// Commits this member's row and checks that every member holds the same commitment (see the
/// module documentation).
pub async fn commit_entry<L: MlDsaLevel, T: Transport>(
    ctx: Ctx<'_, T>,
    input: &EntryInput<'_>,
) -> Result<Entry, ProtocolError> {
    ctx.require_level::<L>()?;
    let holders = holders(ctx)?;
    check_level_name::<L>(input.level_name)?;
    let committee = (ctx.committee_size(), ctx.threshold());
    let context = entry_context(
        input.public_key,
        input.level_name,
        committee,
        input.entry_index,
        input.signing_set,
    );
    let mut row = row::<L>(input)?;
    tamper!(ctx, Round1Row, Bytes, row);
    let mut prefixed = Vec::with_capacity(HASH_BYTES + row.len());
    prefixed.extend_from_slice(&context);
    prefixed.extend_from_slice(&row);
    let leaf = commit_row(ctx.my_id(), &prefixed, &input.salt);
    let roster = gather_leaves(ctx, &holders, leaf, input.rounds.leaves).await?;
    let aggregate = commit_w1_sharing(&roster);
    let com = commitment(&context, &aggregate);
    check_echo(ctx, com, input.rounds.echo).await?;
    Ok(Entry {
        context,
        row: prefixed,
        salt: input.salt,
        roster,
        aggregate,
        commitment: com,
        sid: sid_from_commitment(&com),
        holders,
    })
}

/// Refuses a level name other than the name of the parameter set `L` (it is hashed into the
/// entry context, so it must name the level the row is made for).
fn check_level_name<L: MlDsaLevel>(level_name: &str) -> Result<(), ProtocolError> {
    let expected = Level::of::<L>()?.name();
    if level_name != expected {
        return Err(ProtocolError::Unsupported(format!(
            "entry level name {level_name:?} for a {expected} row"
        )));
    }
    Ok(())
}

/// The committee's ids in ascending order, after checking that they are `1..=n` (party `i`'s
/// GF(2^8) evaluation point is the byte `i`) and that `n <= MAX_COMMITTEE_SIZE`.
fn holders<T: Transport>(ctx: Ctx<'_, T>) -> Result<Vec<PartyId>, ProtocolError> {
    let n = ctx.committee_size();
    let mut ids: Vec<PartyId> = ctx.net().peers().to_vec();
    ids.push(ctx.my_id());
    ids.sort_unstable();
    let expected: Vec<PartyId> = (1..=n as PartyId).collect();
    if ids != expected || n > MAX_COMMITTEE_SIZE {
        return Err(ProtocolError::Unsupported(format!(
            "committee ids {ids:?}: need 1..=n with n <= {MAX_COMMITTEE_SIZE}"
        )));
    }
    Ok(ids)
}

/// This member's row: coordinate by coordinate, the bit shares of the lane holding that
/// coordinate, padded with zeros to [`ROW_BITS_PER_COORDINATE`] positions.
fn row<L: MlDsaLevel>(input: &EntryInput<'_>) -> Result<Vec<u8>, ProtocolError> {
    let coordinates = L::K * N;
    let lane_of = lane_of_coordinate(input.lanes, coordinates)?;
    if input.w1_bits.len() != coordinates {
        return Err(ProtocolError::Shape(format!(
            "entry: {} lanes of w1 bits for {coordinates} coordinates",
            input.w1_bits.len()
        )));
    }
    let mut row = Vec::with_capacity(ROW_BITS_PER_COORDINATE * coordinates);
    for &lane in &lane_of {
        let bits = &input.w1_bits[lane];
        if bits.len() > ROW_BITS_PER_COORDINATE {
            return Err(ProtocolError::Shape(
                "w1 output wider than the row layout".into(),
            ));
        }
        row.extend_from_slice(bits);
        row.resize(row.len() + ROW_BITS_PER_COORDINATE - bits.len(), 0);
    }
    Ok(row)
}

/// The inverse of the lane rule: for each coordinate, the lane that holds it. Fails with
/// [`ProtocolError::Shape`] unless the lanes cover each of the `coordinates` exactly once.
fn lane_of_coordinate(lanes: &[usize], coordinates: usize) -> Result<Vec<usize>, ProtocolError> {
    let not_a_bijection =
        || ProtocolError::Shape("entry: the lanes do not cover every coordinate of w1 once".into());
    if lanes.len() != coordinates {
        return Err(not_a_bijection());
    }
    let mut lane_of = vec![usize::MAX; coordinates];
    for (lane, &c) in lanes.iter().enumerate() {
        let slot = lane_of.get_mut(c).ok_or_else(not_a_bijection)?;
        if *slot != usize::MAX {
            return Err(not_a_bijection());
        }
        *slot = lane;
    }
    Ok(lane_of)
}

/// Sends this member's leaf to every other member and returns every member's leaf in id order.
async fn gather_leaves<T: Transport>(
    ctx: Ctx<'_, T>,
    holders: &[PartyId],
    leaf: [u8; HASH_BYTES],
    round: Round,
) -> Result<Vec<[u8; HASH_BYTES]>, ProtocolError> {
    let me = ctx.my_id();
    let peers: Vec<PartyId> = holders.iter().copied().filter(|&j| j != me).collect();
    for &j in &peers {
        ctx.net().send_to(round, j, leaf.to_vec()).await?;
    }
    let received = ctx.net().recv_round(round, &peers).await?;
    let mut roster = Vec::with_capacity(holders.len());
    for &j in holders {
        if j == me {
            roster.push(leaf);
            continue;
        }
        let payload = received
            .get(&j)
            .ok_or(ProtocolError::Malformed { round, from: j })?;
        roster.push(hash_value(payload, round, j)?);
    }
    Ok(roster)
}

/// Broadcasts `com` and checks that every member echoes the same value.
async fn check_echo<T: Transport>(
    ctx: Ctx<'_, T>,
    com: [u8; HASH_BYTES],
    round: Round,
) -> Result<(), ProtocolError> {
    ctx.net().broadcast(round, com.to_vec()).await?;
    let echoes = ctx.net().recv_round(round, ctx.net().peers()).await?;
    for (from, payload) in echoes {
        if hash_value(&payload, round, from)? != com {
            return Err(ProtocolError::CheckFailed("echo mismatch (abort)".into()));
        }
    }
    Ok(())
}

/// A 32-byte payload as a hash value (bincode 1 encodes `[u8; 32]` as its bytes).
fn hash_value(
    payload: &[u8],
    round: Round,
    from: PartyId,
) -> Result<[u8; HASH_BYTES], ProtocolError> {
    payload
        .try_into()
        .map_err(|_| ProtocolError::Malformed { round, from })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The entry context, and with it the commitment and the sid derived from it, binds the
    /// parameter set, the committee `(n, T)` (whose ids are `1..=n`, checked by the entry) and
    /// the signing set: an entry made under one configuration has another sid under any other.
    #[test]
    fn the_entry_context_binds_level_committee_and_signing_set() {
        let pk = [7u8; 1952];
        let base = entry_context(&pk, "ML-DSA-65", (5, 3), 4, &[1, 2, 3]);
        let others = [
            entry_context(&pk, "ML-DSA-87", (5, 3), 4, &[1, 2, 3]),
            entry_context(&pk, "ML-DSA-65", (6, 3), 4, &[1, 2, 3]),
            entry_context(&pk, "ML-DSA-65", (5, 2), 4, &[1, 2, 3]),
            entry_context(&pk, "ML-DSA-65", (5, 3), 4, &[1, 2, 4]),
            entry_context(&pk, "ML-DSA-65", (5, 3), 5, &[1, 2, 3]),
        ];
        for other in others {
            assert_ne!(other, base);
            assert_ne!(
                sid_from_commitment(&commitment(&other, &[0; HASH_BYTES])),
                sid_from_commitment(&commitment(&base, &[0; HASH_BYTES]))
            );
        }
    }

    #[test]
    fn the_level_name_must_be_the_parameter_set() {
        use talus_core::level::{MlDsa65, MlDsa87};
        assert_eq!(check_level_name::<MlDsa65>("ML-DSA-65"), Ok(()));
        assert!(matches!(
            check_level_name::<MlDsa87>("ML-DSA-65"),
            Err(ProtocolError::Unsupported(_))
        ));
    }
}

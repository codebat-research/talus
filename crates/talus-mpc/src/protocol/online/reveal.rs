//! Acceptance of Round-1 reveals for one member and one entry.
//!
//! **What.** [`RevealSet`] collects the reveals a member receives and decides which it
//! accepts; [`RevealReject`] says why one was not accepted.
//!
//! **How to use.** Round 1 creates one set per member and entry, offers the member's own
//! reveal and then each received one (with the transport-authenticated sender), and asks
//! [`RevealSet::complete`] for the rows of the whole signing set.
//!
//! **How it works.** A reveal is accepted only if, in this order: the session has not been
//! aborted; the sender is in the signing set and a holder of a leaf; it is the sender's first
//! accepted reveal; the row has the committed length; its session id and `mu` are this
//! member's own; its context prefix is the entry's; and `commit_row(sender, row, salt)` equals
//! the sender's leaf. A leaf mismatch aborts the session: nothing more is accepted and the
//! set never completes. Every other rejection only ignores that reveal. The rows feed the
//! challenge only when every member of the signing set has an accepted reveal.

use std::collections::BTreeMap;

use super::messages::{RowReveal, MU_BYTES};
use crate::nonce_ledger::Sid;
use crate::protocol::entry::HASH_BYTES;
use crate::w1_sharing_commit::commit_row;
use talus_core::sharing::PartyId;

/// An accepted row: the sender, its row (with the context prefix) and the salt of its leaf.
pub(super) type RevealedRow = (PartyId, Vec<u8>, [u8; HASH_BYTES]);

/// Why a received reveal was not accepted. It is ignored, and it never feeds the challenge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RevealReject {
    /// The session already ended on a leaf mismatch; nothing more is accepted.
    SessionAborted,
    /// A peer's reveal arrived on this member's own id.
    SelfSender,
    /// The sender is not in the signing set.
    NotInQuorum(PartyId),
    /// The sender holds no leaf.
    NotAHolder(PartyId),
    /// The sender already has an accepted reveal.
    Duplicate(PartyId),
    /// The row does not have the committed length.
    BadLength {
        /// The received length.
        got: usize,
        /// The committed length.
        want: usize,
    },
    /// The session id is not this member's.
    BadSid,
    /// The `mu` is not this member's.
    BadMu,
    /// The context prefix of the row is not the entry's.
    BadCtx,
    /// The row and salt do not open the sender's leaf.
    LeafMismatch(PartyId),
}

/// What one member knows about the entry when it checks reveals.
pub(super) struct RevealSet<'e> {
    me: PartyId,
    sid: Sid,
    mu: [u8; MU_BYTES],
    context: &'e [u8; HASH_BYTES],
    row_length: usize,
    holders: &'e [PartyId],
    roster: &'e [[u8; HASH_BYTES]],
    quorum: &'e [PartyId],
    accepted: BTreeMap<PartyId, (Vec<u8>, [u8; HASH_BYTES])>,
    /// Every rejected reveal, in the order offered.
    pub(super) rejected: Vec<(PartyId, RevealReject)>,
    /// The first leaf mismatch, which ended the session.
    pub(super) aborted: Option<(PartyId, RevealReject)>,
}

/// The entry-side inputs of a [`RevealSet`].
pub(super) struct Committed<'e> {
    pub(super) sid: Sid,
    pub(super) context: &'e [u8; HASH_BYTES],
    pub(super) row_length: usize,
    pub(super) holders: &'e [PartyId],
    pub(super) roster: &'e [[u8; HASH_BYTES]],
    pub(super) quorum: &'e [PartyId],
}

impl<'e> RevealSet<'e> {
    /// An empty set for member `me` with its own `mu`.
    pub(super) fn new(me: PartyId, mu: [u8; MU_BYTES], committed: Committed<'e>) -> Self {
        RevealSet {
            me,
            sid: committed.sid,
            mu,
            context: committed.context,
            row_length: committed.row_length,
            holders: committed.holders,
            roster: committed.roster,
            quorum: committed.quorum,
            accepted: BTreeMap::new(),
            rejected: Vec::new(),
            aborted: None,
        }
    }

    /// Offers this member's own reveal, checked by the same rules.
    pub(super) fn offer_own(&mut self, reveal: &RowReveal) -> Result<(), RevealReject> {
        let me = self.me;
        let checked = self.validate(me, reveal);
        self.record(me, checked, reveal)
    }

    /// Offers a peer's reveal; `sender` is the transport-authenticated id.
    pub(super) fn offer(
        &mut self,
        sender: PartyId,
        reveal: &RowReveal,
    ) -> Result<(), RevealReject> {
        let checked = if sender == self.me {
            Err(RevealReject::SelfSender)
        } else {
            self.validate(sender, reveal)
        };
        self.record(sender, checked, reveal)
    }

    /// The members of the signing set without an accepted reveal.
    pub(super) fn missing(&self) -> Vec<PartyId> {
        self.quorum
            .iter()
            .copied()
            .filter(|j| !self.accepted.contains_key(j))
            .collect()
    }

    /// The accepted rows `(id, row, salt)` in id order, only when the session was not aborted
    /// and every member of the signing set has an accepted reveal.
    pub(super) fn complete(&self) -> Option<Vec<RevealedRow>> {
        if self.aborted.is_some() || !self.missing().is_empty() {
            return None;
        }
        let mut rows: Vec<_> = self
            .quorum
            .iter()
            .map(|j| {
                let (row, salt) = &self.accepted[j];
                (*j, row.clone(), *salt)
            })
            .collect();
        rows.sort_by_key(|r| r.0);
        Some(rows)
    }

    /// The checks of the module documentation, in order.
    fn validate(&self, sender: PartyId, reveal: &RowReveal) -> Result<(), RevealReject> {
        if self.aborted.is_some() {
            return Err(RevealReject::SessionAborted);
        }
        if !self.quorum.contains(&sender) {
            return Err(RevealReject::NotInQuorum(sender));
        }
        let position = self
            .holders
            .iter()
            .position(|&h| h == sender)
            .filter(|&p| p < self.roster.len())
            .ok_or(RevealReject::NotAHolder(sender))?;
        if self.accepted.contains_key(&sender) {
            return Err(RevealReject::Duplicate(sender));
        }
        self.validate_content(sender, position, reveal)
    }

    /// The checks on the content of the reveal.
    fn validate_content(
        &self,
        sender: PartyId,
        position: usize,
        reveal: &RowReveal,
    ) -> Result<(), RevealReject> {
        let row = &reveal.row;
        if row.len() != self.row_length {
            return Err(RevealReject::BadLength {
                got: row.len(),
                want: self.row_length,
            });
        }
        if reveal.sid != self.sid {
            return Err(RevealReject::BadSid);
        }
        if reveal.mu != self.mu {
            return Err(RevealReject::BadMu);
        }
        if row[..HASH_BYTES] != self.context[..] {
            return Err(RevealReject::BadCtx);
        }
        if commit_row(sender, row, &reveal.salt) != self.roster[position] {
            return Err(RevealReject::LeafMismatch(sender));
        }
        Ok(())
    }

    /// Records the result of a check; a leaf mismatch aborts the session.
    fn record(
        &mut self,
        sender: PartyId,
        checked: Result<(), RevealReject>,
        reveal: &RowReveal,
    ) -> Result<(), RevealReject> {
        match checked {
            Ok(()) => {
                self.accepted
                    .insert(sender, (reveal.row.clone(), reveal.salt));
                Ok(())
            }
            Err(e) => {
                if matches!(e, RevealReject::LeafMismatch(_)) && self.aborted.is_none() {
                    self.aborted = Some((sender, e.clone()));
                }
                self.rejected.push((sender, e.clone()));
                Err(e)
            }
        }
    }
}

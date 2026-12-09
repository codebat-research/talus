//! Local controls of the allocator: before any material is consumed, each refusal rule is
//! exercised once and its result reported.
//!
//! **What.** [`run`] asks the allocator for allocations it must refuse (a repeated phase, a
//! slice beyond the bank, another party's point, another entry or attempt, an absent bank, a
//! late write) and for a reused index of a one-triple bank, for GF(2^8) triples, daBits and F_q
//! triples, and returns whether each was refused as it must be ([`Controls`]). Its `Display` is
//! the `alloc_controls[...]` field of the networked run's result line.
//!
//! **How to use.** Call it once, right after [`super::Allocator::new`], with the sizes of the
//! main bank's GF(2^8) and F_q parts. It needs no network. It leaves two phases allocated with
//! zero material (`ctl_probe`, `ctl_qprobe`); every other control is refused and changes
//! nothing.
//!
//! **How it works.** Each control is one call whose expected answer is known: the first
//! zero-count allocation of a phase succeeds and the second is a replay; one more than the
//! bank holds is a shortage; the point after the own point, the attempt before the current
//! one, the entry with its lowest bit flipped and bank 9 are refused. A value is `true` when the
//! answer was the expected one.

use super::{Allocator, Bank, Caller};

/// A bank id that no run has (the main bank, the reserve and a few refill banks are below it).
/// Source: the networked run's control.
const ABSENT_BANK: usize = 9;

/// The results of the controls; `true` means the rule held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Controls {
    /// A GF(2^8) phase is allocated once, then refused.
    pub phase_replay: bool,
    /// One GF(2^8) triple more than the main bank holds is refused.
    pub shortage: bool,
    /// daBits for another party's point are refused.
    pub wrong_point: bool,
    /// A taken GF(2^8) triple index is refused the second time.
    pub reuse: bool,
    /// A write into a frozen bank is refused.
    pub late_write: bool,
    /// The previous attempt is refused.
    pub stale_attempt: bool,
    /// Another entry is refused.
    pub wrong_entry: bool,
    /// An absent bank is refused.
    pub absent_bank: bool,
    /// An F_q phase is allocated once, then refused.
    pub q_replay: bool,
    /// One F_q triple more than the main bank holds is refused.
    pub q_shortage: bool,
    /// F_q triples for another entry or the previous attempt are refused.
    pub q_ctx: bool,
    /// F_q triples for another party's point are refused.
    pub q_point: bool,
}

impl std::fmt::Display for Controls {
    /// `alloc_controls[phase_replay=... q_point=...]`, the networked run's field.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "alloc_controls[phase_replay={} shortage={} wrong_point={} reuse={} late_write={} stale_attempt={} wrong_entry={} absent_bank={} q_replay={} q_shortage={} q_ctx={} q_point={}]",
            self.phase_replay,
            self.shortage,
            self.wrong_point,
            self.reuse,
            self.late_write,
            self.stale_attempt,
            self.wrong_entry,
            self.absent_bank,
            self.q_replay,
            self.q_shortage,
            self.q_ctx,
            self.q_point
        )
    }
}

/// Runs the controls on `allocator`, whose main bank holds `gf_count` GF(2^8) triples and
/// `fq_count` F_q triples; see the module documentation.
pub fn run(allocator: &mut Allocator, gf_count: usize, fq_count: usize) -> Controls {
    let current = allocator.current();
    let me = allocator.point();
    let other_point = me.wrapping_add(1);
    let previous = Caller {
        entry: current.entry,
        attempt: current.attempt.wrapping_sub(1),
    };
    let other_entry = Caller {
        entry: current.entry ^ 1,
        attempt: current.attempt,
    };
    let al = allocator;
    let phase_replay = al.gf_triples(current, 0, "ctl_probe", me, 0).is_ok()
        && al.gf_triples(current, 0, "ctl_probe", me, 0).is_err();
    let shortage = al
        .gf_triples(current, 0, "ctl_short", me, gf_count + 1)
        .is_err();
    let wrong_point = al.dabits(current, 0, "ctl_point", other_point, 1).is_err();
    let reuse = {
        let mut bank = Bank::new(vec![(0, 0, 0)], vec![]);
        bank.take_gf(0).is_ok() && bank.take_gf(0).is_err()
    };
    let late_write = al.write(0, 0).is_err();
    let stale_attempt = al.gf_triples(previous, 0, "ctl_stale", me, 1).is_err();
    let wrong_entry = al.gf_triples(other_entry, 0, "ctl_ctx", me, 1).is_err();
    let absent_bank = al
        .gf_triples(current, ABSENT_BANK, "ctl_bank", me, 1)
        .is_err();
    let q_replay = al.fq_triples(current, 0, "ctl_qprobe", me, 0).is_ok()
        && al.fq_triples(current, 0, "ctl_qprobe", me, 0).is_err();
    let q_shortage = al
        .fq_triples(current, 0, "ctl_qshort", me, fq_count + 1)
        .is_err();
    let q_ctx = al.fq_triples(other_entry, 0, "ctl_qctx", me, 1).is_err()
        && al.fq_triples(previous, 0, "ctl_qstale", me, 1).is_err();
    let q_point = al
        .fq_triples(current, 0, "ctl_qpoint", other_point, 1)
        .is_err();
    Controls {
        phase_replay,
        shortage,
        wrong_point,
        reuse,
        late_write,
        stale_attempt,
        wrong_entry,
        absent_bank,
        q_replay,
        q_shortage,
        q_ctx,
        q_point,
    }
}

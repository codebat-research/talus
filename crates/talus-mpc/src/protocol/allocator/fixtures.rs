//! Test fixtures of the networked harness for the allocator (`--alloc-cheat`): each puts the
//! allocator in a state in which a later allocation of the run must be refused.
//!
//! **What.** [`Fixture`] lists them: a main bank one GF(2^8) or F_q triple short, phases marked
//! as allocated before the run, another party's evaluation point, a later attempt. [`apply`]
//! puts one into effect.
//!
//! **How to use.** Test runs only (the networked binary refuses them under the `os-model`
//! profile). Apply the fixture after [`super::controls::run`] and before the first allocation
//! of the run; the negative matrix (`docs/NEGATIVE_TESTS.md`, cases `alloc ...`) checks which
//! refusal each one causes.
//!
//! **How it works.** A fixture changes the allocator's state directly; no allocation rule has a
//! test branch. The refusals then come from the ordinary checks of [`super::Allocator`].

use super::{Allocator, Caller};

/// A test fixture; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fixture {
    /// Bank 0 keeps only its first `keep` GF(2^8) triples (`short`; the networked run passes
    /// the planned count minus one, wrapping, so an empty GF part stays empty).
    TruncateGf {
        /// The triples kept.
        keep: usize,
    },
    /// Bank 0 loses its last F_q triple (`qshort`).
    DropLastFq,
    /// The phases are marked as allocated in bank 0 for the current entry and attempt
    /// (`replay`).
    Allocated {
        /// The phase names.
        phases: Vec<String>,
    },
    /// The allocator's own evaluation point becomes `point` (`point`).
    OwnPoint {
        /// The new point.
        point: u8,
    },
    /// The allocator serves `attempt` instead of the current attempt (`stale`).
    Attempt {
        /// The new attempt.
        attempt: u64,
    },
}

impl Fixture {
    /// The fixture of the networked run's switch `--alloc-cheat <name>`, or `None` for `none`
    /// (and for an unknown name, which the caller refuses). `planned_gf` is the main bank's
    /// planned GF(2^8) count, `point` this party's point, `attempt` the current attempt and
    /// `committee_size` the committee's size: `short` keeps `planned_gf - 1` triples (wrapping,
    /// so an empty GF part stays empty), `replay` marks the first phases of the nonce checks
    /// (`dp_range_w0`, `nq_bitness`), `qshort` drops the last F_q triple, `point` uses the next
    /// party's point (cyclically) and `stale` the next attempt.
    pub fn from_switch(
        name: &str,
        planned_gf: usize,
        point: u8,
        attempt: u64,
        committee_size: usize,
    ) -> Option<Fixture> {
        let next_point = (point as usize % committee_size + 1) as u8;
        match name {
            "short" => Some(Fixture::TruncateGf {
                keep: planned_gf.wrapping_sub(1),
            }),
            "replay" => Some(Fixture::Allocated {
                phases: vec!["dp_range_w0".into(), "nq_bitness".into()],
            }),
            "qshort" => Some(Fixture::DropLastFq),
            "point" => Some(Fixture::OwnPoint { point: next_point }),
            "stale" => Some(Fixture::Attempt {
                attempt: attempt + 1,
            }),
            _ => None,
        }
    }

    /// The switch names [`Fixture::from_switch`] knows, `none` included.
    pub const SWITCHES: [&'static str; 6] = ["none", "short", "replay", "qshort", "point", "stale"];
}

/// Puts `fixture` into effect on `allocator`; see the module documentation.
pub fn apply(allocator: &mut Allocator, fixture: &Fixture) {
    match fixture {
        Fixture::TruncateGf { keep } => {
            let bank = &mut allocator.banks[0];
            bank.gf.truncate(*keep);
            bank.gf_used.truncate(*keep);
        }
        Fixture::DropLastFq => {
            let bank = &mut allocator.banks[0];
            let keep = bank.fq.len().saturating_sub(1);
            bank.fq.truncate(keep);
            bank.fq_used.truncate(keep);
        }
        Fixture::Allocated { phases } => {
            for phase in phases {
                let key = allocator.key(0, phase);
                allocator.phases.insert(key);
            }
        }
        Fixture::OwnPoint { point } => allocator.point = *point,
        Fixture::Attempt { attempt } => {
            let entry = allocator.current.entry;
            allocator.current = Caller {
                entry,
                attempt: *attempt,
            };
        }
    }
}

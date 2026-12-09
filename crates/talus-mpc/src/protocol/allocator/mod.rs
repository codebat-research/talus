//! The allocator of preprocessing material: every slice of a generated bank is handed out once,
//! bound to the entry, attempt, bank, phase and evaluation point it is used for (paper:
//! protocol, preprocessing; one use of each preprocessed value).
//!
//! **What.** An [`Allocator`] holds this party's verified banks (GF(2^8) triples, daBits and
//! F_q triples from [`super::bank`]) for one entry and attempt, and hands out consecutive slices
//! of them to the steps that consume them. It refuses a second allocation for the same phase, a
//! slice beyond the bank, a request for another party's evaluation point, another entry or
//! attempt, a bank that does not exist, any allocation after it was sealed, and any reuse of an
//! index. [`sizing`] says how much material the main bank needs, [`refill`] how more is
//! generated during a run, [`controls`] checks the refusals locally before a run, and
//! [`fixtures`] holds the test fixtures of the networked harness.
//!
//! **How to use.** Build it with [`Allocator::new`] from the banks generated for the entry
//! (bank 0 is the main bank). Each consuming step asks [`Allocator::gf_triples`],
//! [`Allocator::dabits`] or [`Allocator::fq_triples`] with the caller's [`Caller`] (entry and
//! attempt as the consuming code sees them), the bank, a phase name unique within the run, its
//! own evaluation point and the count. Refill banks are added with
//! [`Allocator::add_refill_bank`] (bank id = mask round) and fresh F_q banks with
//! [`Allocator::add_fq_bank`]. Before the one-use ledger consumes the entry, the caller seals
//! the allocator ([`Allocator::seal`]); after that every allocation fails. Every failure is an
//! [`AllocError`] whose text is the networked run's.
//!
//! **How it works.** Each bank keeps a cursor per kind of material and a consumed flag per
//! index; a slice moves the cursor and sets the flags, and a set flag is never cleared, so an
//! index is handed out at most once even if a cursor were wrong. Phases are keyed by
//! `entry|attempt|b<bank>|<phase>`, so a phase name can be used once per bank and attempt. The
//! allocator is in memory only; it is not crash-durable (the durable one-use rule is the
//! ledger's, `crate::durable_ledger`).

pub mod controls;
pub mod fixtures;
pub mod refill;
pub mod sizing;

use std::collections::HashSet;

use super::bank::{DaBit, FqTriple, GfTriple};

/// The entry and attempt as the consuming code sees them; an allocation is refused unless they
/// are the allocator's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caller {
    /// The entry index.
    pub entry: u64,
    /// The attempt number within the entry.
    pub attempt: u64,
}

/// Why an allocation (or a change of the allocator) was refused. The `Display` text is the
/// networked run's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AllocError {
    /// The allocator is sealed (its entry is bound to the ledger).
    Sealed,
    /// The caller's entry or attempt is not the allocator's.
    StaleCaller {
        /// The caller's view.
        caller: Caller,
        /// The allocator's own entry and attempt.
        current: Caller,
    },
    /// The evaluation point is not this party's.
    WrongPoint {
        /// The point asked for.
        point: u8,
        /// This party's point.
        own: u8,
    },
    /// No bank with this id.
    AbsentBank(usize),
    /// The phase was allocated before (its key).
    Replay(String),
    /// Not enough GF(2^8) triples left in the bank.
    GfShortage {
        /// The bank.
        bank: usize,
        /// The count asked for.
        requested: usize,
        /// The count left.
        left: usize,
    },
    /// Not enough daBits left in the bank.
    DabitShortage {
        /// The bank.
        bank: usize,
        /// The count asked for.
        requested: usize,
        /// The count left.
        left: usize,
    },
    /// Not enough F_q triples left in the bank.
    FqShortage {
        /// The bank.
        bank: usize,
        /// The count asked for.
        requested: usize,
        /// The count left.
        left: usize,
    },
    /// An index outside the bank.
    OutsideBank(usize),
    /// A GF(2^8) triple index handed out before.
    GfReused(usize),
    /// A daBit index handed out before.
    DabitReused(usize),
    /// An F_q triple index handed out before.
    FqReused(usize),
    /// A write into a bank after it was frozen.
    LateWrite,
    /// A refill bank whose id is not the next one, or one added after the seal.
    RefillOutOfOrder(usize),
    /// A fresh F_q bank added after the seal.
    FqBankAfterSeal,
    /// The seal names another entry or attempt.
    SealMismatch,
    /// Generating a fresh bank failed (the generation's text).
    Generation(String),
}

impl std::fmt::Display for AllocError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Sealed => write!(f, "allocator: sealed (entry already bound to the ledger); allocation refused"),
            Self::StaleCaller { caller, current } => write!(
                f,
                "allocator: context (entry {}, attempt {}) != current ({}, {}): stale attempt or context mismatch refused",
                caller.entry, caller.attempt, current.entry, current.attempt
            ),
            Self::WrongPoint { point, own } => write!(f, "allocator: point {point} != own point {own}"),
            Self::AbsentBank(bank) => write!(f, "allocator: bank {bank} absent"),
            Self::Replay(key) => write!(f, "allocator: phase {key} already allocated (replay refused)"),
            Self::GfShortage { bank, requested, left } => {
                write!(f, "allocator: GF shortage in bank {bank} ({requested} requested, {left} left)")
            }
            Self::DabitShortage { bank, requested, left } => {
                write!(f, "allocator: daBit shortage in bank {bank} ({requested} requested, {left} left)")
            }
            Self::FqShortage { bank, requested, left } => {
                write!(f, "allocator: F_q triple shortage in bank {bank} ({requested} requested, {left} left)")
            }
            Self::OutsideBank(i) => write!(f, "index {i} outside bank"),
            Self::GfReused(i) => write!(f, "allocator: GF index {i} reused"),
            Self::DabitReused(i) => write!(f, "allocator: daBit index {i} reused"),
            Self::FqReused(i) => write!(f, "allocator: F_q triple index {i} reused"),
            Self::LateWrite => write!(f, "allocator: late write refused"),
            Self::RefillOutOfOrder(bank) => write!(f, "refill bank {bank} out of order or after seal"),
            Self::FqBankAfterSeal => write!(f, "q fallback bank after seal"),
            Self::SealMismatch => write!(f, "seal: entry/attempt mismatch"),
            Self::Generation(text) => write!(f, "{text}"),
        }
    }
}

impl std::error::Error for AllocError {}

/// One bank of verified material with its cursors and consumed flags.
///
/// **How to use.** [`Bank::new`] with the GF(2^8) triples and daBits of a generated bank,
/// [`Bank::with_fq`] to add its F_q triples; the [`Allocator`] hands out the slices.
#[derive(Clone, Debug, Default)]
pub struct Bank {
    gf: Vec<GfTriple>,
    da: Vec<DaBit>,
    fq: Vec<FqTriple>,
    gf_used: Vec<bool>,
    da_used: Vec<bool>,
    fq_used: Vec<bool>,
    gf_next: usize,
    da_next: usize,
    fq_next: usize,
}

impl Bank {
    /// A bank of GF(2^8) triples and daBits, nothing consumed, no F_q triples.
    pub fn new(gf: Vec<GfTriple>, da: Vec<DaBit>) -> Self {
        let gf_used = vec![false; gf.len()];
        let da_used = vec![false; da.len()];
        Bank {
            gf,
            da,
            gf_used,
            da_used,
            ..Bank::default()
        }
    }

    /// The same bank with `fq` as its F_q triples, nothing consumed.
    pub fn with_fq(mut self, fq: Vec<FqTriple>) -> Self {
        self.fq_used = vec![false; fq.len()];
        self.fq = fq;
        self
    }

    /// Takes GF(2^8) triple `i`; refused if it is outside the bank or was taken before.
    pub fn take_gf(&mut self, i: usize) -> Result<GfTriple, AllocError> {
        if i >= self.gf.len() {
            return Err(AllocError::OutsideBank(i));
        }
        if self.gf_used[i] {
            return Err(AllocError::GfReused(i));
        }
        self.gf_used[i] = true;
        Ok(self.gf[i])
    }

    /// `b<i>:gf=<used>/<len>,da=<used>/<len>,q=<used>/<len>` for the summary line.
    fn summary(&self, i: usize) -> String {
        format!(
            "b{i}:gf={}/{},da={}/{},q={}/{}",
            self.gf_next,
            self.gf.len(),
            self.da_next,
            self.da.len(),
            self.fq_next,
            self.fq.len()
        )
    }
}

/// This party's allocator for one entry and attempt; see the module documentation.
#[derive(Clone, Debug)]
pub struct Allocator {
    point: u8,
    current: Caller,
    banks: Vec<Bank>,
    phases: HashSet<String>,
    sealed: bool,
    frozen: bool,
    log: Vec<String>,
    reserve_bank: usize,
    fresh_banks: usize,
}

impl Allocator {
    /// The allocator of the party with evaluation point `point` for `current`, holding `banks`
    /// (bank 0 is the main bank). The banks are frozen: their contents cannot be changed.
    pub fn new(point: u8, current: Caller, banks: Vec<Bank>) -> Self {
        Allocator {
            point,
            current,
            banks,
            phases: HashSet::new(),
            sealed: false,
            frozen: true,
            log: Vec::new(),
            reserve_bank: 0,
            fresh_banks: 0,
        }
    }

    /// The same allocator with bank `bank` as the reserve of F_q triples
    /// (`refill::take_fq_triples` takes reserve slices from it first).
    pub fn with_reserve_bank(mut self, bank: usize) -> Self {
        self.reserve_bank = bank;
        self
    }

    /// The key of `phase` in `bank` for the current entry and attempt.
    fn key(&self, bank: usize, phase: &str) -> String {
        format!(
            "{}|{}|b{}|{}",
            self.current.entry, self.current.attempt, bank, phase
        )
    }

    /// The checks every allocation passes first, in the networked run's order; the phase key.
    fn admit(
        &self,
        caller: Caller,
        bank: usize,
        phase: &str,
        point: u8,
    ) -> Result<String, AllocError> {
        if self.sealed {
            return Err(AllocError::Sealed);
        }
        if caller != self.current {
            return Err(AllocError::StaleCaller {
                caller,
                current: self.current,
            });
        }
        if point != self.point {
            return Err(AllocError::WrongPoint {
                point,
                own: self.point,
            });
        }
        if bank >= self.banks.len() {
            return Err(AllocError::AbsentBank(bank));
        }
        let key = self.key(bank, phase);
        if self.phases.contains(&key) {
            return Err(AllocError::Replay(key));
        }
        Ok(key)
    }

    /// The next `count` GF(2^8) triples of `bank` for `phase`.
    pub fn gf_triples(
        &mut self,
        caller: Caller,
        bank: usize,
        phase: &str,
        point: u8,
        count: usize,
    ) -> Result<Vec<GfTriple>, AllocError> {
        let key = self.admit(caller, bank, phase, point)?;
        let b = &mut self.banks[bank];
        let left = b.gf.len() - b.gf_next;
        if count > left {
            return Err(AllocError::GfShortage {
                bank,
                requested: count,
                left,
            });
        }
        self.phases.insert(key.clone());
        let first = b.gf_next;
        b.gf_next += count;
        let mut out = Vec::with_capacity(count);
        for i in first..first + count {
            out.push(b.take_gf(i)?);
        }
        self.log
            .push(format!("{key}:gf[{first}..{})", first + count));
        Ok(out)
    }

    /// The next `count` daBits of `bank` for `phase`: their binary and their F_q shares.
    pub fn dabits(
        &mut self,
        caller: Caller,
        bank: usize,
        phase: &str,
        point: u8,
        count: usize,
    ) -> Result<(Vec<u8>, Vec<u32>), AllocError> {
        let key = self.admit(caller, bank, phase, point)?;
        let b = &mut self.banks[bank];
        let left = b.da.len() - b.da_next;
        if count > left {
            return Err(AllocError::DabitShortage {
                bank,
                requested: count,
                left,
            });
        }
        self.phases.insert(key.clone());
        let first = b.da_next;
        b.da_next += count;
        let mut binary = Vec::with_capacity(count);
        let mut field = Vec::with_capacity(count);
        for i in first..first + count {
            if b.da_used[i] {
                return Err(AllocError::DabitReused(i));
            }
            b.da_used[i] = true;
            binary.push(b.da[i].0);
            field.push(b.da[i].1);
        }
        self.log
            .push(format!("{key}:da[{first}..{})", first + count));
        Ok((binary, field))
    }

    /// The next `count` F_q triples of `bank` for `phase`.
    pub fn fq_triples(
        &mut self,
        caller: Caller,
        bank: usize,
        phase: &str,
        point: u8,
        count: usize,
    ) -> Result<Vec<FqTriple>, AllocError> {
        let key = self.admit(caller, bank, phase, point)?;
        let b = &mut self.banks[bank];
        let left = b.fq.len() - b.fq_next;
        if count > left {
            return Err(AllocError::FqShortage {
                bank,
                requested: count,
                left,
            });
        }
        self.phases.insert(key.clone());
        let first = b.fq_next;
        b.fq_next += count;
        let mut out = Vec::with_capacity(count);
        for i in first..first + count {
            if b.fq_used[i] {
                return Err(AllocError::FqReused(i));
            }
            b.fq_used[i] = true;
            out.push(b.fq[i]);
        }
        self.log
            .push(format!("{key}:q[{first}..{})", first + count));
        Ok(out)
    }

    /// Adds a fresh refill bank of GF(2^8) triples and daBits as bank `bank`, which must be the
    /// next id (bank id = mask round), before the seal. Earlier spares are never reused.
    pub fn add_refill_bank(
        &mut self,
        bank: usize,
        gf: Vec<GfTriple>,
        da: Vec<DaBit>,
    ) -> Result<(), AllocError> {
        if self.sealed || bank != self.banks.len() {
            return Err(AllocError::RefillOutOfOrder(bank));
        }
        self.banks.push(Bank::new(gf, da));
        Ok(())
    }

    /// Adds a fresh bank of F_q triples before the seal; its id.
    pub fn add_fq_bank(&mut self, fq: Vec<FqTriple>) -> Result<usize, AllocError> {
        if self.sealed {
            return Err(AllocError::FqBankAfterSeal);
        }
        self.banks
            .push(Bank::new(Vec::new(), Vec::new()).with_fq(fq));
        Ok(self.banks.len() - 1)
    }

    /// Changes a bank's content; always refused, since the banks are frozen once the allocator
    /// holds them (the late-write control of [`controls`]).
    pub fn write(&mut self, bank: usize, i: usize) -> Result<(), AllocError> {
        if self.frozen {
            return Err(AllocError::LateWrite);
        }
        self.banks[bank].gf[i].0 ^= 1;
        Ok(())
    }

    /// Binds the consumed banks to `caller` and seals the allocator; the summary line. The
    /// caller does this before its one-use ledger consumes the entry.
    pub fn seal(&mut self, caller: Caller) -> Result<String, AllocError> {
        if caller != self.current {
            return Err(AllocError::SealMismatch);
        }
        self.sealed = true;
        Ok(self.summary())
    }

    /// `entry=<e> attempt=<a> phases=<count> b0:...,b1:...`: what was consumed, per bank.
    pub fn summary(&self) -> String {
        let banks: Vec<String> = self
            .banks
            .iter()
            .enumerate()
            .map(|(i, b)| b.summary(i))
            .collect();
        format!(
            "entry={} attempt={} phases={} {}",
            self.current.entry,
            self.current.attempt,
            self.phases.len(),
            banks.join(",")
        )
    }

    /// Whether the allocator is sealed ([`Allocator::seal`]): every further allocation is then
    /// refused with [`AllocError::Sealed`].
    pub fn is_sealed(&self) -> bool {
        self.sealed
    }

    /// Every allocation so far, `<key>:<kind>[<first>..<end>)`, in order.
    pub fn log(&self) -> &[String] {
        &self.log
    }

    /// This party's evaluation point.
    pub fn point(&self) -> u8 {
        self.point
    }

    /// The entry and attempt the allocator serves.
    pub fn current(&self) -> Caller {
        self.current
    }
}

#[cfg(test)]
mod tests;

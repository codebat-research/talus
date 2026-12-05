//! Communication-cost counters for the real preprocess.
//!
//! The single-process reference can't measure distributed latency, but it CAN count
//! the operations that drive it: each authenticated Beaver AND (`authenticated_and`,
//! the gate `bit_gt` and the CEF are built from) and each GRR AND (`boolean::band`)
//! costs a network opening; each VSS-deal / `F_Open` moves shares. Counting them per
//! nonce, times the per-op message size and the round depth, projects the real
//! LAN/WAN latency. NOTE: `bit_gt` uses the AUTHENTICATED Beaver gate, not
//! `boolean::band`, so on the current preprocess path `grr_ands` reads 0 (`band` has
//! no live caller — the boolean AND everywhere is `authenticated_and`).
//!
//! Thread-local (the reference runs single-threaded), zero cost unless read.

use std::cell::RefCell;

#[derive(Clone, Copy, Debug, Default)]
pub struct CommStats {
    /// Authenticated Beaver ANDs (CEF gates); each = 2 one-bit openings online.
    pub auth_ands: u64,
    /// GRR ANDs (`boolean::band`); each = one re-sharing round. Currently 0 on the
    /// preprocess path — `bit_gt`/CEF use `authenticated_and`, not `band`.
    pub grr_ands: u64,
    /// One-bit boolean openings (`bopen` / `bopen_checked`).
    pub bit_opens: u64,
    /// Coefficient-vector VSS deals (`share_coeffs`): counts coefficients dealt.
    pub vss_coeffs: u64,
    /// `Z_q` coefficient reconstructions (`open_coeffs` / checked): counts coeffs.
    pub coeff_opens: u64,
}

thread_local! {
    static STATS: RefCell<CommStats> = const { RefCell::new(CommStats {
        auth_ands: 0, grr_ands: 0, bit_opens: 0, vss_coeffs: 0, coeff_opens: 0,
    }) };
}

pub fn reset() {
    STATS.with(|s| *s.borrow_mut() = CommStats::default());
}

pub fn snapshot() -> CommStats {
    STATS.with(|s| *s.borrow())
}

#[inline]
pub(crate) fn add_auth_and() {
    STATS.with(|s| s.borrow_mut().auth_ands += 1);
}
#[inline]
pub(crate) fn add_grr_and() {
    STATS.with(|s| s.borrow_mut().grr_ands += 1);
}
#[inline]
pub(crate) fn add_bit_opens(n: u64) {
    STATS.with(|s| s.borrow_mut().bit_opens += n);
}
#[inline]
pub(crate) fn add_vss_coeffs(n: u64) {
    STATS.with(|s| s.borrow_mut().vss_coeffs += n);
}
#[inline]
pub(crate) fn add_coeff_opens(n: u64) {
    STATS.with(|s| s.borrow_mut().coeff_opens += n);
}

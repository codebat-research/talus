//! Shared helpers for the networked integration tests.

use std::net::TcpListener;

/// Returns a port base `b` in `lo..hi` such that every port in `b .. b + span` can be bound on
/// 127.0.0.1 at the time of the call. The first candidate is derived from the process id, so
/// concurrent test binaries start at different places; candidates that hit a busy port or an
/// OS-reserved range (for example a Windows excluded port range, which fails with os error
/// 10013) are skipped. The ports are released before returning, so a race with another process
/// remains possible but is unlikely.
pub fn free_port_base(lo: u16, hi: u16, span: u16) -> u16 {
    let (lo, hi, span) = (lo as u32, hi as u32, span as u32);
    assert!(span >= 1 && hi > lo + span, "invalid port window");
    let width = hi - lo - span;
    let mut off = std::process::id() % width;
    for _ in 0..=width / span {
        let base = lo + off;
        if (0..span).all(|i| TcpListener::bind(("127.0.0.1", (base + i) as u16)).is_ok()) {
            return base as u16;
        }
        off = (off + span) % width;
    }
    panic!("no bindable range of {span} ports in {lo}..{hi}");
}

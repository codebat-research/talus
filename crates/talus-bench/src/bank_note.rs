//! The result-line text of a bank generation run.
//!
//! **What.** [`bank_note`] formats a [`BankReport`] of `talus_mpc::protocol::bank::generate` as
//! the networked signing run prints it in its result line (`agg[...] q_export=... bitcheck=...
//! factory_instances[...] bits[...] gen_<stage>=<bytes>B/<ms>ms/<flights>fl ... gen_flights=...
//! chunk_frames_sent=... q_triples_used=...`), so that scripts and the golden transcript read
//! the same fields as before. [`fresh_note`] does the same for the counts of a fresh F_q triple
//! bank.
//!
//! **How to use.** Pass the report and the request it came from.
//!
//! **How it works.** Pure formatting; the field order and spelling are those of the result line.

use talus_mpc::protocol::bank::params::FACTORY_INSTANCE_MAX;
use talus_mpc::protocol::bank::{BankReport, BankRequest};

/// Milliseconds per second, for the stage timings.
const MS_PER_S: f64 = 1e3;

/// The aggregate-check and oracle prefix (empty if neither ran).
fn check_prefix(report: &BankReport) -> String {
    let mut out = String::new();
    if let Some(a) = &report.aggregate {
        out.push_str(&format!(
            "agg[D={},aggregate_ms={:.1},q_ok={},gf_ok={}] ",
            a.terms,
            a.seconds * MS_PER_S,
            a.q_ok,
            a.gf_ok
        ));
    }
    if let Some(o) = &report.oracle {
        out.push_str(&format!(
            "oracle[old_reject={},agg_reject={}] ",
            o.residual_reject, o.batch_reject
        ));
    }
    out
}

/// The result-line text of the bank generated for `request`.
pub fn bank_note(report: &BankReport, request: &BankRequest<'_>) -> String {
    let stages: Vec<String> = report
        .stages
        .iter()
        .map(|s| {
            format!(
                "gen_{}={}B/{:.1}ms/{}fl",
                s.name,
                s.bytes,
                s.seconds * MS_PER_S,
                s.flights
            )
        })
        .collect();
    format!(
        "{}q_export={} bitcheck={} factory_instances[q={},gf={},max_m={}] bits[M={},g={},O={},raw_per_supplier={},claim_B={}] {} gen_flights={} chunk_frames_sent={} q_triples_used={}",
        check_prefix(report),
        request.fq_triples,
        request.check.name(),
        report.fq_instances,
        report.gf_instances,
        FACTORY_INSTANCE_MAX,
        request.dabits,
        request.buckets.bucket_size,
        request.buckets.audited,
        report.raw_per_supplier,
        report.claim_bytes,
        stages.join(" "),
        report.flights,
        report.chunk_frames_sent,
        report.xor_triples_used
    )
}

/// The result-line text of a fresh F_q triple bank of `count` triples, generated in `instances`
/// factory instances over `flights` flights.
pub fn fresh_note(count: usize, instances: usize, flights: u64) -> String {
    format!("qfresh[m={count},instances={instances},flights={flights}]")
}

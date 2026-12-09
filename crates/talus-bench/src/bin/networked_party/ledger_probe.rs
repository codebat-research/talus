//! TEST: the no-GEN probe of the durable one-use ledger (`--ledger-probe open | consume`) and the
//! test writers of `--probe-fault` (`ProbeWriter`). It opens this member's durable ledger in a
//! single process, without the mesh, and consumes one entry with round 1's consume-before-reveal
//! gate; `docs/NEGATIVE_TESTS.md` ("Ledger probe") says what it is for.

use super::*;
use talus_mpc::durable_ledger::{DurableLedger, RecordWriter, SyncedWrite};
use talus_mpc::protocol::online::round1;

/// The record writer of `--probe-fault` (test faults of the durable ledger): `none` writes and
/// syncs; `persist-fail` fails after the tombstone was created; `kill-mid-write` writes half the
/// record, syncs and aborts the process; `kill-after-commit` aborts after a complete write.
struct ProbeWriter(String);

impl RecordWriter for ProbeWriter {
    fn persist(
        &mut self,
        file: &mut std::fs::File,
        record: &[u8],
    ) -> std::result::Result<(), String> {
        use std::io::Write;
        match self.0.as_str() {
            "persist-fail" => return Err("TEST injected writer failure after create".into()),
            "kill-mid-write" => {
                let _ = file.write_all(&record[..record.len() / 2]);
                let _ = file.sync_all();
                std::process::abort();
            }
            _ => {}
        }
        SyncedWrite.persist(file, record)?;
        if self.0 == "kill-after-commit" {
            std::process::abort();
        }
        Ok(())
    }
}

/// TEST: no-GEN probe of the durable ledger with round 1's consume-before-reveal gate.
pub(in super::super) fn ledger_probe<L: PartyLevel>(cli: &Cli, op: &str) -> Result<()> {
    let id = cli.id.ok_or_else(|| anyhow!("--id"))?;
    ensure!(
        [
            "none",
            "persist-fail",
            "kill-mid-write",
            "kill-after-commit"
        ]
        .contains(&cli.probe_fault.as_str()),
        "unknown --probe-fault"
    );
    ensure!(
        op == "open" || op == "consume",
        "--ledger-probe open | consume"
    );
    let msg = capture_message(cli.msg_file.as_ref().ok_or_else(|| anyhow!("--msg-file"))?)?;
    let root = cli
        .ledger_dir
        .clone()
        .ok_or_else(|| anyhow!("--ledger-dir"))?;
    let kc = ledger::unhex(cli.probe_key_ctx_hex.as_deref().unwrap_or(""), 32)
        .ok_or_else(|| anyhow!("--probe-key-ctx-hex"))?;
    let mut key_ctx = [0u8; 32];
    key_ctx.copy_from_slice(&kc);
    let mut l = match DurableLedger::open(
        &root,
        id,
        &key_ctx,
        Scheme::v1(committee::MAX_COMMITTEE_SIZE),
        ledger_cap::<L>(),
        Box::new(ProbeWriter(cli.probe_fault.clone())),
    ) {
        Ok(l) => l,
        Err(e) => {
            println!("PROBE party={id} open=REFUSED {e:?} rows_sent=0");
            return Ok(());
        }
    };
    println!("PROBE party={id} open=OK spent={}", l.spent_count());
    if op == "consume" {
        let sv = ledger::unhex(cli.probe_sid_hex.as_deref().unwrap_or(""), 32)
            .ok_or_else(|| anyhow!("--probe-sid-hex"))?;
        let mut sid = [0u8; 32];
        sid.copy_from_slice(&sv);
        let q: Vec<u32> = cli
            .probe_quorum
            .split(',')
            .map(|x| x.parse::<u32>())
            .collect::<std::result::Result<_, _>>()?;
        let mu = round1::message_digest(&key_ctx, &msg);
        let r = l.try_consume(&sid, &q, &q, &mu);
        // a member reveals only after its entry was consumed (protocol::online::round1)
        let rows = if r.is_ok() { 1 } else { 0 };
        println!("PROBE party={id} consume={r:?} rows_sent={rows}");
    }
    Ok(())
}

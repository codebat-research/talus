//! The durable one-use ledger: a member's record, on disk, of every entry it has consumed, so
//! that an entry is revealed at most once even across restarts (paper: protocol, one use of each
//! preprocessed nonce).
//!
//! **What.** A [`DurableLedger`] is one directory per (party, key context, scheme) holding one
//! tombstone file per consumed entry. [`DurableLedger::try_consume`] refuses an entry that is
//! spent, a request whose quorum differs from the bound signing set, and a full ledger;
//! otherwise it writes the tombstone and returns `Ok` only once the record is durable.
//! [`DurableLedger::open`] refuses (fails closed) on anything in the directory that is not the
//! lock or a complete, canonical, checksum-valid tombstone of this namespace. A tombstone whose
//! quorum is larger than the run's threshold (written by a committee with a larger `T` under the
//! same key) is loaded as spent, not refused ([`RECORD_MAX_QUORUM`]).
//!
//! **How to use.** Open it once per process with the ledger root, the party id, the key context,
//! the [`Scheme`], a cap and a [`RecordWriter`] ([`SyncedWrite`] outside tests); consume the
//! entry with [`DurableLedger::try_consume`] before revealing anything of it (round 1's
//! `EntryLedger`). Only one process may hold the ledger: a second open is [`OpenReject::Busy`],
//! and so is a lock left by a killed process, which is never removed automatically. Dropping
//! the ledger releases its own lock.
//!
//! The ledger is storage, so it lives outside `protocol` (which does no I/O); the protocol
//! offers entries to it through round 1's `EntryLedger` and the repeat request's `RepeatLedger`.
//!
//! **How it works.** A tombstone is created with `create_new`, which is atomic: from that
//! moment the entry is blocked, whatever happens to the write. The record is one line,
//! `TALUS-E2LEDGER v1 party=.. ns=.. sid=.. quorum=.. mu=.. chk=..`, whose checksum is a
//! SHAKE256 digest of the rest; it detects damage, it is not a MAC against whoever controls the
//! disk. Nothing is repaired, truncated, skipped or deleted. The namespace is derived from
//! trusted local values only (party, key context, scheme), never from a request.

use std::io::Write;
use std::path::{Path, PathBuf};

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

use crate::nonce_ledger::Sid;
use talus_core::sharing::PartyId;

/// The record's tag. Source: the networked harness's ledger format.
pub const RECORD_TAG: &str = "TALUS-E2LEDGER";
/// The record format's version. Source: as above.
pub const RECORD_VERSION: &str = "v1";
/// The name of the lock file in a ledger directory.
const LOCK_FILE: &str = "LOCK";
/// The suffix of a tombstone file (`<sid hex>.spent`).
const TOMBSTONE_SUFFIX: &str = ".spent";
/// Bytes of the namespace digest used in the directory name.
const DIRECTORY_NAMESPACE_BYTES: usize = 16;
/// Domain separation of the namespace, the checksum and the lock token.
const NAMESPACE_DOMAIN: &[u8] = b"TALUS-E2-ns-v1";
const CHECKSUM_DOMAIN: &[u8] = b"TALUS-E2-chk-v1";
const LOCK_DOMAIN: &[u8] = b"TALUS-E2-lock-v1";
/// Fields of a record before the checksum: tag, version, party, ns, sid, quorum, mu.
const RECORD_FIELDS: usize = 7;

/// The first namespace label of the ledger format v1: the text `ML-DSA-65`. Source: the networked
/// harness. A frozen label, not the parameter set of a run: the namespace binds the parameter set
/// through the key context (the encoded public keys of the three levels differ in length), so
/// every level and every committee of one key and party share one ledger.
pub const NAMESPACE_LABEL_LEVEL_V1: &str = "ML-DSA-65";

/// The second namespace label of the ledger format v1: the text `C5T3`. Source: the networked
/// harness (its committee of 5 with threshold 3). A frozen label, not the committee of a run:
/// splitting the namespace by committee would give a second configuration of the same key a
/// fresh, empty set of tombstones, so an entry consumed under one could be consumed again under
/// the other (a nonce used twice). The committee is bound into every entry instead (the entry
/// context hashes `(level, n, T, S)` into the commitment the sid is derived from,
/// `protocol::entry::entry_context`). Changing either label needs a migration that carries the
/// existing tombstones over.
pub const NAMESPACE_LABEL_SHAPE_V1: &str = "C5T3";

/// The largest quorum a stored record may name when a ledger is opened: every id is in
/// `1..=255` (`protocol::committee::MAX_COMMITTEE_SIZE`), so a canonical quorum has at most 255.
/// Records are read with this bound, not with the run's `T` ([`Scheme::max_quorum`]): one key
/// and party share one ledger across committees, and a tombstone written under a larger `T` is
/// still a consumed entry that must be loaded, never a reason to refuse the ledger.
pub const RECORD_MAX_QUORUM: usize = crate::protocol::committee::MAX_COMMITTEE_SIZE;

/// The namespace labels and the quorum bound a ledger is opened with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scheme {
    /// The first namespace label ([`NAMESPACE_LABEL_LEVEL_V1`]).
    pub level: &'static str,
    /// The second namespace label ([`NAMESPACE_LABEL_SHAPE_V1`]).
    pub shape: &'static str,
    /// The largest quorum a new request may name: the threshold `T` of the run, since a signing
    /// set has exactly `T` members ([`DurableLedger::try_consume`] refuses a larger one). Stored
    /// records are read with [`RECORD_MAX_QUORUM`] instead, so a ledger written under a larger
    /// `T` reopens with every tombstone. A refusal bound only; not part of the namespace.
    pub max_quorum: usize,
}

impl Scheme {
    /// The ledger format v1 (the frozen namespace labels) for quorums of at most `max_quorum`
    /// ids (the threshold `T` of the run).
    pub const fn v1(max_quorum: usize) -> Scheme {
        Scheme {
            level: NAMESPACE_LABEL_LEVEL_V1,
            shape: NAMESPACE_LABEL_SHAPE_V1,
            max_quorum,
        }
    }
}

/// Why an entry was not consumed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurableReject {
    /// The request's quorum is not the bound signing set (or either is not canonical).
    QuorumMismatch,
    /// The entry was consumed before.
    Replay,
    /// The ledger holds its cap of entries.
    CapReached,
    /// The tombstone was created but its record is not known to be durable; the entry stays
    /// blocked.
    PersistFailed(String),
}

/// Why a ledger was not opened.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpenReject {
    /// The lock exists (live or stale); it is never removed automatically.
    Busy(String),
    /// A malformed, unchecked or unexpected entry, or a storage error.
    FailClosed(String),
}

/// Writes a tombstone's record into its freshly created file and makes it durable.
pub trait RecordWriter {
    /// Writes `record` to `file`; `Ok` only once it is durable. An error is the reason given in
    /// [`DurableReject::PersistFailed`].
    fn persist(&mut self, file: &mut std::fs::File, record: &[u8]) -> Result<(), String>;
}

/// The writer of production runs: write, flush, then `sync_all`.
#[derive(Clone, Copy, Debug, Default)]
pub struct SyncedWrite;

impl RecordWriter for SyncedWrite {
    fn persist(&mut self, file: &mut std::fs::File, record: &[u8]) -> Result<(), String> {
        file.write_all(record).map_err(|e| format!("write: {e}"))?;
        file.flush().map_err(|e| format!("flush: {e}"))?;
        file.sync_all().map_err(|e| format!("sync: {e}"))
    }
}

/// Lowercase hex.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|x| format!("{x:02x}")).collect()
}

/// `n` bytes from exactly `2n` lowercase hex digits.
pub fn unhex(s: &str, n: usize) -> Option<Vec<u8>> {
    let lowercase_hex = s
        .bytes()
        .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c));
    if s.len() != 2 * n || !lowercase_hex {
        return None;
    }
    (0..n)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok())
        .collect()
}

/// SHAKE256 of the length-prefixed `parts`, 32 bytes.
pub fn shake32(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Shake256::default();
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// The namespace of `party`'s ledger for `key_ctx` under `scheme`.
pub fn namespace(scheme: &Scheme, party: PartyId, key_ctx: &[u8; 32]) -> [u8; 32] {
    shake32(&[
        NAMESPACE_DOMAIN,
        scheme.level.as_bytes(),
        scheme.shape.as_bytes(),
        &party.to_le_bytes(),
        key_ctx,
    ])
}

/// The canonical text of a quorum (ascending, comma-separated), or `None` if it is empty, too
/// large, repeats an id or names an id outside `1..=255`.
pub fn quorum_text(scheme: &Scheme, quorum: &[PartyId]) -> Option<String> {
    let mut ids = quorum.to_vec();
    ids.sort_unstable();
    let repeated = ids.windows(2).any(|w| w[0] == w[1]);
    let out_of_range = ids.iter().any(|&x| x == 0 || x > 255);
    if ids.is_empty() || ids.len() > scheme.max_quorum || repeated || out_of_range {
        return None;
    }
    Some(
        ids.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(","),
    )
}

/// The tombstone record of `sid`.
pub fn record(party: PartyId, ns: &[u8; 32], sid: &Sid, quorum: &str, mu: &[u8; 64]) -> String {
    let body = format!(
        "{RECORD_TAG} {RECORD_VERSION} party={party} ns={} sid={} quorum={quorum} mu={}",
        hex(ns),
        hex(sid),
        hex(mu)
    );
    let checksum = shake32(&[CHECKSUM_DOMAIN, body.as_bytes()]);
    format!("{body} chk={}\n", hex(&checksum))
}

/// Field `i` of a record without its key `k`.
fn field<'a>(fields: &[&'a str], i: usize, k: &str) -> Result<&'a str, String> {
    fields[i].strip_prefix(k).ok_or(format!("field {k}"))
}

/// The sid of one complete tombstone of `party` in namespace `ns`; any deviation is an error.
/// The quorum is checked to be canonical with the bound of stored records, [`RECORD_MAX_QUORUM`].
pub fn parse(scheme: &Scheme, bytes: &[u8], party: PartyId, ns: &[u8; 32]) -> Result<Sid, String> {
    let s = std::str::from_utf8(bytes).map_err(|_| "not utf8".to_string())?;
    let line = s.strip_suffix('\n').ok_or("missing newline")?;
    if line.contains('\n') || line.contains('\r') {
        return Err("extra line".into());
    }
    let (body, chk) = line.rsplit_once(" chk=").ok_or("no checksum")?;
    let chk = unhex(chk, 32).ok_or("bad checksum hex")?;
    if chk[..] != shake32(&[CHECKSUM_DOMAIN, body.as_bytes()])[..] {
        return Err("checksum mismatch".into());
    }
    let fields: Vec<&str> = body.split(' ').collect();
    if fields.len() != RECORD_FIELDS || fields[0] != RECORD_TAG || fields[1] != RECORD_VERSION {
        return Err("bad header".into());
    }
    check_party(&fields, party)?;
    if unhex(field(&fields, 3, "ns=")?, 32).ok_or("ns hex")?[..] != ns[..] {
        return Err("namespace mismatch".into());
    }
    let sid = unhex(field(&fields, 4, "sid=")?, 32).ok_or("sid hex")?;
    check_quorum(scheme, &fields)?;
    unhex(field(&fields, 6, "mu=")?, 64).ok_or("mu hex")?;
    let mut out = [0u8; 32];
    out.copy_from_slice(&sid);
    Ok(out)
}

/// The record's party field is `party`, in canonical decimal.
fn check_party(fields: &[&str], party: PartyId) -> Result<(), String> {
    let text = field(fields, 2, "party=")?;
    let p: PartyId = text.parse().map_err(|_| "party".to_string())?;
    if p != party || text != p.to_string() {
        return Err("party mismatch".into());
    }
    Ok(())
}

/// The record's quorum field is canonical, with at most [`RECORD_MAX_QUORUM`] ids whatever the
/// scheme's bound for new requests.
fn check_quorum(scheme: &Scheme, fields: &[&str]) -> Result<(), String> {
    let stored = Scheme {
        max_quorum: RECORD_MAX_QUORUM,
        ..*scheme
    };
    let text = field(fields, 5, "quorum=")?;
    let ids: Vec<PartyId> = text
        .split(',')
        .map(|x| x.parse::<PartyId>())
        .collect::<Result<_, _>>()
        .map_err(|_| "quorum".to_string())?;
    if quorum_text(&stored, &ids).as_deref() != Some(text) {
        return Err("quorum not canonical".into());
    }
    Ok(())
}

/// A member's durable one-use ledger; see the module documentation.
pub struct DurableLedger {
    dir: PathBuf,
    party: PartyId,
    scheme: Scheme,
    ns: [u8; 32],
    spent: std::collections::HashSet<Sid>,
    cap: usize,
    writer: Box<dyn RecordWriter>,
    lock_token: String,
}

impl DurableLedger {
    /// Opens `party`'s ledger for `key_ctx` under `root`; see the module documentation.
    pub fn open(
        root: &Path,
        party: PartyId,
        key_ctx: &[u8; 32],
        scheme: Scheme,
        cap: usize,
        writer: Box<dyn RecordWriter>,
    ) -> Result<Self, OpenReject> {
        let ns = namespace(&scheme, party, key_ctx);
        let dir = root.join(format!(
            "p{party}-{}",
            hex(&ns[..DIRECTORY_NAMESPACE_BYTES])
        ));
        std::fs::create_dir_all(&dir).map_err(|e| OpenReject::FailClosed(format!("mkdir: {e}")))?;
        let lock_token = take_lock(&dir)?;
        // from here on Drop releases our lock
        let mut ledger = DurableLedger {
            dir,
            party,
            scheme,
            ns,
            spent: Default::default(),
            cap,
            writer,
            lock_token,
        };
        ledger.load()?;
        Ok(ledger)
    }

    /// Reads every tombstone of the directory into `spent`, failing closed on anything else.
    fn load(&mut self) -> Result<(), OpenReject> {
        let entries = std::fs::read_dir(&self.dir)
            .map_err(|e| OpenReject::FailClosed(format!("read_dir: {e}")))?;
        for entry in entries {
            let entry = entry.map_err(|e| OpenReject::FailClosed(format!("dir entry: {e}")))?;
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| OpenReject::FailClosed("non-utf8 name".into()))?;
            if name == LOCK_FILE {
                continue;
            }
            let sid = self.load_tombstone(&entry, &name)?;
            self.spent.insert(sid);
        }
        Ok(())
    }

    /// The sid of the tombstone `name`, after checking its type, name and record.
    fn load_tombstone(&self, entry: &std::fs::DirEntry, name: &str) -> Result<Sid, OpenReject> {
        let file_type = entry
            .file_type()
            .map_err(|e| OpenReject::FailClosed(format!("type {name}: {e}")))?;
        let sid_hex = name
            .strip_suffix(TOMBSTONE_SUFFIX)
            .filter(|_| file_type.is_file())
            .ok_or_else(|| OpenReject::FailClosed(format!("unexpected entry {name}")))?;
        let named =
            unhex(sid_hex, 32).ok_or_else(|| OpenReject::FailClosed(format!("bad name {name}")))?;
        let bytes = std::fs::read(entry.path())
            .map_err(|e| OpenReject::FailClosed(format!("read {name}: {e}")))?;
        let sid = parse(&self.scheme, &bytes, self.party, &self.ns)
            .map_err(|e| OpenReject::FailClosed(format!("{name}: {e}")))?;
        if sid[..] != named[..] {
            return Err(OpenReject::FailClosed(format!(
                "{name}: sid does not match the file name"
            )));
        }
        Ok(sid)
    }

    /// The ledger's directory.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// The tombstone file of `sid`.
    pub fn tombstone(&self, sid: &Sid) -> PathBuf {
        self.dir.join(format!("{}{TOMBSTONE_SUFFIX}", hex(sid)))
    }

    /// The number of spent entries known to this open.
    pub fn spent_count(&self) -> usize {
        self.spent.len()
    }

    /// Whether `sid` is spent (known to this open, or its tombstone exists).
    pub fn is_spent(&self, sid: &Sid) -> bool {
        self.spent.contains(sid) || self.tombstone(sid).exists()
    }

    /// Consumes `sid`, bound to the signing set `bound`, for a request naming `request_quorum`:
    /// quorum binding, replay, cap, then the tombstone; `Ok` only once its record is durable.
    /// Every later attempt for a spent entry is refused, whatever its digest `mu`.
    pub fn try_consume(
        &mut self,
        sid: &Sid,
        bound: &[PartyId],
        request_quorum: &[PartyId],
        mu: &[u8; 64],
    ) -> Result<(), DurableReject> {
        let (Some(qb), Some(qr)) = (
            quorum_text(&self.scheme, bound),
            quorum_text(&self.scheme, request_quorum),
        ) else {
            return Err(DurableReject::QuorumMismatch);
        };
        if qb != qr {
            return Err(DurableReject::QuorumMismatch);
        }
        if self.is_spent(sid) {
            return Err(DurableReject::Replay);
        }
        if self.spent.len() >= self.cap {
            return Err(DurableReject::CapReached);
        }
        let path = self.tombstone(sid);
        let rec = record(self.party, &self.ns, sid, &qb, mu);
        let mut file = match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                return Err(DurableReject::Replay)
            }
            Err(e) => {
                self.spent.insert(*sid);
                return Err(DurableReject::PersistFailed(format!("create: {e}")));
            }
        };
        // the sid is now irreversibly blocked; an uncertain write leaves it spent (no retry)
        self.spent.insert(*sid);
        self.writer
            .persist(&mut file, rec.as_bytes())
            .map_err(DurableReject::PersistFailed)
    }
}

/// Creates the lock of `dir` with a token of this open; `Busy` if it exists.
fn take_lock(dir: &Path) -> Result<String, OpenReject> {
    let lock = dir.join(LOCK_FILE);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let token_digest = shake32(&[
        LOCK_DOMAIN,
        &std::process::id().to_le_bytes(),
        &nanos.to_le_bytes(),
        dir.to_string_lossy().as_bytes(),
    ]);
    let token = hex(&token_digest);
    match std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&lock)
    {
        Ok(mut f) => {
            let written =
                writeln!(f, "pid={} token={token}", std::process::id()).and_then(|_| f.sync_all());
            if let Err(e) = written {
                // we created it; remove it and refuse
                drop(f);
                let _ = std::fs::remove_file(&lock);
                return Err(OpenReject::FailClosed(format!("lock write: {e}")));
            }
            Ok(token)
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            Err(OpenReject::Busy(lock.display().to_string()))
        }
        Err(e) => Err(OpenReject::FailClosed(format!("lock: {e}"))),
    }
}

impl Drop for DurableLedger {
    /// Releases the lock only if it still carries this open's token (a lock re-created by
    /// another process is kept).
    fn drop(&mut self) {
        let lock = self.dir.join(LOCK_FILE);
        if let Ok(s) = std::fs::read_to_string(&lock) {
            if s.trim_end()
                .ends_with(&format!("token={}", self.lock_token))
            {
                let _ = std::fs::remove_file(&lock);
            }
        }
    }
}

#[cfg(test)]
mod tests;

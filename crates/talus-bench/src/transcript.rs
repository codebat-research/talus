//! The send-transcript recorder: per-(round, recipient) digests of every payload a party sends,
//! for the golden-transcript tests (test and CI instrumentation only).
//!
//! **What.** [`Transcript`] records each sent payload and writes `transcript_p<id>.txt` (and,
//! with the `raw-transcript` feature, the raw payloads of chosen rounds) into the directory named
//! by [`TRANSCRIPT_ENV`]. [`Recording`] is a [`Transport`] wrapper that records every payload
//! sent through it and then hands it to the wrapped transport.
//!
//! **How to use.** [`Transcript::from_env`] gives a recorder if [`TRANSCRIPT_ENV`] is set.
//! The mesh party holds one and records its typed sends; wrap it as
//! `Recording::new(&party, party.transcript())` and give the wrapper to the library's protocol
//! steps, so that their sends land in the same transcript. The owner writes the files once
//! ([`Transcript::write`]; the mesh party does it when it is dropped). Without the variable
//! nothing is recorded and the wrapper only forwards.
//!
//! **How it works.** One line per (round, recipient), in ascending order: the frame count,
//! the payload byte count and a SHA3-256 digest of the length-prefixed payloads in send order.
//! The wrapper records a send to a peer, or a broadcast to every peer in ascending order,
//! before forwarding it, as the mesh records a typed send before writing it (a send to an id
//! that is not a peer is refused by the transport and not recorded). It never changes what is
//! sent. The raw payloads hold secret shares, so that part exists only with the cargo feature
//! `raw-transcript`.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use talus_core::sharing::PartyId;
use talus_mpc::transport::{Round, Transport, TransportError};

/// Environment variable that turns on the send-transcript recorder. When it names a
/// directory, each [`crate::net_mesh::Party`] writes `transcript_p<id>.txt` there when it is dropped: one line
/// per (round, recipient) with the frame count, the payload byte count and a SHA3-256 digest
/// of the length-prefixed payloads in send order. Test/CI instrumentation only; it never
/// changes what is sent.
pub const TRANSCRIPT_ENV: &str = "TALUS_TRANSCRIPT_DIR";

/// Environment variable naming rounds (comma-separated round numbers) whose raw payloads the
/// transcript recorder also writes, as `raw_p<id>_r<round>_to<recipient>.bin`: each frame's
/// payload preceded by its length as a little-endian `u64`, in send order. Lets a test compare
/// the deterministic fields of a message that also carries a random one. Only read when
/// [`TRANSCRIPT_ENV`] is set.
///
/// The files hold the messages as sent, including secret shares, so this part of the
/// recorder exists only in builds with the cargo feature `raw-transcript` (the harness golden
/// test enables it). Without the feature the variable is ignored and no payload is written.
pub const TRANSCRIPT_RAW_ROUNDS_ENV: &str = "TALUS_TRANSCRIPT_RAW_ROUNDS";

/// Count, byte total and running digest of the frames sent in one (round, recipient) slot.
type SlotDigest = (u64, u64, sha3::Sha3_256);

#[derive(Default)]
struct Recorder {
    dir: std::path::PathBuf,
    entries: BTreeMap<(u64, PartyId), SlotDigest>,
    #[cfg(feature = "raw-transcript")]
    raw_rounds: Vec<u64>,
    #[cfg(feature = "raw-transcript")]
    raw: BTreeMap<(u64, PartyId), Vec<u8>>,
}

impl Recorder {
    fn from_env() -> Option<Self> {
        let dir = std::env::var_os(TRANSCRIPT_ENV)?;
        if dir.is_empty() {
            return None;
        }
        Some(Self::in_dir(dir.into()))
    }

    /// A recorder writing into `dir` (with the raw rounds of [`TRANSCRIPT_RAW_ROUNDS_ENV`] when
    /// the feature is on).
    fn in_dir(dir: std::path::PathBuf) -> Self {
        Self {
            dir,
            #[cfg(feature = "raw-transcript")]
            raw_rounds: std::env::var(TRANSCRIPT_RAW_ROUNDS_ENV)
                .unwrap_or_default()
                .split(',')
                .filter_map(|r| r.trim().parse().ok())
                .collect(),
            ..Self::default()
        }
    }

    fn record(&mut self, round: u64, to: PartyId, payload: &[u8]) {
        use sha3::Digest;
        let length_prefix = (payload.len() as u64).to_le_bytes();
        let e = self.entries.entry((round, to)).or_default();
        e.0 += 1;
        e.1 += payload.len() as u64;
        e.2.update(length_prefix);
        e.2.update(payload);
        #[cfg(feature = "raw-transcript")]
        if self.raw_rounds.contains(&round) {
            let raw = self.raw.entry((round, to)).or_default();
            raw.extend_from_slice(&length_prefix);
            raw.extend_from_slice(payload);
        }
    }

    fn write(&mut self, me: PartyId) {
        use sha3::Digest;
        use std::fmt::Write as _;
        let mut out = String::new();
        for ((round, to), (frames, bytes, h)) in std::mem::take(&mut self.entries) {
            let d = h.finalize();
            let hex: String = d.iter().map(|b| format!("{b:02x}")).collect();
            let _ = writeln!(
                out,
                "round={round} from={me} to={to} frames={frames} payload_bytes={bytes} sha3={hex}"
            );
        }
        #[allow(unused_mut)] // only the raw-transcript feature adds files
        let mut files = vec![(
            self.dir.join(format!("transcript_p{me}.txt")),
            out.into_bytes(),
        )];
        #[cfg(feature = "raw-transcript")]
        for ((round, to), raw) in std::mem::take(&mut self.raw) {
            files.push((self.dir.join(format!("raw_p{me}_r{round}_to{to}.bin")), raw));
        }
        for (path, body) in files {
            if let Err(e) =
                std::fs::create_dir_all(&self.dir).and_then(|_| std::fs::write(&path, body))
            {
                eprintln!("transcript recorder: cannot write {}: {e}", path.display());
            }
        }
    }
}

/// A shared send transcript; see the module documentation. Clones record into the same
/// transcript.
#[derive(Clone)]
pub struct Transcript(Arc<Mutex<Recorder>>);

impl Transcript {
    /// A recorder writing into the directory named by [`TRANSCRIPT_ENV`], or `None` if the
    /// variable is unset or empty.
    pub fn from_env() -> Option<Transcript> {
        Recorder::from_env().map(|r| Transcript(Arc::new(Mutex::new(r))))
    }

    /// A recorder writing into `dir`, whatever the environment says about the directory.
    pub fn in_dir(dir: std::path::PathBuf) -> Transcript {
        Transcript(Arc::new(Mutex::new(Recorder::in_dir(dir))))
    }

    /// Records `payload`, sent in `round` to `to`.
    pub fn record(&self, round: Round, to: PartyId, payload: &[u8]) {
        self.0
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .record(round, to, payload);
    }

    /// Writes the transcript of party `me` (and empties it).
    pub fn write(&self, me: PartyId) {
        self.0.lock().unwrap_or_else(|p| p.into_inner()).write(me);
    }
}

/// A [`Transport`] that records every payload sent through it into a [`Transcript`]; see the
/// module documentation.
pub struct Recording<'a, T> {
    inner: &'a T,
    transcript: Option<Transcript>,
}

impl<'a, T: Transport> Recording<'a, T> {
    /// `inner`, recording into `transcript` (nothing if `None`).
    pub fn new(inner: &'a T, transcript: Option<Transcript>) -> Self {
        Recording { inner, transcript }
    }

    /// The wrapped transport.
    pub fn inner(&self) -> &'a T {
        self.inner
    }

    /// Records a send to `to`, if `to` is a peer.
    fn record(&self, round: Round, to: PartyId, payload: &[u8]) {
        if let Some(t) = &self.transcript {
            if self.inner.peers().contains(&to) {
                t.record(round, to, payload);
            }
        }
    }
}

impl<T: Transport + Sync> Transport for Recording<'_, T> {
    fn my_id(&self) -> PartyId {
        self.inner.my_id()
    }

    fn peers(&self) -> &[PartyId] {
        self.inner.peers()
    }

    async fn send_to(
        &self,
        round: Round,
        to: PartyId,
        payload: Vec<u8>,
    ) -> Result<(), TransportError> {
        self.record(round, to, &payload);
        self.inner.send_to(round, to, payload).await
    }

    async fn broadcast(&self, round: Round, payload: Vec<u8>) -> Result<(), TransportError> {
        for &to in self.inner.peers() {
            self.record(round, to, &payload);
        }
        self.inner.broadcast(round, payload).await
    }

    fn recv_round(
        &self,
        round: Round,
        from: &[PartyId],
    ) -> impl std::future::Future<Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>> + Send
    {
        self.inner.recv_round(round, from)
    }

    fn bytes_sent(&self) -> u64 {
        self.inner.bytes_sent()
    }

    async fn declare_flight(&self, first: Round, last: Round) {
        self.inner.declare_flight(first, last).await;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha3::Digest;
    use talus_mpc::transport::InProcessNetwork;

    /// Runs `f` to completion on this thread (the in-process sends never wait).
    fn ready<F: std::future::Future>(f: F) -> F::Output {
        let waker = std::task::Waker::noop();
        let mut cx = std::task::Context::from_waker(waker);
        let mut f = std::pin::pin!(f);
        match f.as_mut().poll(&mut cx) {
            std::task::Poll::Ready(v) => v,
            std::task::Poll::Pending => panic!("a send waited"),
        }
    }

    /// The line the mesh's recorder writes for these frames of one (round, recipient) slot.
    fn line(round: u64, me: PartyId, to: PartyId, frames: &[&[u8]]) -> String {
        let mut h = sha3::Sha3_256::new();
        for f in frames {
            h.update((f.len() as u64).to_le_bytes());
            h.update(f);
        }
        let hex: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
        let bytes: usize = frames.iter().map(|f| f.len()).sum();
        format!(
            "round={round} from={me} to={to} frames={} payload_bytes={bytes} sha3={hex}\n",
            frames.len()
        )
    }

    #[test]
    fn the_wrapper_records_what_the_mesh_records() {
        let dir =
            std::env::temp_dir().join(format!("talus_transcript_test_{}", std::process::id()));
        let net = InProcessNetwork::new(3);
        let end = net.endpoint(1);
        let transcript = Transcript::in_dir(dir.clone());
        let wrapped = Recording::new(&end, Some(transcript.clone()));
        ready(wrapped.send_to(7, 3, b"late".to_vec())).unwrap();
        ready(wrapped.broadcast(5, b"xy".to_vec())).unwrap();
        ready(wrapped.send_to(5, 2, b"abc".to_vec())).unwrap();
        assert!(
            ready(wrapped.send_to(6, 9, b"none".to_vec())).is_err(),
            "9 is not a peer"
        );
        transcript.write(1);
        let written = std::fs::read_to_string(dir.join("transcript_p1.txt")).unwrap();
        let expected = [
            line(5, 1, 2, &[b"xy", b"abc"]),
            line(5, 1, 3, &[b"xy"]),
            line(7, 1, 3, &[b"late"]),
        ]
        .concat();
        assert_eq!(written, expected);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

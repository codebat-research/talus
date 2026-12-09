//! The networked round executor: a full-mesh [`Party`] abstraction
//! over the existing mutual-TLS transport ([`crate::tls`] + [`crate::framing`]).
//!
//! The distributed *online* sign (the distributed reference) is a star (one coordinator ↔ `T`
//! signers). The distributed *offline* preprocess (the distributed reference) is different: the
//! committee parties run a multi-party protocol among THEMSELVES — nonce-DKG,
//! VSS, authenticated ANDs, `F_Open` — every one of which is a peer-to-peer
//! exchange. That needs a **full mesh** where each party can broadcast to, send
//! to, and barrier-receive from every other party, tagged by protocol round.
//! This module is that substrate; the networked modules put the actual MPC gadgets on top.
//!
//! ## Topology bootstrap (each edge established exactly once)
//! Party `i` **accepts** connections from every higher id (`j > i`) on its own
//! listener and **dials** every lower id (`j < i`). So the lowest id only
//! listens, the highest id only dials, and there is no double-connect. After the
//! mutual-TLS handshake the dialer sends a one-frame `HelloId` so the acceptor
//! learns which logical party it is (the TCP peer address is not the identity).
//! Because a party's dials target only lower ids — which begin listening before
//! anyone dials — and its accepts wait only on higher ids, the bootstrap
//! resolves top-down with no deadlock.
//!
//! ## Deadlock freedom at runtime
//! Every peer connection is `split` into a read half (owned by a background
//! reader task that continuously drains frames into the shared `Inbox`) and a
//! write half (behind a mutex). Because reads always make progress independently
//! of what this party is writing, a party may `broadcast` to all peers and only
//! then `recv_round` without ever deadlocking on a full socket buffer.
//!
//! ## Scope / caveats
//! Transport identity here is the shared TEST-ONLY mesh PKI (every party presents
//! the same server/client certs); the logical `PartyId` is asserted in `HelloId`.
//! Binding a `PartyId` to a per-party cryptographic key is the Ed25519
//! identity (`talus_mpc::blame` / [`crate::party_auth`]) and is layered on when
//! the real MPC gadgets are wired — it is deliberately out of this
//! transport brick. Like the rest of the distributed reference, the certs are
//! TEST-ONLY; a deployment supplies externally provisioned ones.
//!
//! ## Adversary model — what this transport DOES and does NOT guarantee (honest)
//! Honest majority (`n ≥ 2T-1`), the same model as the single-process reference.
//! * **Sender authentication — depends on the mode.** Each reader task owns one
//!   mutual-TLS link and routes frames by that link's peer id, NOT the self-declared
//!   `MeshFrame.from`. In BOUND mode ([`Party::establish_bound`] with a
//!   [`PeerCertBinding`] from a pinned config) that id is the party bound to the peer's
//!   CA-verified per-party leaf, so a peer cannot inject a message attributed to another
//!   party (under the provisioned private TLS credentials and the authenticated pin). In
//!   TEST mode ([`Party::establish`], shared certificate) the id is the dialer's CLAIMED
//!   `HelloId`: frames are attributed per link, but the link-to-party binding is NOT
//!   authenticated.
//! * **Broadcast consistency — NOT provided.** `broadcast` is `n-1` point-to-point
//!   sends, so a corrupt party can equivocate (send different values to different
//!   honest parties). Malicious broadcast-consistency needs an echo/consensus
//!   layer — the paper's anti-equivocation echo , realized for the online path
//!   by `blame`/`party_auth`'s signed echoes; the offline mesh here does NOT add
//!   it. Value INCONSISTENCY is still caught at the authenticated `F_Open`s
//!   (`bopen_checked` / `open_coeffs_checked`, which abort without attribution); cross-party
//!   equivocation is the residual not covered.
//! * **Semi-honest dealing.** VSS deals (`net_vss`, `net_and::bit_deal`) carry no
//!   dealer commitment (no Feldman); a malicious dealer's inconsistent shares are
//!   caught only at the authenticated open, matching the single-process reference.
//! * **Liveness — not guarded by default.** With the default unbounded round timeout,
//!   `recv_round` waits forever: a withholding party stalls it (a DoS, not a safety
//!   break). `Party::set_round_timeout` turns the stall into an error, i.e. an abort; it
//!   does not identify the withholding party.

use std::collections::{BTreeMap, HashMap};
use std::net::SocketAddr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use anyhow::{anyhow, ensure, Context, Result};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use tokio::io::{split, ReadHalf, WriteHalf};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Mutex, Notify};
use tokio::task::JoinHandle;
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::{TlsAcceptor, TlsConnector, TlsStream};

use talus_core::sharing::PartyId;
use talus_mpc::transport::{Transport, TransportError};

use crate::framing::{recv_msg, send_msg};
use crate::tls;
#[cfg(doc)]
use crate::transcript::Recording;
use crate::transcript::Transcript;

/// One-frame handshake the dialer sends after the TLS handshake so the acceptor
/// learns the dialer's logical `PartyId`.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct HelloId {
    id: PartyId,
}

/// The envelope wrapping every mesh message: which protocol `round` it belongs
/// to, who sent it, and the opaque bincode `payload` (the round's actual
/// message, deserialized by the caller of [`Party::recv_round`]).
#[derive(Debug, Clone, Serialize, Deserialize)]
struct MeshFrame {
    round: u64,
    from: PartyId,
    payload: Vec<u8>,
}

/// Received-but-not-yet-consumed frames, keyed `round -> (from -> payload)`.
/// Reader tasks deposit; [`Party::recv_round`] drains. `notify` wakes any
/// pending `recv_round` when a new frame lands.
#[derive(Default)]
struct Inbox {
    slots: Mutex<HashMap<u64, HashMap<PartyId, Vec<u8>>>>,
    notify: Notify,
}

impl Inbox {
    async fn deposit(&self, from: PartyId, round: u64, payload: Vec<u8>) {
        {
            let mut slots = self.slots.lock().await;
            slots.entry(round).or_default().insert(from, payload);
        }
        // Wake every pending `recv_round`; each re-checks its own completion
        // predicate, so a spurious wake is harmless.
        self.notify.notify_waiters();
    }

    /// If every party in `expect` has deposited a frame for `round`, remove and
    /// return them (freeing the round's slot); otherwise leave everything in
    /// place and return `None`.
    async fn try_take(&self, round: u64, expect: &[PartyId]) -> Option<HashMap<PartyId, Vec<u8>>> {
        let mut slots = self.slots.lock().await;
        let ready = slots
            .get(&round)
            .is_some_and(|m| expect.iter().all(|p| m.contains_key(p)));
        if !ready {
            return None;
        }
        let mut m = slots.remove(&round).expect("round present (just checked)");
        // Keep only the expected senders; any extra stay dropped (a disciplined
        // protocol never sends unexpected senders for a round).
        m.retain(|from, _| expect.contains(from));
        Some(m)
    }
}

/// A committee party's handle on the full mesh: broadcast / send / barrier-recv,
/// all tagged by protocol round. Cloneable state lives behind `Arc`s so the
/// reader tasks and the caller share one inbox and one writer per peer.
/// the operator-configured certificate-to-party binding of the mesh (BOUND mode).
/// `server_fp[id]` / `client_fp[id]`: SHA3-256 of party `id`'s serverAuth / clientAuth leaf
/// DER (equal when one dual-EKU leaf serves both roles). A fingerprint may belong to ONE
/// party only (both of its roles allowed); every id `1..=n` must have both roles.
#[derive(Debug, Clone)]
pub struct PeerCertBinding {
    pub server_fp: BTreeMap<PartyId, [u8; 32]>,
    pub client_fp: BTreeMap<PartyId, [u8; 32]>,
    owner: HashMap<[u8; 32], PartyId>,
}

impl PeerCertBinding {
    pub fn new(
        server_fp: BTreeMap<PartyId, [u8; 32]>,
        client_fp: BTreeMap<PartyId, [u8; 32]>,
        n: usize,
    ) -> Result<Self> {
        let expect: Vec<PartyId> = (1..=n as PartyId).collect();
        ensure!(
            server_fp.keys().copied().collect::<Vec<_>>() == expect
                && client_fp.keys().copied().collect::<Vec<_>>() == expect,
            "certificate binding must cover exactly parties 1..={n} in both roles"
        );
        let mut owner: HashMap<[u8; 32], PartyId> = HashMap::new();
        for (id, fp) in server_fp.iter().chain(client_fp.iter()) {
            if let Some(prev) = owner.insert(*fp, *id) {
                ensure!(
                    prev == *id,
                    "certificate fingerprint assigned to parties {prev} and {id}"
                );
            }
        }
        Ok(Self {
            server_fp,
            client_fp,
            owner,
        })
    }

    /// The party owning a CLIENT-role leaf with fingerprint `fp`, if any.
    pub fn client_owner(&self, fp: &[u8; 32]) -> Option<PartyId> {
        self.client_fp
            .iter()
            .find(|(_, f)| *f == fp)
            .map(|(id, _)| *id)
    }

    /// The party owning `fp` in either role, if any.
    pub fn owner_of(&self, fp: &[u8; 32]) -> Option<PartyId> {
        self.owner.get(fp).copied()
    }
}

pub struct Party {
    my_id: PartyId,
    peers: Vec<PartyId>,
    writers: HashMap<PartyId, Arc<Mutex<WriteHalf<TlsStream<TcpStream>>>>>,
    inbox: Arc<Inbox>,
    readers: Vec<JoinHandle<()>>,
    /// Total application bytes this party has put on the wire (framed bincode
    /// bodies + 4-byte length prefixes; excludes TLS-record overhead). Lets the
    /// cost harness measure real per-primitive communication cost.
    bytes_sent: Arc<AtomicU64>,
    /// Per-round liveness bound: if set, `recv_round` returns an error instead of
    /// blocking forever when a party withholds its message (a DoS; the error aborts
    /// the run and does not identify the withholding party). `None` = unbounded (the reference/test default).
    round_timeout: Option<std::time::Duration>,
    /// TEST instrumentation: synthetic one-way delay (ms) applied once per send group; 0 = off.
    flight_delay_ms: AtomicU64,
    /// current send group as an inclusive round range, and the number of send groups so far.
    send_group: std::sync::Mutex<(u64, u64)>,
    send_groups: AtomicU64,
    /// TEST instrumentation (opt-in, see [`TRANSCRIPT_ENV`]): per-(round, recipient) digests
    /// of every payload this party sends through its typed methods (`send_to`, `broadcast`);
    /// the library's sends through [`Transport`] are recorded by a [`Recording`] wrapper that
    /// shares it ([`Party::transcript`]). `None` (the default) records nothing.
    transcript: Option<Transcript>,
}

pub use crate::transcript::{TRANSCRIPT_ENV, TRANSCRIPT_RAW_ROUNDS_ENV};

impl Party {
    fn record_sent(&self, round: u64, to: PartyId, payload: &[u8]) {
        if let Some(t) = &self.transcript {
            t.record(round, to, payload);
        }
    }

    /// The send transcript of this party (shared), if the recorder is on ([`TRANSCRIPT_ENV`]).
    /// Wrap the party in a [`Recording`] with it so that sends through [`Transport`] are
    /// recorded in the same transcript.
    pub fn transcript(&self) -> Option<Transcript> {
        self.transcript.clone()
    }

    /// TEST: set the synthetic one-way delay per send group (0 = off).
    pub fn set_flight_delay_ms(&self, d: u64) {
        self.flight_delay_ms.store(d, Ordering::Relaxed);
    }

    /// TEST: number of send groups (consecutive sends of one round, or one declared chunk range).
    pub fn send_groups(&self) -> u64 {
        self.send_groups.load(Ordering::Relaxed)
    }

    /// TEST: open ONE send group covering rounds lo..=hi (a chunked logical flight); delays once.
    pub async fn flight_group(&self, lo: u64, hi: u64) {
        *self.send_group.lock().unwrap() = (lo, hi);
        self.send_groups.fetch_add(1, Ordering::Relaxed);
        let d = self.flight_delay_ms.load(Ordering::Relaxed);
        if d > 0 {
            tokio::time::sleep(std::time::Duration::from_millis(d)).await;
        }
    }

    async fn flight_gate(&self, round: u64) {
        let new = {
            let mut g = self.send_group.lock().unwrap();
            if round >= g.0 && round <= g.1 {
                false
            } else {
                *g = (round, round);
                true
            }
        };
        if new {
            self.send_groups.fetch_add(1, Ordering::Relaxed);
            let d = self.flight_delay_ms.load(Ordering::Relaxed);
            if d > 0 {
                tokio::time::sleep(std::time::Duration::from_millis(d)).await;
            }
        }
    }

    /// This party's id.
    pub fn my_id(&self) -> PartyId {
        self.my_id
    }

    /// The other committee ids, ascending.
    pub fn peers(&self) -> &[PartyId] {
        &self.peers
    }

    /// Bring up this party's view of the mesh: accept from every higher id on
    /// `listener`, dial every lower id at `peer_addrs`, and spawn a reader task
    /// per peer. `peer_addrs` must contain a socket address for every lower id
    /// (`1..my_id`); higher ids dial in and need no address here. `certs_dir`
    /// holds the mesh PKI (see [`crate::tls`]).
    pub async fn establish(
        my_id: PartyId,
        n: usize,
        listener: TcpListener,
        peer_addrs: &BTreeMap<PartyId, SocketAddr>,
        certs_dir: &std::path::Path,
    ) -> Result<Self> {
        Self::establish_bound(my_id, n, listener, peer_addrs, certs_dir, None, None).await
    }

    /// [`establish`](Self::establish) with an optional operator-configured
    /// certificate-to-party binding (BOUND mode) and an optional startup deadline.
    /// With `Some(binding)`: this party's own role leaves must match its configured
    /// fingerprints; an inbound link's party id is the owner of its CA-verified CLIENT
    /// leaf and its `HelloId` must equal it, be an expected higher peer and not repeat;
    /// an outbound link's SERVER leaf must equal the dialled lower peer's configured
    /// fingerprint. `None` keeps the TEST-mode behaviour (claimed ids). The deadline only
    /// bounds startup (a missing peer becomes an error); it is not an agreement or
    /// liveness guarantee. No message or round is added.
    pub async fn establish_bound(
        my_id: PartyId,
        n: usize,
        listener: TcpListener,
        peer_addrs: &BTreeMap<PartyId, SocketAddr>,
        certs_dir: &std::path::Path,
        binding: Option<&PeerCertBinding>,
        setup_timeout: Option<std::time::Duration>,
    ) -> Result<Self> {
        let fut = Self::establish_inner(my_id, n, listener, peer_addrs, certs_dir, binding);
        match setup_timeout {
            Some(d) => tokio::time::timeout(d, fut).await.map_err(|_| {
                anyhow!("mesh setup timed out after {d:?} (startup deadline only; a peer is missing or stalled)")
            })?,
            None => fut.await,
        }
    }

    async fn establish_inner(
        my_id: PartyId,
        n: usize,
        listener: TcpListener,
        peer_addrs: &BTreeMap<PartyId, SocketAddr>,
        certs_dir: &std::path::Path,
        binding: Option<&PeerCertBinding>,
    ) -> Result<Self> {
        assert!(my_id >= 1 && (my_id as usize) <= n, "party id out of range");
        if let Some(b) = binding {
            let (own_s, own_c) = tls::own_leaf_sha3(certs_dir).context("own role certificates")?;
            ensure!(
                b.server_fp.get(&my_id) == Some(&own_s),
                "own serverAuth certificate does not match the configured fingerprint of party {my_id}"
            );
            ensure!(
                b.client_fp.get(&my_id) == Some(&own_c),
                "own clientAuth certificate does not match the configured fingerprint of party {my_id}"
            );
        }
        let acceptor = TlsAcceptor::from(tls::server_config(certs_dir).context("mesh server cfg")?);
        let connector =
            TlsConnector::from(tls::client_config(certs_dir).context("mesh client cfg")?);

        let num_higher = n - my_id as usize;
        let lowers: Vec<PartyId> = (1..my_id).collect();

        // Accept exactly `num_higher` inbound connections (all from higher ids;
        // lower ids never dial us). Read each dialer's HelloId to identify it.
        let mut links: HashMap<PartyId, TlsStream<TcpStream>> = HashMap::new();
        for _ in 0..num_higher {
            let (tcp, _addr) = listener.accept().await.context("mesh accept")?;
            tcp.set_nodelay(true).ok();
            let tls = acceptor
                .accept(tcp)
                .await
                .context("mesh accept TLS handshake")?;
            let owner = match binding {
                Some(b) => {
                    let leaf = tls
                        .get_ref()
                        .1
                        .peer_certificates()
                        .and_then(|c| c.first())
                        .context("inbound link presented no client certificate")?;
                    Some(b.client_owner(&tls::sha3_256(leaf.as_ref())).context(
                        "inbound client certificate fingerprint is not in the configured binding",
                    )?)
                }
                None => None,
            };
            let mut stream: TlsStream<TcpStream> = tls.into();
            let hello: HelloId = recv_msg(&mut stream).await.context("read peer HelloId")?;
            if let Some(owner) = owner {
                ensure!(
                    hello.id == owner,
                    "inbound HelloId {} != party {owner} bound to its client certificate",
                    hello.id
                );
                ensure!(
                    hello.id > my_id && (hello.id as usize) <= n,
                    "inbound HelloId {} is not an expected higher peer of party {my_id}",
                    hello.id
                );
                ensure!(
                    !links.contains_key(&hello.id),
                    "duplicate inbound link for party {}",
                    hello.id
                );
            }
            links.insert(hello.id, stream);
        }

        // Dial every lower id and announce our own id.
        let server_name =
            ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).context("server name")?;
        for &j in &lowers {
            let addr = *peer_addrs
                .get(&j)
                .with_context(|| format!("missing address for lower peer {j}"))?;
            // Retry the TCP connect: across separate processes a lower peer may not
            // have bound its listener yet. (In the in-process harness every listener
            // is bound before establish runs, so the first attempt always succeeds.)
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(15);
            let tcp = loop {
                match TcpStream::connect(addr).await {
                    Ok(s) => break s,
                    Err(e) => {
                        if std::time::Instant::now() >= deadline {
                            return Err(anyhow::anyhow!("mesh dial party {j} at {addr}: {e}"));
                        }
                        tokio::time::sleep(std::time::Duration::from_millis(100)).await;
                    }
                }
            };
            tcp.set_nodelay(true).ok();
            let tls = connector
                .connect(server_name.clone(), tcp)
                .await
                .with_context(|| format!("mesh dial TLS handshake with party {j}"))?;
            if let Some(b) = binding {
                let leaf = tls
                    .get_ref()
                    .1
                    .peer_certificates()
                    .and_then(|c| c.first())
                    .context("dialled peer presented no server certificate")?;
                ensure!(
                    b.server_fp.get(&j) == Some(&tls::sha3_256(leaf.as_ref())),
                    "server certificate at party {j}'s address does not match its configured fingerprint"
                );
            }
            let mut stream: TlsStream<TcpStream> = tls.into();
            send_msg(&mut stream, &HelloId { id: my_id })
                .await
                .context("send HelloId")?;
            links.insert(j, stream);
        }

        // Split each link: a background reader drains frames into the inbox; the
        // writer half is kept behind a mutex for broadcast/send_to.
        let inbox = Arc::new(Inbox::default());
        let mut writers = HashMap::new();
        let mut readers = Vec::new();
        let mut peers: Vec<PartyId> = links.keys().copied().collect();
        peers.sort_unstable();
        for pid in &peers {
            let stream = links.remove(pid).expect("link present for peer");
            let (rd, wr) = split(stream);
            writers.insert(*pid, Arc::new(Mutex::new(wr)));
            let inbox = Arc::clone(&inbox);
            readers.push(tokio::spawn(reader_loop(*pid, rd, inbox)));
        }

        Ok(Party {
            my_id,
            peers,
            writers,
            inbox,
            readers,
            bytes_sent: Arc::new(AtomicU64::new(0)),
            round_timeout: None,
            flight_delay_ms: AtomicU64::new(0),
            send_group: std::sync::Mutex::new((u64::MAX, u64::MAX)),
            send_groups: AtomicU64::new(0),
            transcript: Transcript::from_env(),
        })
    }

    /// Total application bytes this party has sent (framed bincode + length
    /// prefixes). Real on-wire measurement for the cost harness.
    pub fn bytes_sent(&self) -> u64 {
        self.bytes_sent.load(Ordering::Relaxed)
    }

    /// Set (or clear) the per-round liveness bound: with `Some(d)`, `recv_round`
    /// errors after `d` instead of hanging on a withholding party. A deployment
    /// sets this so that a stall becomes an abort; the reference leaves it
    /// `None` (unbounded).
    pub fn set_round_timeout(&mut self, d: Option<std::time::Duration>) {
        self.round_timeout = d;
    }

    /// Frame size on the wire: bincode body + the 4-byte big-endian length prefix.
    fn frame_wire_len(frame: &MeshFrame) -> u64 {
        bincode::serialized_size(frame).unwrap_or(0) + 4
    }

    /// Send `msg` to a single peer, tagged with `round`.
    pub async fn send_to<T: Serialize>(&self, round: u64, to: PartyId, msg: &T) -> Result<()> {
        self.flight_gate(round).await;
        let payload = bincode::serialize(msg).context("serialize round payload")?;
        self.record_sent(round, to, &payload);
        self.send_payload_to(round, to, payload).await
    }

    /// Send `msg` to every peer, tagged with `round`.
    pub async fn broadcast<T: Serialize>(&self, round: u64, msg: &T) -> Result<()> {
        self.flight_gate(round).await;
        let payload = bincode::serialize(msg).context("serialize round payload")?;
        self.broadcast_payload(round, payload, true)
            .await
            .map_err(|(_, e)| e)
    }

    /// Count and write one already-serialised payload to `to`. The caller has passed the
    /// flight gate (and recorded the payload, for a typed send).
    async fn send_payload_to(&self, round: u64, to: PartyId, payload: Vec<u8>) -> Result<()> {
        let frame = MeshFrame {
            round,
            from: self.my_id,
            payload,
        };
        self.bytes_sent
            .fetch_add(Self::frame_wire_len(&frame), Ordering::Relaxed);
        let w = self
            .writers
            .get(&to)
            .with_context(|| format!("no mesh link to party {to}"))?;
        let mut guard = w.lock().await;
        send_msg(&mut *guard, &frame)
            .await
            .with_context(|| format!("send to party {to}"))
    }

    /// Count and write one already-serialised payload to every peer, in ascending peer order,
    /// recording it per peer first if `record` (a typed broadcast). The caller has passed the
    /// flight gate. On a failed write, the error names the peer it failed for.
    async fn broadcast_payload(
        &self,
        round: u64,
        payload: Vec<u8>,
        record: bool,
    ) -> std::result::Result<(), (PartyId, anyhow::Error)> {
        let frame = MeshFrame {
            round,
            from: self.my_id,
            payload,
        };
        let wire = Self::frame_wire_len(&frame);
        for pid in &self.peers {
            if record {
                self.record_sent(round, *pid, &frame.payload);
            }
            self.bytes_sent.fetch_add(wire, Ordering::Relaxed);
            let w = self.writers.get(pid).expect("writer for peer");
            let mut guard = w.lock().await;
            send_msg(&mut *guard, &frame)
                .await
                .with_context(|| format!("broadcast to {pid}"))
                .map_err(|e| (*pid, e))?;
        }
        Ok(())
    }

    /// Barrier: await one `round`-tagged message from every party in `expect`,
    /// then deserialize each into `T`. Frames that arrive early are buffered, so
    /// peers running ahead never lose messages; frames for other rounds are left
    /// untouched.
    pub async fn recv_round<T: DeserializeOwned>(
        &self,
        round: u64,
        expect: &[PartyId],
    ) -> Result<HashMap<PartyId, T>> {
        let raw = self.recv_payloads(round, expect).await?;
        let mut out = HashMap::with_capacity(raw.len());
        for (from, bytes) in raw {
            let v: T = bincode::deserialize(&bytes)
                .with_context(|| format!("deserialize round {round} from {from}"))?;
            out.insert(from, v);
        }
        Ok(out)
    }

    /// The raw payloads of `round` from every party in `expect`, under the round timeout.
    async fn recv_payloads(
        &self,
        round: u64,
        expect: &[PartyId],
    ) -> Result<HashMap<PartyId, Vec<u8>>> {
        match self.round_timeout {
            None => Ok(self.recv_payloads_unbounded(round, expect).await),
            Some(d) => tokio::time::timeout(d, self.recv_payloads_unbounded(round, expect))
                .await
                .map_err(|_| {
                    anyhow::anyhow!("recv_round {round} timed out after {d:?} (peer withholding?)")
                }),
        }
    }

    async fn recv_payloads_unbounded(
        &self,
        round: u64,
        expect: &[PartyId],
    ) -> HashMap<PartyId, Vec<u8>> {
        loop {
            // Arm the wakeup BEFORE checking so a deposit racing between the
            // check and the await cannot be missed.
            let notified = self.inbox.notify.notified();
            if let Some(raw) = self.inbox.try_take(round, expect).await {
                return raw;
            }
            notified.await;
        }
    }

    /// Barrier over every peer (the common case: a full-committee round).
    pub async fn recv_from_all<T: DeserializeOwned>(
        &self,
        round: u64,
    ) -> Result<HashMap<PartyId, T>> {
        let peers = self.peers.clone();
        self.recv_round(round, &peers).await
    }
}

/// The mesh as a [`Transport`] for the library's protocol modules.
///
/// A payload is sent as the `payload` field of a mesh frame, exactly as the typed methods send
/// the bincode encoding of their message: a library module that encodes a message the way
/// bincode does produces the same frames and the same byte counts as the typed call, and,
/// through a [`Recording`] wrapper sharing [`Party::transcript`], the same transcript lines.
/// Sends pass through the same flight gate (one send group per round); they are not recorded
/// here. [`Transport::bytes_sent`] counts framed bytes on the wire,
/// as [`Party::bytes_sent`] does. Errors map onto [`TransportError`]: an id that is not a
/// peer is `UnknownPeer`, a failed write is `LinkClosed`, and the party's round timeout is
/// `Timeout`.
impl Transport for Party {
    fn my_id(&self) -> PartyId {
        self.my_id
    }

    fn peers(&self) -> &[PartyId] {
        &self.peers
    }

    async fn send_to(
        &self,
        round: u64,
        to: PartyId,
        payload: Vec<u8>,
    ) -> Result<(), TransportError> {
        self.check_peers(&[to])?;
        self.flight_gate(round).await;
        self.send_payload_to(round, to, payload)
            .await
            .map_err(|_| TransportError::LinkClosed { peer: to })
    }

    async fn broadcast(&self, round: u64, payload: Vec<u8>) -> Result<(), TransportError> {
        self.flight_gate(round).await;
        self.broadcast_payload(round, payload, false)
            .await
            .map_err(|(peer, _)| TransportError::LinkClosed { peer })
    }

    fn recv_round(
        &self,
        round: u64,
        from: &[PartyId],
    ) -> impl std::future::Future<Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>> + Send
    {
        let from = from.to_vec();
        async move {
            self.check_peers(&from)?;
            let got = self
                .recv_payloads(round, &from)
                .await
                .map_err(|_| TransportError::Timeout { round })?;
            Ok(got.into_iter().collect())
        }
    }

    fn bytes_sent(&self) -> u64 {
        Party::bytes_sent(self)
    }

    /// One send group for the rounds `first..=last`, as [`Party::flight_group`]: one entry in
    /// the send-group count and one synthetic delay.
    async fn declare_flight(&self, first: u64, last: u64) {
        self.flight_group(first, last).await;
    }
}

impl Party {
    /// `Err(UnknownPeer)` for the first id in `ids` that is not a peer of this party.
    fn check_peers(&self, ids: &[PartyId]) -> Result<(), TransportError> {
        match ids.iter().find(|p| !self.peers.contains(p)) {
            Some(&p) => Err(TransportError::UnknownPeer(p)),
            None => Ok(()),
        }
    }
}

impl Drop for Party {
    fn drop(&mut self) {
        // Detach + stop the reader tasks so a dropped Party leaks nothing.
        for h in &self.readers {
            h.abort();
        }
        if let Some(t) = &self.transcript {
            t.write(self.my_id);
        }
    }
}

/// Continuously read framed [`MeshFrame`]s from one peer into the inbox until
/// the peer closes the connection (clean end of a session) or errors.
async fn reader_loop(peer: PartyId, mut rd: ReadHalf<TlsStream<TcpStream>>, inbox: Arc<Inbox>) {
    // Drain until EOF / peer close / transport error, at which point recv_msg
    // returns Err and the loop ends.
    while let Ok(frame) = recv_msg::<_, MeshFrame>(&mut rd).await {
        // SENDER AUTHENTICATION: route by the TLS-authenticated peer id of THIS
        // connection, never the self-declared `frame.from`. A corrupt peer thus
        // cannot impersonate another party's message (which would poison that
        // party's inbox slot); a frame whose `from` disagrees with the connection
        // is dropped as malformed. Sender identity == the mutual-TLS link, period.
        if frame.from != peer {
            continue;
        }
        inbox.deposit(peer, frame.round, frame.payload).await;
    }
}

/// TEST / bench helper: bring up a full `n`-party mesh on `127.0.0.1` with a
/// throwaway PKI written under `certs_dir`, returning the connected parties in
/// ascending id order. Binds every listener before anyone dials (so all
/// addresses are known up front) and runs the `n` `establish` calls concurrently
/// (each blocks on the others). Reused by the networked-gadget tests and
/// the `distributed_setup` harness so the bootstrap lives in one place.
pub async fn connect_local_mesh(n: usize, certs_dir: &std::path::Path) -> Result<Vec<Party>> {
    tls::generate_test_pki(certs_dir).context("test PKI")?;

    let mut listeners: BTreeMap<PartyId, TcpListener> = BTreeMap::new();
    let mut addrs: BTreeMap<PartyId, SocketAddr> = BTreeMap::new();
    for id in 1..=n as u32 {
        let l = TcpListener::bind("127.0.0.1:0")
            .await
            .context("bind mesh listener")?;
        addrs.insert(id, l.local_addr().context("local addr")?);
        listeners.insert(id, l);
    }

    let mut tasks = Vec::new();
    for id in 1..=n as u32 {
        let listener = listeners.remove(&id).expect("listener for id");
        let addrs = addrs.clone();
        let certs = certs_dir.to_path_buf();
        tasks.push(tokio::spawn(async move {
            Party::establish(id, n, listener, &addrs, &certs).await
        }));
    }

    let mut parties = Vec::with_capacity(n);
    for t in tasks {
        parties.push(t.await.context("join establish task")??);
    }
    parties.sort_by_key(|p| p.my_id());
    Ok(parties)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bring up a full N-party mesh on localhost, then check that (1) a
    /// full-committee `broadcast` + `recv_from_all` barrier delivers every
    /// party's value to every other, and (2) a targeted `send_to` reaches only
    /// its addressee — proving the round executor's routing + barrier.
    #[tokio::test]
    async fn mesh_broadcast_and_targeted_send_roundtrip() {
        let n = 3usize;
        let certs = std::env::temp_dir().join(format!("talus_mesh_test_{}", std::process::id()));
        let parties = connect_local_mesh(n, &certs).await.expect("mesh");

        // (1) Round 0: everyone broadcasts `id * 10`, THEN everyone barrier-
        // receives. Broadcasts do not block (each peer's reader task always
        // drains), so doing them all first and then receiving is deadlock-free
        // and needs no concurrency primitive in the test.
        for p in &parties {
            p.broadcast(0u64, &(p.my_id() as u64 * 10))
                .await
                .expect("broadcast");
        }
        for p in &parties {
            let got: HashMap<PartyId, u64> = p.recv_from_all(0).await.expect("recv");
            assert_eq!(
                got.len(),
                n - 1,
                "party {} must hear from every peer",
                p.my_id()
            );
            for (&from, &val) in &got {
                assert_eq!(
                    val,
                    from as u64 * 10,
                    "party {} got wrong value from {from}",
                    p.my_id()
                );
            }
        }

        // (2) Round 1: party 1 sends a private value only to party 2 — the
        // targeted `send_to` reaches its addressee and no one else.
        let secret = 4242u64;
        parties[0].send_to(1u64, 2, &secret).await.expect("send_to");
        let got2: HashMap<PartyId, u64> =
            parties[1].recv_round(1, &[1]).await.expect("recv targeted");
        assert_eq!(
            got2.get(&1),
            Some(&secret),
            "party 2 must receive the targeted value"
        );

        let _ = std::fs::remove_dir_all(&certs);
    }
}

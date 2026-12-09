//! Test shim for the mesh party the frozen masks, opening, entry and round-1 code talks to: the
//! methods it calls, over an in-process endpoint, with every sent payload recorded.

use std::collections::HashMap;
use std::sync::Mutex;

use anyhow::{anyhow, Context, Result};
use serde::de::DeserializeOwned;
use serde::Serialize;
use talus_mpc::transport::{InProcessTransport, Transport};

/// One sent payload: (round, recipient, payload).
pub type Sent = (u64, u32, Vec<u8>);

/// The frozen code's view of `net_mesh::Party`.
pub struct Party {
    end: InProcessTransport,
    sent: Mutex<Vec<Sent>>,
}

impl Party {
    pub fn new(end: InProcessTransport) -> Self {
        Self { end, sent: Mutex::new(Vec::new()) }
    }

    pub fn my_id(&self) -> u32 {
        self.end.my_id()
    }

    pub fn bytes_sent(&self) -> u64 {
        self.end.bytes_sent()
    }

    /// The peers' ids.
    pub fn peer_ids(&self) -> Vec<u32> {
        self.end.peers().to_vec()
    }

    /// The mesh counts send groups for the measurement lines; the shim does not.
    pub fn send_groups(&self) -> u64 {
        0
    }

    /// As the mesh: `msg` encoded with bincode 1 is the payload.
    pub async fn send_to<T: Serialize>(&self, round: u64, to: u32, msg: &T) -> Result<()> {
        let payload = bincode::serialize(msg).context("serialize round payload")?;
        self.sent.lock().unwrap().push((round, to, payload.clone()));
        self.end.send_to(round, to, payload).await.map_err(|e| anyhow!("{e}"))
    }

    /// As the mesh: the same payload to every peer, in ascending id order.
    pub async fn broadcast<T: Serialize>(&self, round: u64, msg: &T) -> Result<()> {
        let payload = bincode::serialize(msg).context("serialize round payload")?;
        for &to in self.end.peers() {
            self.sent.lock().unwrap().push((round, to, payload.clone()));
        }
        self.end.broadcast(round, payload).await.map_err(|e| anyhow!("{e}"))
    }

    /// As the mesh: one payload of `round` from each party in `from`, decoded with bincode 1.
    pub async fn recv_round<T: DeserializeOwned>(&self, round: u64, from: &[u32]) -> Result<HashMap<u32, T>> {
        let raw = self.end.recv_round(round, from).await.map_err(|e| anyhow!("{e}"))?;
        let mut out = HashMap::new();
        for (sender, bytes) in raw {
            let v: T = bincode::deserialize(&bytes).with_context(|| format!("deserialize round {round} from {sender}"))?;
            out.insert(sender, v);
        }
        Ok(out)
    }

    /// As the mesh: one payload of `round` from every peer.
    pub async fn recv_from_all<T: DeserializeOwned>(&self, round: u64) -> Result<HashMap<u32, T>> {
        let peers = self.end.peers().to_vec();
        self.recv_round(round, &peers).await
    }

    /// The payloads sent.
    pub fn into_record(self) -> Vec<Sent> {
        self.sent.into_inner().unwrap()
    }
}

//! Test shim for the mesh party the frozen generator talks to: the methods it calls, over an
//! in-process endpoint, with every sent payload recorded.

use std::collections::HashMap;
use std::sync::Mutex;

use anyhow::{anyhow, Context, Result};
use serde::de::DeserializeOwned;
use serde::Serialize;
use talus_mpc::transport::{InProcessTransport, Transport};

/// One sent payload: (round, recipient, payload).
pub type Sent = (u64, u32, Vec<u8>);

/// The frozen generator's view of `net_mesh::Party`.
pub struct Party {
    end: InProcessTransport,
    sent: Mutex<Vec<Sent>>,
    groups: Mutex<Vec<(u64, u64)>>,
}

impl Party {
    pub fn new(end: InProcessTransport) -> Self {
        Self { end, sent: Mutex::new(Vec::new()), groups: Mutex::new(Vec::new()) }
    }

    pub fn my_id(&self) -> u32 {
        self.end.my_id()
    }

    pub fn bytes_sent(&self) -> u64 {
        self.end.bytes_sent()
    }

    /// As the mesh: `msg` encoded with bincode 1 is the payload.
    pub async fn send_to<T: Serialize>(&self, round: u64, to: u32, msg: &T) -> Result<()> {
        let payload = bincode::serialize(msg).context("serialize round payload")?;
        self.sent.lock().unwrap().push((round, to, payload.clone()));
        self.end.send_to(round, to, payload).await.map_err(|e| anyhow!("{e}"))
    }

    /// As the mesh: one payload of `round` from every peer, decoded with bincode 1.
    pub async fn recv_from_all<T: DeserializeOwned>(&self, round: u64) -> Result<HashMap<u32, T>> {
        let raw = self.end.recv_round(round, self.end.peers()).await.map_err(|e| anyhow!("{e}"))?;
        let mut out = HashMap::new();
        for (from, bytes) in raw {
            let v: T = bincode::deserialize(&bytes).with_context(|| format!("deserialize round {round} from {from}"))?;
            out.insert(from, v);
        }
        Ok(out)
    }

    /// As the mesh: one send group for rounds `lo..=hi` (recorded).
    pub async fn flight_group(&self, lo: u64, hi: u64) {
        self.groups.lock().unwrap().push((lo, hi));
    }

    /// The payloads sent and the send groups declared.
    pub fn into_record(self) -> (Vec<Sent>, Vec<(u64, u64)>) {
        (self.sent.into_inner().unwrap(), self.groups.into_inner().unwrap())
    }
}

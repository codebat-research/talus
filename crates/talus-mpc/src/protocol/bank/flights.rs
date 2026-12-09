//! Message flights of the bank generation, with their cost accounting.
//!
//! **What.** A flight is one round in which a party sends one message to each peer and then
//! receives one from each. [`Flights`] numbers the rounds of a generation run consecutively
//! from its first round, sends and receives byte payloads through the [`Transport`], and keeps
//! the per-stage costs (bytes sent, time, flights) that the run reports.
//!
//! **How to use.** Create one per generation run with its first round; call
//! [`Flights::exchange`] (one message per peer) or [`Flights::exchange_same`] (the same message
//! to every peer), and [`Flights::mark`] at the end of each stage.
//!
//! **How it works.** Each flight advances the round counter by one and uses the new value. A
//! payload is encoded as bincode 1 encodes a `Vec<u8>` (a little-endian `u64` length, then the
//! bytes), the encoding the networked run uses for its byte messages. Received payloads are
//! keyed by the authenticated sender; the party's own message is added under its own id, so
//! the result always holds one message per committee member.

use std::collections::BTreeMap;
use std::time::Instant;

use super::super::{Ctx, ProtocolError};
use super::{Encoding, HashCounts, StageCost};
use crate::transport::{Round, Transport};
use talus_core::sharing::PartyId;

/// Bytes of the length prefix of an encoded byte vector (bincode 1: `u64`).
const LENGTH_PREFIX_BYTES: usize = 8;

/// `bytes` as bincode 1 encodes a `Vec<u8>`.
pub(super) fn encode_bytes(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(LENGTH_PREFIX_BYTES + bytes.len());
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
    out
}

/// The bytes of a payload written by [`encode_bytes`]; `None` if the layout does not match.
pub(super) fn decode_bytes(payload: &[u8]) -> Option<Vec<u8>> {
    let prefix: [u8; LENGTH_PREFIX_BYTES] = payload.get(..LENGTH_PREFIX_BYTES)?.try_into().ok()?;
    let length = usize::try_from(u64::from_le_bytes(prefix)).ok()?;
    let body = &payload[LENGTH_PREFIX_BYTES..];
    (body.len() == length).then(|| body.to_vec())
}

/// The message state of one generation run at one party.
pub(super) struct Flights<'a, T> {
    pub(super) ctx: Ctx<'a, T>,
    /// The context string of the run (binds coins, chunks and the VALID manifest).
    pub(super) context: String,
    pub(super) encoding: Encoding,
    /// The last round used.
    pub(super) round: Round,
    /// Flights so far (a chunked flight counts once).
    pub(super) flights: u64,
    /// Frames sent by chunked flights.
    pub(super) chunk_frames_sent: usize,
    /// Hash evaluations of the paper encoding.
    pub(super) hash_counts: HashCounts,
    /// The expansion input of the shuffle coin (paper encoding), from which the supplier
    /// permutations are derived.
    pub(super) shuffle_input: Option<Vec<u8>>,
    stages: Vec<StageCost>,
    stage_start: Instant,
    stage_bytes: u64,
    stage_flights: u64,
}

impl<'a, T: Transport> Flights<'a, T> {
    /// The state of a run whose first flight uses round `first_round + 1`.
    pub(super) fn new(
        ctx: Ctx<'a, T>,
        context: &str,
        encoding: Encoding,
        first_round: Round,
    ) -> Self {
        Self {
            ctx,
            context: context.to_string(),
            encoding,
            round: first_round,
            flights: 0,
            chunk_frames_sent: 0,
            hash_counts: HashCounts::default(),
            shuffle_input: None,
            stages: Vec::new(),
            stage_start: Instant::now(),
            stage_bytes: ctx.net().bytes_sent(),
            stage_flights: 0,
        }
    }

    /// The committee size.
    pub(super) fn n(&self) -> usize {
        self.ctx.committee_size()
    }

    /// This party's index (`id - 1`).
    pub(super) fn me(&self) -> usize {
        self.ctx.my_id() as usize - 1
    }

    /// Send `messages[x]` to party `x + 1` for every peer, in a new round, then receive one
    /// message from every peer; returns every member's message, this party's own included.
    pub(super) async fn exchange(
        &mut self,
        mut messages: Vec<Vec<u8>>,
    ) -> Result<Vec<Vec<u8>>, ProtocolError> {
        let me = self.me();
        let own = std::mem::take(&mut messages[me]);
        self.round += 1;
        self.flights += 1;
        for &peer in self.ctx.net().peers() {
            let payload = encode_bytes(&messages[peer as usize - 1]);
            self.ctx.net().send_to(self.round, peer, payload).await?;
        }
        let mut received = self.receive().await?;
        received.insert(self.ctx.my_id(), own);
        Ok(received.into_values().collect())
    }

    /// [`Flights::exchange`] with the same message `mine` to every peer.
    pub(super) async fn exchange_same(
        &mut self,
        mine: Vec<u8>,
    ) -> Result<Vec<Vec<u8>>, ProtocolError> {
        let messages = vec![mine; self.n()];
        self.exchange(messages).await
    }

    /// One message from every peer in the current round.
    async fn receive(&self) -> Result<BTreeMap<PartyId, Vec<u8>>, ProtocolError> {
        let round = self.round;
        let raw = self
            .ctx
            .net()
            .recv_round(round, self.ctx.net().peers())
            .await?;
        let mut out = BTreeMap::new();
        for (from, payload) in raw {
            let bytes = decode_bytes(&payload).ok_or(ProtocolError::Malformed { round, from })?;
            out.insert(from, bytes);
        }
        Ok(out)
    }

    /// Close the current stage under `name`: record the bytes sent, the time and the flights
    /// since the previous mark.
    pub(super) fn mark(&mut self, name: &'static str) {
        let bytes = self.ctx.net().bytes_sent();
        self.stages.push(StageCost {
            name,
            bytes: bytes - self.stage_bytes,
            seconds: self.stage_start.elapsed().as_secs_f64(),
            flights: self.flights - self.stage_flights,
        });
        self.stage_bytes = bytes;
        self.stage_start = Instant::now();
        self.stage_flights = self.flights;
    }

    /// The stages recorded so far.
    pub(super) fn take_stages(&mut self) -> Vec<StageCost> {
        std::mem::take(&mut self.stages)
    }
}

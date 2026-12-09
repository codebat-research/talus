//! Chunked flights: one large logical message per peer, sent as a fixed number of frames.
//!
//! **What.** [`Flights::chunked_exchange`] sends one logical message to each peer, split into
//! frames of at most `chunk_bytes` bytes, and reassembles the messages it receives. Every
//! frame carries the flight's context hash, its index, the frame count, its offset and the
//! declared total length; the receiver accepts a message only if the frames are consecutive,
//! gap-free, consistent and complete, and only then hands it to the caller.
//!
//! **How to use.** Pass the phase name, this party's message per member (its own entry is not
//! sent) and the public bound `max_total` on any message's length. The frame count is
//! `ceil(max_total / chunk_bytes)` (at least 1) for every party, so it does not depend on the
//! message contents.
//!
//! **How it works.** Frame `c` of every message goes out in round `first + c`; the rounds of one
//! flight are declared to the transport as one flight ([`Transport::declare_flight`]). A frame
//! is encoded as bincode 1 encodes the struct (context: 32 bytes, index and count: `u32`,
//! offset and total: `u64`, all little-endian, then the data as a byte vector with a `u64`
//! length). The frames to each recipient are offered to the fault injector at
//! `FaultPoint::Chunk` before they are sent.

use std::collections::BTreeMap;

use sha3::{Digest, Sha3_256};

use super::super::{tamper, ProtocolError};
use super::flights::Flights;
use crate::transport::{Round, Transport};
use talus_core::sharing::PartyId;

/// Domain tag of the context hash of a chunked flight.
const CHUNK_CONTEXT_TAG: &[u8] = b"v593|chunk|";
/// Bytes of the fixed part of an encoded frame: context, index, count, offset, total, data length.
const FRAME_HEADER_BYTES: usize = 32 + 4 + 4 + 8 + 8 + 8;

/// One frame of a chunked message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChunkFrame {
    /// Position of the frame in the flight, from 0.
    pub index: u32,
    /// Number of frames of the flight.
    pub count: u32,
    /// Offset of `data` in the logical message.
    pub offset: u64,
    /// Declared length of the logical message.
    pub total: u64,
    /// The bytes of the message in this frame.
    pub data: Vec<u8>,
}

impl ChunkFrame {
    /// The frame's wire encoding under the flight context `context`.
    fn encode(&self, context: &[u8; 32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(FRAME_HEADER_BYTES + self.data.len());
        out.extend_from_slice(context);
        out.extend_from_slice(&self.index.to_le_bytes());
        out.extend_from_slice(&self.count.to_le_bytes());
        out.extend_from_slice(&self.offset.to_le_bytes());
        out.extend_from_slice(&self.total.to_le_bytes());
        out.extend_from_slice(&(self.data.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.data);
        out
    }

    /// The context and frame of an encoded frame; `None` if the layout does not match.
    fn decode(payload: &[u8]) -> Option<([u8; 32], ChunkFrame)> {
        let header = payload.get(..FRAME_HEADER_BYTES)?;
        let context: [u8; 32] = header[..32].try_into().ok()?;
        let u32_at = |at: usize| u32::from_le_bytes(header[at..at + 4].try_into().unwrap());
        let u64_at = |at: usize| u64::from_le_bytes(header[at..at + 8].try_into().unwrap());
        let data_len = usize::try_from(u64_at(56)).ok()?;
        let data = &payload[FRAME_HEADER_BYTES..];
        if data.len() != data_len {
            return None;
        }
        let frame = ChunkFrame {
            index: u32_at(32),
            count: u32_at(36),
            offset: u64_at(40),
            total: u64_at(48),
            data: data.to_vec(),
        };
        Some((context, frame))
    }
}

/// The frames of `data` for a flight of `count` frames of `chunk_bytes` bytes.
fn split(data: &[u8], count: usize, chunk_bytes: usize) -> Vec<ChunkFrame> {
    (0..count)
        .map(|c| {
            let lo = (c * chunk_bytes).min(data.len());
            let hi = ((c + 1) * chunk_bytes).min(data.len());
            ChunkFrame {
                index: c as u32,
                count: count as u32,
                offset: lo as u64,
                total: data.len() as u64,
                data: data[lo..hi].to_vec(),
            }
        })
        .collect()
}

/// Reassembly of the messages of one chunked flight.
struct Assembly {
    context: [u8; 32],
    count: u32,
    max_total: usize,
    messages: BTreeMap<PartyId, (u64, Vec<u8>)>,
}

impl Assembly {
    /// Add frame `c` from `from`, after checking it against the flight and the frames before it.
    fn add(
        &mut self,
        c: usize,
        from: PartyId,
        context: [u8; 32],
        frame: ChunkFrame,
    ) -> Result<(), ProtocolError> {
        if context != self.context || frame.index != c as u32 || frame.count != self.count {
            return Err(rejected(format!(
                "chunk {c} from {from}: context/index/count mismatch"
            )));
        }
        let (total, message) = self
            .messages
            .entry(from)
            .or_insert((frame.total, Vec::new()));
        if *total != frame.total || frame.total as usize > self.max_total {
            return Err(rejected(format!(
                "chunk {c} from {from}: declared total changed or exceeds the public bound"
            )));
        }
        if frame.offset != message.len() as u64 {
            return Err(rejected(format!(
                "chunk {c} from {from}: offset {} != expected {} (duplicate or gap)",
                frame.offset,
                message.len()
            )));
        }
        message.extend_from_slice(&frame.data);
        Ok(())
    }

    /// The complete messages, after checking every one against its declared length.
    fn finish(self) -> Result<BTreeMap<PartyId, Vec<u8>>, ProtocolError> {
        let mut out = BTreeMap::new();
        for (from, (total, message)) in self.messages {
            if message.len() as u64 != total {
                return Err(rejected(format!(
                    "logical message from {from}: assembled {} B != declared {} B (truncated)",
                    message.len(),
                    total
                )));
            }
            out.insert(from, message);
        }
        Ok(out)
    }
}

fn rejected(why: String) -> ProtocolError {
    ProtocolError::CheckFailed(why)
}

impl<T: Transport> Flights<'_, T> {
    /// The context hash of the chunked flight `phase` that starts after the current round.
    fn chunk_context(&self, phase: &str) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(CHUNK_CONTEXT_TAG);
        h.update(self.context.as_bytes());
        h.update(b"|");
        h.update(phase.as_bytes());
        h.update(self.round.to_le_bytes());
        h.finalize().into()
    }

    /// Send `messages[x]` to party `x + 1` (every peer) as one chunked flight named `phase`, and
    /// return every peer's reassembled message keyed by sender. Fails with
    /// [`ProtocolError::Shape`] if an own message exceeds `max_total`, and with
    /// [`ProtocolError::CheckFailed`] if a received frame is inconsistent or a message
    /// incomplete.
    pub(super) async fn chunked_exchange(
        &mut self,
        phase: &'static str,
        messages: &[Vec<u8>],
        max_total: usize,
        chunk_bytes: usize,
    ) -> Result<BTreeMap<PartyId, Vec<u8>>, ProtocolError> {
        if chunk_bytes == 0 {
            return Err(ProtocolError::Shape("chunk size 0".into()));
        }
        let context = self.chunk_context(phase);
        let count = max_total.div_ceil(chunk_bytes).max(1);
        self.flights += 1;
        let first: Round = self.round + 1;
        self.round += count as u64;
        self.ctx
            .net()
            .declare_flight(first, first + count as u64 - 1)
            .await;
        let frames = self.frames_per_peer(phase, messages, max_total, count, chunk_bytes)?;
        for c in 0..count {
            for (&peer, peer_frames) in &frames {
                let payload = peer_frames[c].encode(&context);
                self.ctx
                    .net()
                    .send_to(first + c as u64, peer, payload)
                    .await?;
                self.chunk_frames_sent += 1;
            }
        }
        self.receive_chunks(context, count, max_total, first).await
    }

    /// The frames to each peer, after the fault injector has seen them.
    fn frames_per_peer(
        &self,
        phase: &'static str,
        messages: &[Vec<u8>],
        max_total: usize,
        count: usize,
        chunk_bytes: usize,
    ) -> Result<BTreeMap<PartyId, Vec<ChunkFrame>>, ProtocolError> {
        let mut out = BTreeMap::new();
        for &peer in self.ctx.net().peers() {
            let data = &messages[peer as usize - 1];
            if data.len() > max_total {
                return Err(ProtocolError::Shape(
                    "own logical message exceeds the public bound".into(),
                ));
            }
            let mut frames = split(data, count, chunk_bytes);
            tamper!(
                self.ctx,
                Chunk,
                Chunks {
                    flight: phase,
                    to: peer,
                    frames: &mut frames
                }
            );
            if frames.len() != count {
                return Err(ProtocolError::Shape("frame count changed".into()));
            }
            out.insert(peer, frames);
        }
        Ok(out)
    }

    /// Receive and reassemble the `count` frames of every peer, from round `first` on.
    async fn receive_chunks(
        &self,
        context: [u8; 32],
        count: usize,
        max_total: usize,
        first: Round,
    ) -> Result<BTreeMap<PartyId, Vec<u8>>, ProtocolError> {
        let mut assembly = Assembly {
            context,
            count: count as u32,
            max_total,
            messages: BTreeMap::new(),
        };
        for c in 0..count {
            let round = first + c as u64;
            let received = self
                .ctx
                .net()
                .recv_round(round, self.ctx.net().peers())
                .await?;
            for (from, payload) in received {
                let (ctx_hash, frame) =
                    ChunkFrame::decode(&payload).ok_or(ProtocolError::Malformed { round, from })?;
                assembly.add(c, from, ctx_hash, frame)?;
            }
        }
        assembly.finish()
    }
}

//! Length-prefixed bincode message framing shared by the distributed
//! coordinator and signer binaries.
//!
//! Wire format: a big-endian `u32` length prefix followed by the bincode body.
//! The helpers are generic over the underlying byte stream so the exact same
//! framing runs over a raw [`tokio::net::TcpStream`] or a `tokio_rustls` TLS
//! stream — the distributed reference simply runs this framing over the encrypted channel, so
//! no framing change was needed when TLS was introduced.

use anyhow::{Context, Result};
use serde::{de::DeserializeOwned, Serialize};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};

/// Maximum accepted frame body length (16 MiB). Guards against a malformed or
/// hostile length prefix triggering an unbounded allocation.
pub const MAX_FRAME_LEN: usize = 16 * 1024 * 1024;

/// Serialize `msg` with bincode and write it as one length-prefixed frame.
///
/// Generic over any async writer, so it works on both `TcpStream` and a
/// `tokio_rustls` TLS stream. The trailing `flush` guarantees the frame is
/// pushed through the TLS record layer rather than left buffered.
pub async fn send_msg<S, T>(stream: &mut S, msg: &T) -> Result<()>
where
    S: AsyncWrite + Unpin,
    T: Serialize,
{
    let bytes = bincode::serialize(msg).context("serialize")?;
    let len = u32::try_from(bytes.len()).context("frame too large for u32 length prefix")?;
    stream
        .write_all(&len.to_be_bytes())
        .await
        .context("write length")?;
    stream.write_all(&bytes).await.context("write body")?;
    stream.flush().await.context("flush")?;
    Ok(())
}

/// Read one length-prefixed frame and deserialize its bincode body into `T`.
///
/// Generic over any async reader, so it works on both `TcpStream` and a
/// `tokio_rustls` TLS stream.
pub async fn recv_msg<S, T>(stream: &mut S) -> Result<T>
where
    S: AsyncRead + Unpin,
    T: DeserializeOwned,
{
    let mut len_buf = [0u8; 4];
    stream
        .read_exact(&mut len_buf)
        .await
        .context("read length")?;
    let len = u32::from_be_bytes(len_buf) as usize;
    if len > MAX_FRAME_LEN {
        anyhow::bail!("frame length {} exceeds maximum {}", len, MAX_FRAME_LEN);
    }
    let mut body = vec![0u8; len];
    stream.read_exact(&mut body).await.context("read body")?;
    let msg = bincode::deserialize(&body).context("deserialize")?;
    Ok(msg)
}

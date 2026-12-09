//! Mutual-TLS smoke test for the distributed reference.
//!
//! Stands up the mutual-TLS server + client on a localhost socket using the
//! TEST-ONLY PKI, completes the handshake, and round-trips one length-prefixed
//! bincode message in each direction over the encrypted channel. This exercises
//! the exact production path: `tls::{server_config, client_config}` +
//! `framing::{send_msg, recv_msg}` over a `tokio_rustls` TLS stream.

use std::net::{Ipv4Addr, SocketAddr};

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use tokio::net::{TcpListener, TcpStream};
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::{TlsAcceptor, TlsConnector};

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::tls;

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Ping {
    seq: u32,
    note: String,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Pong {
    seq: u32,
    ok: bool,
}

#[tokio::test]
async fn mtls_handshake_and_roundtrip() -> Result<()> {
    // Mint a throwaway TEST-ONLY PKI into a unique temp dir.
    let dir = std::env::temp_dir().join(format!(
        "talus_mtls_smoke_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    tls::generate_test_pki(&dir).context("generate TEST-ONLY PKI")?;

    let server_config = tls::server_config(&dir).context("build mTLS server config")?;
    let client_config = tls::client_config(&dir).context("build mTLS client config")?;

    // Bind an ephemeral localhost port.
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0))
        .await
        .context("bind listener")?;
    let addr: SocketAddr = listener.local_addr().context("read local addr")?;

    // Server: accept one connection, TLS-accept (verifying the client cert),
    // receive the Ping, answer with a Pong.
    let acceptor = TlsAcceptor::from(server_config);
    let server = tokio::spawn(async move {
        let (tcp, _peer) = listener.accept().await.context("accept")?;
        let mut tls = acceptor
            .accept(tcp)
            .await
            .context("server-side handshake")?;
        let ping: Ping = recv_msg(&mut tls).await.context("server recv ping")?;
        let pong = Pong {
            seq: ping.seq,
            ok: ping.note == "hello-talus",
        };
        send_msg(&mut tls, &pong)
            .await
            .context("server send pong")?;
        anyhow::Ok(ping)
    });

    // Client: connect, TLS-connect (presenting the client cert + verifying the
    // server against the CA under the signer server name), send Ping, recv Pong.
    let connector = TlsConnector::from(client_config);
    let server_name =
        ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).context("build server name")?;
    let tcp = TcpStream::connect(addr).await.context("client connect")?;
    let mut tls = connector
        .connect(server_name, tcp)
        .await
        .context("client-side handshake")?;

    let ping = Ping {
        seq: 42,
        note: "hello-talus".to_string(),
    };
    send_msg(&mut tls, &ping)
        .await
        .context("client send ping")?;
    let pong: Pong = recv_msg(&mut tls).await.context("client recv pong")?;

    let server_ping = server.await.context("join server task")??;

    assert_eq!(server_ping, ping, "server received the exact ping bytes");
    assert_eq!(
        pong,
        Pong { seq: 42, ok: true },
        "client received the matching pong over the mTLS channel"
    );

    // Best-effort cleanup of the temp PKI.
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

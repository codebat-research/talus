//! Networked identity-binding test.
//!
//! Stands up the real mutual-TLS channel (signer server + coordinator client, TEST-ONLY
//! PKI) and runs the exact identity handshake the distributed binaries use: the coordinator
//! sends `CoordMessage::Hello { challenge }`, the signer answers
//! `SignerMessage::Ready { party_id, proof }`, and the coordinator authenticates the claimed
//! `party_id` with `blame::verify_identity` against the harness registry. This exercises the
//! production functions (`party_auth::{harness_identity, harness_registry}`,
//! `blame::{prove_identity, verify_identity}`) and wire messages over a real TLS stream.
//!
//! Teeth: an honest signer (claims its own id, signs with its own key) is ACCEPTED; a
//! malicious signer that claims another party's id but signs with the key it actually holds
//! is REJECTED — it cannot impersonate a party whose identity key it does not control.

use std::net::{Ipv4Addr, SocketAddr};

use anyhow::{Context, Result};
use tokio::net::{TcpListener, TcpStream};
use tokio_rustls::rustls::pki_types::ServerName;
use tokio_rustls::{TlsAcceptor, TlsConnector};

use talus_bench::framing::{recv_msg, send_msg};
use talus_bench::party_auth;
use talus_bench::protocol::{CoordMessage, SignerMessage};
use talus_bench::tls;
use talus_mpc::blame::{prove_identity, verify_identity};

const NUM_PARTIES: usize = 5;

/// Run one handshake over a real mTLS localhost channel. The signer CLAIMS `claimed_id` but
/// signs the coordinator's challenge with the identity key of `signing_party`. Returns
/// whether the coordinator authenticated the claim.
async fn coordinator_accepts(claimed_id: u32, signing_party: u32) -> Result<bool> {
    // Throwaway TEST-ONLY PKI.
    let dir = std::env::temp_dir().join(format!(
        "talus_party_id_{}_{}_{}",
        std::process::id(),
        claimed_id,
        signing_party,
    ));
    tls::generate_test_pki(&dir).context("generate TEST-ONLY PKI")?;
    let server_config = tls::server_config(&dir).context("server config")?;
    let client_config = tls::client_config(&dir).context("client config")?;

    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0))
        .await
        .context("bind")?;
    let addr: SocketAddr = listener.local_addr().context("local addr")?;

    // Signer (server): recv Hello, sign the challenge with `signing_party`'s key, answer
    // Ready claiming `claimed_id`.
    let acceptor = TlsAcceptor::from(server_config);
    let signer = tokio::spawn(async move {
        let (tcp, _peer) = listener.accept().await.context("accept")?;
        let mut tls = acceptor.accept(tcp).await.context("server handshake")?;
        let challenge = match recv_msg(&mut tls).await.context("recv Hello")? {
            CoordMessage::Hello { challenge } => challenge,
            _ => anyhow::bail!("expected Hello"),
        };
        let kp = party_auth::harness_identity(signing_party);
        let proof = prove_identity(&kp, &challenge);
        send_msg(
            &mut tls,
            &SignerMessage::Ready {
                party_id: claimed_id,
                proof,
            },
        )
        .await
        .context("send Ready")?;
        anyhow::Ok(())
    });

    // Coordinator (client): send Hello, recv Ready, verify against the registry.
    let connector = TlsConnector::from(client_config);
    let server_name = ServerName::try_from(tls::SIGNER_SERVER_NAME.to_string()).context("name")?;
    let tcp = TcpStream::connect(addr).await.context("connect")?;
    let mut tls = connector
        .connect(server_name, tcp)
        .await
        .context("client handshake")?;

    let challenge: [u8; 32] = rand::random();
    send_msg(&mut tls, &CoordMessage::Hello { challenge })
        .await
        .context("send Hello")?;
    let accepted = match recv_msg(&mut tls).await.context("recv Ready")? {
        SignerMessage::Ready { party_id, proof } => {
            let registry = party_auth::harness_registry(NUM_PARTIES);
            verify_identity(&registry, party_id, &challenge, &proof)
        }
        _ => anyhow::bail!("expected Ready"),
    };

    signer.await.context("join signer")??;
    let _ = std::fs::remove_dir_all(&dir);
    Ok(accepted)
}

/// An honest signer — claims its own id, signs with its own key — is authenticated.
#[tokio::test]
async fn honest_signer_is_authenticated() -> Result<()> {
    assert!(
        coordinator_accepts(2, 2).await?,
        "an honest signer proving its own id must be accepted"
    );
    Ok(())
}

/// A malicious signer that claims party 2's id but only holds party 3's identity key is
/// rejected — it cannot impersonate a party whose key it does not control. This is the
/// networked malicious-signer case: the coordinator refuses the connection rather than
/// binding party 2's slot to an impostor.
#[tokio::test]
async fn impersonating_signer_is_rejected() -> Result<()> {
    assert!(
        !coordinator_accepts(2, 3).await?,
        "a signer claiming party 2 while signing with party 3's key must be rejected"
    );
    Ok(())
}

//! Helpers for the protocol unit tests: a trusted test dealer for Shamir shares and Beaver
//! triples, reconstruction, and running every party of a committee on its own thread over an
//! [`InProcessNetwork`].

use std::future::Future;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::Thread;

use rand::Rng;
use rand_chacha::ChaCha20Rng;

use super::checked_open::{Triple, Q};
use crate::transport::{InProcessNetwork, InProcessTransport};
use talus_core::sharing::PartyId;

/// Shares of `value` for parties `1..=n` from a random polynomial of degree `t - 1`;
/// index `p - 1` holds party `p`'s share.
pub fn shamir(value: u64, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<u64> {
    let coefficients: Vec<u64> = std::iter::once(value % Q)
        .chain((1..t).map(|_| rng.gen_range(0..Q)))
        .collect();
    (1..=n as u64)
        .map(|x| {
            coefficients
                .iter()
                .rev()
                .fold(0, |acc, &c| (acc * x + c) % Q)
        })
        .collect()
}

/// Bit shares of `values` (each below `2^width`): result `[party][lane][bit]`.
pub fn deal_bits(
    values: &[u64],
    width: usize,
    t: usize,
    n: usize,
    rng: &mut ChaCha20Rng,
) -> Vec<Vec<Vec<u64>>> {
    let mut out = vec![vec![Vec::with_capacity(width); values.len()]; n];
    for (lane, &v) in values.iter().enumerate() {
        for i in 0..width {
            let shares = shamir((v >> i) & 1, t, n, rng);
            for p in 0..n {
                out[p][lane].push(shares[p]);
            }
        }
    }
    out
}

/// `count` Beaver triples: result `[party][triple]`.
pub fn deal_triples(count: usize, t: usize, n: usize, rng: &mut ChaCha20Rng) -> Vec<Vec<Triple>> {
    let mut out = vec![Vec::with_capacity(count); n];
    for _ in 0..count {
        let a = rng.gen_range(0..Q);
        let b = rng.gen_range(0..Q);
        let (sa, sb, sc) = (
            shamir(a, t, n, rng),
            shamir(b, t, n, rng),
            shamir(a * b % Q, t, n, rng),
        );
        for p in 0..n {
            out[p].push((sa[p] as u32, sb[p] as u32, sc[p] as u32));
        }
    }
    out
}

fn pow_mod(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1;
    base %= Q;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc * base % Q;
        }
        base = base * base % Q;
        exp >>= 1;
    }
    acc
}

/// The value with shares `shares[p - 1]` at parties `p = 1..=t` (Lagrange at 0).
pub fn reconstruct(shares: &[u64], t: usize) -> u64 {
    let mut acc = 0;
    for i in 1..=t as u64 {
        let (mut num, mut den) = (1, 1);
        for j in 1..=t as u64 {
            if i != j {
                num = num * j % Q;
                den = den * ((j + Q - i) % Q) % Q;
            }
        }
        let coefficient = num * pow_mod(den, Q - 2) % Q;
        acc = (acc + shares[i as usize - 1] % Q * coefficient) % Q;
    }
    acc
}

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

/// Run `f` to completion on this thread, parking while it is pending.
pub fn block_on<F: Future>(f: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut f = std::pin::pin!(f);
    loop {
        if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
        std::thread::park();
    }
}

/// Run `party(id, endpoint)` for parties `1..=n` of a fresh in-process network, each on its
/// own thread with its own endpoint; results in party order.
pub fn run_committee<R, F, Fut>(n: usize, party: F) -> Vec<R>
where
    R: Send,
    F: Fn(PartyId, InProcessTransport) -> Fut + Sync,
    Fut: Future<Output = R>,
{
    run_on(InProcessNetwork::new(n), n, party)
}

/// As [`run_committee`], with a round timeout: a party still waiting for a peer that has
/// aborted gets [`crate::transport::TransportError::Timeout`] after `timeout`.
pub fn run_committee_with_timeout<R, F, Fut>(
    n: usize,
    timeout: std::time::Duration,
    party: F,
) -> Vec<R>
where
    R: Send,
    F: Fn(PartyId, InProcessTransport) -> Fut + Sync,
    Fut: Future<Output = R>,
{
    run_on(
        InProcessNetwork::new(n).with_round_timeout(timeout),
        n,
        party,
    )
}

fn run_on<R, F, Fut>(net: InProcessNetwork, n: usize, party: F) -> Vec<R>
where
    R: Send,
    F: Fn(PartyId, InProcessTransport) -> Fut + Sync,
    Fut: Future<Output = R>,
{
    std::thread::scope(|s| {
        let handles: Vec<_> = (1..=n as PartyId)
            .map(|id| {
                let end = net.endpoint(id);
                let party = &party;
                s.spawn(move || block_on(party(id, end)))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("party thread"))
            .collect()
    })
}

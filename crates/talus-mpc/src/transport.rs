//! Message transport between the parties of a committee.
//!
//! **What.** [`Transport`] is the interface the protocol code uses to exchange messages: send a
//! payload to one party or to all peers, tagged with a round number, and wait for the payloads
//! of a round from a given set of parties. Payloads are opaque bytes; the protocol layer
//! serialises its own messages.
//!
//! **How to use.** Protocol functions take `&impl Transport` and never open sockets or name a
//! concrete network type. The networked runs use the mTLS mesh
//! (`talus_bench::net_mesh::Party` implements this trait); single-process tests use
//! [`InProcessNetwork`]:
//!
//! ```
//! use talus_mpc::transport::{InProcessNetwork, Transport};
//! # fn block_on<F: std::future::Future>(f: F) -> F::Output {
//! #     let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
//! #     let mut f = std::pin::pin!(f);
//! #     loop { if let std::task::Poll::Ready(v) = f.as_mut().poll(&mut cx) { return v; } }
//! # }
//! let net = InProcessNetwork::new(2);
//! let (a, b) = (net.endpoint(1), net.endpoint(2));
//! block_on(a.send_to(7, 2, b"hello".to_vec())).unwrap();
//! let got = block_on(b.recv_round(7, &[1])).unwrap();
//! assert_eq!(got[&1], b"hello");
//! ```
//!
//! Each party of a test runs its protocol function as its own future: on its own thread
//! with any `block_on`, or all on one thread with an async runtime or a `join`. A receive
//! that runs ahead of a peer waits for the peer's send instead of failing.
//!
//! **How it works.** A round number identifies one logical message flight. A receiver collects
//! exactly one payload per expected sender and round; payloads that arrive early are buffered
//! by the implementation. Sender identity is the authenticated link a payload arrived on,
//! never a field inside the payload. Broadcast is point-to-point sends to every peer, so it
//! gives no consistency guarantee against an equivocating sender; protocols that need one add
//! an echo step on top. A receive waits until every expected payload is there or the
//! implementation's round timeout (if any) runs out.
//!
//! The protocol modules in [`crate::protocol`] use this interface.

use std::collections::{BTreeMap, VecDeque};
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use talus_core::sharing::PartyId;

/// Identifies one logical message flight. Every message of a protocol run has a round number
/// that is unique within the run.
pub type Round = u64;

/// Why a transport operation failed. Any error aborts the protocol run; none of them
/// identifies a misbehaving party by itself.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum TransportError {
    /// The destination or an expected sender is not a peer of this party.
    UnknownPeer(PartyId),
    /// Not every expected payload of `round` arrived within the round timeout (a withholding
    /// or crashed peer).
    Timeout { round: Round },
    /// The link to `peer` is closed or failed.
    LinkClosed { peer: PartyId },
}

impl std::fmt::Display for TransportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnknownPeer(p) => write!(f, "party {p} is not a peer"),
            Self::Timeout { round } => write!(f, "round {round} timed out"),
            Self::LinkClosed { peer } => write!(f, "link to party {peer} closed"),
        }
    }
}

impl std::error::Error for TransportError {}

/// Authenticated point-to-point message exchange for one party of a committee.
///
/// The methods are `async`. Sends may complete immediately; [`Transport::recv_round`] waits
/// for the peers' messages.
pub trait Transport {
    /// This party's id.
    fn my_id(&self) -> PartyId;

    /// The other parties this party has a link to, in ascending order.
    fn peers(&self) -> &[PartyId];

    /// Send `payload` to party `to`, tagged with `round`. Fails with
    /// [`TransportError::UnknownPeer`] if `to` is not a peer, or when the link fails.
    fn send_to(
        &self,
        round: Round,
        to: PartyId,
        payload: Vec<u8>,
    ) -> impl Future<Output = Result<(), TransportError>> + Send;

    /// Send the same `payload` to every peer, tagged with `round`. This is a sequence of
    /// point-to-point sends, not a consistent broadcast.
    fn broadcast(
        &self,
        round: Round,
        payload: Vec<u8>,
    ) -> impl Future<Output = Result<(), TransportError>> + Send;

    /// Wait for one `round` payload from each party in `from` and return them keyed by the
    /// authenticated sender. Payloads for other rounds stay buffered. Fails with
    /// [`TransportError::UnknownPeer`] at once if a party in `from` is not a peer, and with
    /// [`TransportError::Timeout`] if the implementation's round timeout runs out first.
    fn recv_round(
        &self,
        round: Round,
        from: &[PartyId],
    ) -> impl Future<Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>> + Send;

    /// Application bytes this party has sent so far, for cost measurements. What is counted
    /// (payloads only, or payloads plus framing) is stated by each implementation.
    fn bytes_sent(&self) -> u64;

    /// Declare that the sends of rounds `first..=last` form one flight: one logical message
    /// split over several rounds, which the network delivers as one batch. The declaration
    /// changes no message; it only tells an implementation that accounts or delays per flight
    /// to treat those rounds as one. The default does nothing.
    fn declare_flight(&self, first: Round, last: Round) -> impl Future<Output = ()> + Send {
        let _ = (first, last);
        async {}
    }
}

/// Queued payloads, keyed by (round, sender, recipient), in send order.
type Mailbox = BTreeMap<(Round, PartyId, PartyId), VecDeque<Vec<u8>>>;

/// The mailbox of an [`InProcessNetwork`] and the receives waiting on it.
#[derive(Default)]
struct MailState {
    queues: Mailbox,
    /// Wakers of pending receives, by recipient. A delivery to a recipient wakes all of them;
    /// each re-checks its own round and senders.
    waiting: BTreeMap<PartyId, Vec<Waker>>,
}

/// An in-process "network" for single-process tests: `n` endpoints that share one mailbox.
///
/// **What.** Every endpoint is an [`InProcessTransport`] for one of the parties `1..=n`.
/// Sends complete immediately; receives wait for the peers' sends.
///
/// **How to use.** Build the network, hand [`InProcessNetwork::endpoint`]`(i)` to party `i`'s
/// future, and run the futures concurrently (one thread each, or joined on one thread).
/// [`InProcessNetwork::with_round_timeout`] bounds each receive, so a test with a missing
/// sender fails with [`TransportError::Timeout`] instead of hanging.
///
/// **How it works.** One mutex-protected mailbox holds every payload that has been sent and
/// not yet received. A receive that finds a payload missing registers its task's waker under
/// its party id, in the same critical section as the check, and returns `Pending`; every
/// delivery to that party wakes it to check again, so no wake-up is lost. With a round
/// timeout, a pending receive also arms a small timer thread that waits on a condition
/// variable until the deadline (or until the receive completes or is dropped) and then wakes
/// the receive, which returns the timeout error.
pub struct InProcessNetwork {
    mailbox: Arc<Mutex<MailState>>,
    parties: Vec<PartyId>,
    round_timeout: Option<Duration>,
}

impl InProcessNetwork {
    /// A network of parties `1..=n` whose receives wait without a time limit.
    pub fn new(n: usize) -> Self {
        let parties = (1..=n as PartyId).collect();
        Self {
            mailbox: Arc::default(),
            parties,
            round_timeout: None,
        }
    }

    /// The same network with every receive bounded by `timeout`, counted from the receive's
    /// first poll. Applies to endpoints created afterwards.
    pub fn with_round_timeout(mut self, timeout: Duration) -> Self {
        self.round_timeout = Some(timeout);
        self
    }

    /// The endpoint of party `id`. Panics if `id` is not in `1..=n`.
    pub fn endpoint(&self, id: PartyId) -> InProcessTransport {
        assert!(
            self.parties.contains(&id),
            "party {id} is not in this network"
        );
        let peers = self.parties.iter().copied().filter(|&p| p != id).collect();
        InProcessTransport {
            me: id,
            peers,
            mailbox: Arc::clone(&self.mailbox),
            bytes_sent: AtomicU64::new(0),
            round_timeout: self.round_timeout,
        }
    }
}

/// One party's endpoint of an [`InProcessNetwork`].
///
/// [`Transport::bytes_sent`] counts payload bytes only: there is no framing in process.
pub struct InProcessTransport {
    me: PartyId,
    peers: Vec<PartyId>,
    mailbox: Arc<Mutex<MailState>>,
    bytes_sent: AtomicU64,
    round_timeout: Option<Duration>,
}

impl InProcessTransport {
    fn lock(&self) -> MutexGuard<'_, MailState> {
        self.mailbox.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn check_peer(&self, p: PartyId) -> Result<(), TransportError> {
        if self.peers.contains(&p) {
            Ok(())
        } else {
            Err(TransportError::UnknownPeer(p))
        }
    }

    /// Queue `payload` for `to` and wake `to`'s pending receives.
    fn deliver(&self, round: Round, to: PartyId, payload: Vec<u8>) -> Result<(), TransportError> {
        self.check_peer(to)?;
        self.bytes_sent
            .fetch_add(payload.len() as u64, Ordering::Relaxed);
        let woken = {
            let mut state = self.lock();
            state
                .queues
                .entry((round, self.me, to))
                .or_default()
                .push_back(payload);
            state.waiting.remove(&to).unwrap_or_default()
        };
        // Wake outside the lock, so a woken task never contends with this delivery.
        for waker in woken {
            waker.wake();
        }
        Ok(())
    }

    /// Take one `round` payload from each party in `from` if all are there. Otherwise take
    /// nothing, register `waker` for this party and return `None`.
    fn try_collect(
        &self,
        round: Round,
        from: &[PartyId],
        waker: &Waker,
    ) -> Option<BTreeMap<PartyId, Vec<u8>>> {
        let mut state = self.lock();
        let all_there = from.iter().all(|&p| {
            state
                .queues
                .get(&(round, p, self.me))
                .is_some_and(|q| !q.is_empty())
        });
        if !all_there {
            let wakers = state.waiting.entry(self.me).or_default();
            if !wakers.iter().any(|w| w.will_wake(waker)) {
                wakers.push(waker.clone());
            }
            return None;
        }
        let mut out = BTreeMap::new();
        for &p in from {
            let queue = state
                .queues
                .get_mut(&(round, p, self.me))
                .expect("checked above");
            out.insert(p, queue.pop_front().expect("checked above"));
        }
        Some(out)
    }
}

impl Transport for InProcessTransport {
    fn my_id(&self) -> PartyId {
        self.me
    }

    fn peers(&self) -> &[PartyId] {
        &self.peers
    }

    fn send_to(
        &self,
        round: Round,
        to: PartyId,
        payload: Vec<u8>,
    ) -> impl Future<Output = Result<(), TransportError>> + Send {
        std::future::ready(self.deliver(round, to, payload))
    }

    fn broadcast(
        &self,
        round: Round,
        payload: Vec<u8>,
    ) -> impl Future<Output = Result<(), TransportError>> + Send {
        let result = self
            .peers
            .iter()
            .try_for_each(|&p| self.deliver(round, p, payload.clone()));
        std::future::ready(result)
    }

    fn recv_round(
        &self,
        round: Round,
        from: &[PartyId],
    ) -> impl Future<Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>> + Send {
        RecvRound {
            end: self,
            round,
            from: from.to_vec(),
            deadline: None,
            timer: None,
        }
    }

    fn bytes_sent(&self) -> u64 {
        self.bytes_sent.load(Ordering::Relaxed)
    }
}

/// The future returned by [`InProcessTransport::recv_round`]: ready when every expected
/// payload is in the mailbox, or when the round timeout runs out.
struct RecvRound<'a> {
    end: &'a InProcessTransport,
    round: Round,
    from: Vec<PartyId>,
    /// Set on the first poll when the network has a round timeout.
    deadline: Option<Instant>,
    /// The timer thread's handle, armed on the first `Pending` with a deadline.
    timer: Option<Arc<Timer>>,
}

impl RecvRound<'_> {
    fn finish<T>(&mut self, out: T) -> Poll<T> {
        if let Some(t) = self.timer.take() {
            t.cancel();
        }
        Poll::Ready(out)
    }
}

impl Future for RecvRound<'_> {
    type Output = Result<BTreeMap<PartyId, Vec<u8>>, TransportError>;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = self.get_mut();
        if let Err(e) = this.from.iter().try_for_each(|&p| this.end.check_peer(p)) {
            return this.finish(Err(e));
        }
        if this.deadline.is_none() {
            this.deadline = this.end.round_timeout.map(|t| Instant::now() + t);
        }
        if let Some(out) = this.end.try_collect(this.round, &this.from, cx.waker()) {
            return this.finish(Ok(out));
        }
        let Some(deadline) = this.deadline else {
            return Poll::Pending;
        };
        if Instant::now() >= deadline {
            let round = this.round;
            return this.finish(Err(TransportError::Timeout { round }));
        }
        match &this.timer {
            Some(timer) => timer.set_waker(cx.waker()),
            None => this.timer = Some(Timer::start(deadline, cx.waker().clone())),
        }
        Poll::Pending
    }
}

impl Drop for RecvRound<'_> {
    fn drop(&mut self) {
        if let Some(t) = self.timer.take() {
            t.cancel();
        }
    }
}

/// Wakes one pending receive at its deadline, unless the receive finishes first.
struct Timer {
    state: Mutex<TimerState>,
    cond: Condvar,
}

struct TimerState {
    cancelled: bool,
    waker: Waker,
}

/// Stack size of a timer thread: it only waits on a condition variable and calls a waker.
const TIMER_STACK_BYTES: usize = 64 * 1024;

impl Timer {
    /// Spawn the timer thread for `deadline`; it wakes `waker` (or a later replacement) then.
    fn start(deadline: Instant, waker: Waker) -> Arc<Self> {
        let timer = Arc::new(Timer {
            state: Mutex::new(TimerState {
                cancelled: false,
                waker,
            }),
            cond: Condvar::new(),
        });
        let handle = Arc::clone(&timer);
        std::thread::Builder::new()
            .name("in-process-recv-timer".into())
            .stack_size(TIMER_STACK_BYTES)
            .spawn(move || handle.run(deadline))
            .expect("spawn receive timer thread");
        timer
    }

    fn lock(&self) -> MutexGuard<'_, TimerState> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn run(&self, deadline: Instant) {
        let mut state = self.lock();
        loop {
            if state.cancelled {
                return;
            }
            let now = Instant::now();
            if now >= deadline {
                break;
            }
            state = self
                .cond
                .wait_timeout(state, deadline - now)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        let waker = state.waker.clone();
        drop(state);
        waker.wake();
    }

    fn set_waker(&self, waker: &Waker) {
        let mut state = self.lock();
        if !state.waker.will_wake(waker) {
            state.waker = waker.clone();
        }
    }

    fn cancel(&self) {
        self.lock().cancelled = true;
        self.cond.notify_one();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::pin::pin;
    use std::task::Wake;
    use std::thread::Thread;

    /// Wakes a blocked test thread.
    struct Unpark(Thread);

    impl Wake for Unpark {
        fn wake(self: Arc<Self>) {
            self.0.unpark();
        }
    }

    fn thread_waker() -> Waker {
        Waker::from(Arc::new(Unpark(std::thread::current())))
    }

    /// Run `f` to completion on this thread, parking while it is pending.
    fn block_on<F: Future>(f: F) -> F::Output {
        let waker = thread_waker();
        let mut cx = Context::from_waker(&waker);
        let mut f = pin!(f);
        loop {
            if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
                return v;
            }
            std::thread::park();
        }
    }

    type PartyFuture<'a, T> = Pin<Box<dyn Future<Output = T> + 'a>>;

    /// Run several futures concurrently on this thread until all are ready.
    fn join_all<T>(mut futures: Vec<PartyFuture<'_, T>>) -> Vec<T> {
        let waker = thread_waker();
        let mut cx = Context::from_waker(&waker);
        let mut out: Vec<Option<T>> = futures.iter().map(|_| None).collect();
        loop {
            for (f, slot) in futures.iter_mut().zip(out.iter_mut()) {
                if slot.is_none() {
                    if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
                        *slot = Some(v);
                    }
                }
            }
            if out.iter().all(Option::is_some) {
                return out.into_iter().map(Option::unwrap).collect();
            }
            std::thread::park();
        }
    }

    /// Poll `f` once; `None` if it is pending.
    fn poll_once<F: Future + Unpin>(f: &mut F) -> Option<F::Output> {
        let mut cx = Context::from_waker(Waker::noop());
        match Pin::new(f).poll(&mut cx) {
            Poll::Ready(v) => Some(v),
            Poll::Pending => None,
        }
    }

    const ROUNDS: Round = 5;

    /// One party of a ping-pong: each round, send `[me, round]` to the peer and expect
    /// `[peer, round]` back. A party with a `delay` sends late, so its peer has to wait.
    async fn ping_pong(end: &InProcessTransport, delay: Duration) -> u64 {
        let peer = end.peers()[0];
        for round in 0..ROUNDS {
            std::thread::sleep(delay);
            end.send_to(round, peer, vec![end.my_id() as u8, round as u8])
                .await
                .expect("send");
            let got = end.recv_round(round, &[peer]).await.expect("receive");
            assert_eq!(got[&peer], vec![peer as u8, round as u8]);
        }
        end.bytes_sent()
    }

    #[test]
    fn two_parties_exchange_over_several_rounds_on_two_threads() {
        let net = InProcessNetwork::new(2);
        let (a, b) = (net.endpoint(1), net.endpoint(2));
        let late = Duration::from_millis(10);
        let sent = std::thread::scope(|s| {
            let pa = s.spawn(|| block_on(ping_pong(&a, Duration::ZERO)));
            let pb = s.spawn(|| block_on(ping_pong(&b, late)));
            [pa.join().expect("party 1"), pb.join().expect("party 2")]
        });
        assert_eq!(sent, [2 * ROUNDS, 2 * ROUNDS]);
    }

    #[test]
    fn parties_joined_on_one_thread_wait_for_each_other() {
        let net = InProcessNetwork::new(3);
        let ends: Vec<InProcessTransport> = (1..=3).map(|i| net.endpoint(i)).collect();
        // Each party sends round r only after receiving round r - 1, so a receive that runs
        // ahead of a peer must return Pending and be woken later.
        let futures: Vec<PartyFuture<'_, Vec<u8>>> = ends
            .iter()
            .map(|e| -> PartyFuture<'_, Vec<u8>> {
                Box::pin(async move {
                    let mut seen = Vec::new();
                    for round in 0..ROUNDS {
                        e.broadcast(round, vec![e.my_id() as u8])
                            .await
                            .expect("send");
                        let got = e.recv_round(round, e.peers()).await.expect("receive");
                        seen.extend(got.into_keys().map(|p| p as u8));
                    }
                    seen
                })
            })
            .collect();
        let results = join_all(futures);
        for (e, seen) in ends.iter().zip(results) {
            let expected: Vec<u8> = (0..ROUNDS)
                .flat_map(|_| e.peers().iter().map(|&p| p as u8))
                .collect();
            assert_eq!(seen, expected);
        }
    }

    #[test]
    fn a_receive_without_timeout_stays_pending_until_the_send() {
        let net = InProcessNetwork::new(2);
        let (a, b) = (net.endpoint(1), net.endpoint(2));
        let mut recv = Box::pin(b.recv_round(3, &[1]));
        assert!(poll_once(&mut recv).is_none());
        // A payload for another round does not complete it.
        block_on(a.send_to(4, 2, vec![4])).expect("send");
        assert!(poll_once(&mut recv).is_none());
        block_on(a.send_to(3, 2, vec![3])).expect("send");
        assert_eq!(
            poll_once(&mut recv).expect("ready").expect("receive")[&1],
            vec![3]
        );
        drop(recv);
        assert_eq!(
            block_on(b.recv_round(4, &[1])).expect("buffered")[&1],
            vec![4]
        );
    }

    #[test]
    fn a_missing_sender_times_out() {
        let timeout = Duration::from_millis(50);
        let net = InProcessNetwork::new(3).with_round_timeout(timeout);
        let (a, c) = (net.endpoint(1), net.endpoint(3));
        block_on(a.send_to(9, 3, vec![1])).expect("send");
        let start = Instant::now();
        // Party 2 never sends.
        let result = block_on(c.recv_round(9, &[1, 2]));
        assert_eq!(result, Err(TransportError::Timeout { round: 9 }));
        assert!(start.elapsed() >= timeout);
        // The payload of party 1 was not consumed by the failed receive.
        assert_eq!(
            block_on(c.recv_round(9, &[1])).expect("buffered")[&1],
            vec![1]
        );
    }

    #[test]
    fn a_late_send_within_the_timeout_is_received() {
        let net = InProcessNetwork::new(2).with_round_timeout(Duration::from_secs(10));
        let (a, b) = (net.endpoint(1), net.endpoint(2));
        let got = std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(20));
                block_on(a.send_to(1, 2, vec![5])).expect("send");
            });
            block_on(b.recv_round(1, &[1]))
        });
        assert_eq!(got.expect("receive")[&1], vec![5]);
    }

    #[test]
    fn unknown_peers_are_errors() {
        let net = InProcessNetwork::new(2);
        let (a, b) = (net.endpoint(1), net.endpoint(2));
        assert_eq!(
            block_on(a.send_to(1, 1, vec![])),
            Err(TransportError::UnknownPeer(1))
        );
        assert_eq!(
            block_on(b.recv_round(1, &[1, 3])),
            Err(TransportError::UnknownPeer(3))
        );
    }
}

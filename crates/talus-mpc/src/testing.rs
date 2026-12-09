//! Test-only fault injection.
//!
//! **What.** [`FaultInjector`] is the single place where tests and test binaries change
//! what a party computes or sends, to check that the protocol detects the change. Protocol
//! code contains no fault branches of its own: at each [`FaultPoint`] it hands the value it is
//! about to use or send to the injector, and continues with whatever comes back.
//!
//! **How to use.** Build with the `fault-injection` feature. A test puts its own injector into
//! the protocol context; the injector matches on the fault point and the party id and edits
//! the value. A test that wants an unmodified run passes [`NoFaults`], whose methods do
//! nothing.
//!
//! **How it works.** A fault point names a protocol step, not a particular attack, so one point
//! serves every fault on that value (out-of-range value, share off the polynomial, cancelling
//! pair, ...). Values are offered in one of a few shapes ([`FaultTarget`]): field elements,
//! bytes, or Boolean shares. Branch fixtures that force a rarely taken path (a retry, a
//! refill) ask [`FaultInjector::force_branch`] instead of editing a value.
//!
//! This module is compiled only with the cargo feature `fault-injection` (and in this crate's
//! own unit tests), so a production build contains no fault hooks at all. Integration tests
//! enable the feature through their dev-dependency; in `talus-bench` it is enabled only for
//! the test runs of the networked test binary. Protocol code offers values to the injector through a context whose
//! `faults` field and tamper calls exist only under the same feature, so a protocol function
//! contains no test branch of its own. Injectors that do change behaviour belong in test code
//! and in test binaries, never in the protocol modules.
//!
//! The protocol modules in [`crate::protocol`] offer values here; `docs/ARCHITECTURE.md` maps
//! the fault switches of `docs/NEGATIVE_TESTS.md` onto these points.

use talus_core::sharing::PartyId;

/// A place in the protocol where a test may change a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum FaultPoint {
    /// A member's own nonce contribution, before it is shared (field elements, one per
    /// coefficient).
    NonceContribution,
    /// The shares of a member's nonce contribution, before they are sent (field elements;
    /// index `c n + (p - 1)` is party `p`'s share of coefficient `c`).
    NonceShares,
    /// The bits of `sigma = g + b - 1` a member deals for the nonce range check, before they
    /// are shared (field elements, one per bit, lane by lane).
    NonceBits,
    /// A dealt mask value or its shares (field elements).
    MaskArithmetic,
    /// The Boolean word dealt for a mask (Boolean shares).
    MaskBoolean,
    /// The evaluation point a party declares when it opens Boolean shares.
    DeclaredPoint,
    /// A share sent in a checked opening of a random F_q bit or of the GF(2^8) bridge (field
    /// elements; the random bits of `protocol::masks` offer the shares of each square they
    /// open, and `protocol::bridge` the shares of `d = x XOR r` it opens, as
    /// `FaultTarget::FieldAt` with the round of the opening).
    BitGeneration,
    /// The opened squares `s = r^2` of the random F_q bits of `protocol::masks`, before they
    /// are used (field elements, `FaultTarget::FieldAt` with the round of the opening; offered
    /// at every party after the first opening of each call). A test edits them at every party
    /// to reach the zero-square retry or the non-square abort.
    OpenedSquares,
    /// Branch fixture of `protocol::masks`: whether the first pending coordinate of the first
    /// selection round is sent to the refill path although a candidate passed
    /// (`FaultInjector::force_branch`).
    MaskRefill,
    /// The public values of the daBit checks of bank generation: the packed relation bits `d`
    /// of a supplier's claim (bytes, before the claim is built from them), and the aggregate
    /// value sent to each peer (a message per recipient).
    AggregateCheck,
    /// The frames of a chunked message flight to one recipient, before they are sent.
    Chunk,
    /// A member's committed Round-1 row (bytes).
    Round1Row,
    /// The coordinator's signing request (bytes).
    SigningRequest,
    /// A member's Round-1 reveal, before it is sent (bytes).
    Round1Reveal,
    /// A member's encoded round-2 message (its partial response) to the coordinator, before it
    /// is sent (bytes).
    Round2Response,
    /// The shares a party sends in a checked opening of F_q shares
    /// (`protocol::checked_open::open_checked`; field elements). Every opening made there
    /// offers its shares: the Beaver product openings of the decomposition and clearance
    /// circuit, its AND tree and the accept bit, and every other circuit built on the same
    /// lane engine (for example a range check of mask words). A test that targets one of
    /// them installs its injector only in the context of that step.
    ConversionOpening,
}

/// A value offered to the injector at a fault point.
#[derive(Debug)]
pub enum FaultTarget<'a> {
    /// Field elements in canonical form `[0, q)`.
    Field(&'a mut [u64]),
    /// Field elements of one occurrence of a fault point that occurs more than once, with the
    /// round of that occurrence (so that an injector can pick one).
    FieldAt {
        /// The round of the occurrence.
        round: crate::transport::Round,
        /// The values, canonical in `[0, q)`.
        values: &'a mut [u64],
    },
    /// Raw bytes, for serialised messages.
    Bytes(&'a mut Vec<u8>),
    /// Boolean (GF(2^8)) share values.
    Bits(&'a mut [u8]),
    /// An evaluation point.
    Point(&'a mut u8),
    /// The payload of a message to one recipient.
    Message {
        /// The recipient.
        to: PartyId,
        /// The payload, as the protocol encodes it.
        payload: &'a mut Vec<u8>,
    },
    /// The frames of one chunked message to one recipient.
    Chunks {
        /// The name of the chunked flight (for example `dabit|claims`).
        flight: &'a str,
        /// The recipient.
        to: PartyId,
        /// The frames, in sending order; their number must not change.
        frames: &'a mut Vec<crate::protocol::bank::ChunkFrame>,
    },
}

/// Test-only changes to what a party computes or sends. See the module documentation.
pub trait FaultInjector {
    /// Offer `target` at `point` for party `party`. The default leaves it unchanged.
    fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
        let _ = (point, party, target);
    }

    /// Whether party `party` should take the rarely used branch at `point` (a branch fixture,
    /// not a fault). The default is `false`.
    fn force_branch(&self, point: FaultPoint, party: PartyId) -> bool {
        let _ = (point, party);
        false
    }
}

/// The injector for production runs: changes nothing.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoFaults;

impl FaultInjector for NoFaults {}

#[cfg(test)]
mod tests {
    use super::*;

    /// Adds 1 to the first field element of party 5's nonce contribution.
    struct OffByOne;

    impl FaultInjector for OffByOne {
        fn tamper(&self, point: FaultPoint, party: PartyId, target: FaultTarget<'_>) {
            if let (FaultPoint::NonceContribution, 5, FaultTarget::Field(v)) =
                (point, party, target)
            {
                v[0] += 1;
            }
        }
    }

    #[test]
    fn no_faults_changes_nothing() {
        let mut v = [1u64, 2, 3];
        NoFaults.tamper(FaultPoint::NonceContribution, 5, FaultTarget::Field(&mut v));
        assert_eq!(v, [1, 2, 3]);
        assert!(!NoFaults.force_branch(FaultPoint::BitGeneration, 1));
    }

    #[test]
    fn an_injector_acts_only_at_its_point_and_party() {
        let mut v = [1u64, 2, 3];
        OffByOne.tamper(FaultPoint::NonceContribution, 4, FaultTarget::Field(&mut v));
        OffByOne.tamper(FaultPoint::NonceShares, 5, FaultTarget::Field(&mut v));
        assert_eq!(v, [1, 2, 3]);
        OffByOne.tamper(FaultPoint::NonceContribution, 5, FaultTarget::Field(&mut v));
        assert_eq!(v, [2, 2, 3]);
    }
}

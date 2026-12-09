//! Aggregation: the partial responses of the signing set into one FIPS 204 signature
//! (paper: protocol, online round 2, the coordinator's combination).
//!
//! **What.** [`aggregate`] combines the partial responses `z_i` of every member of the signing
//! set `S` into `z = sum_i lambda_i z_i`, checks the norm of `z`, computes the hints, and
//! builds and verifies the signature `(c~, z, h)`.
//!
//! **How to use.** The coordinator calls it (through [`super::round2::run`]) once it holds a
//! response from every member of `S`, with `w1` and the challenge `c~` of round 1 and 2. The
//! result is an [`AggregateOutcome`]: a rejected attempt (`z` out of range, too many hints) or a
//! signature with the result of its FIPS 204 verification. It fails with
//! [`ProtocolError::Unsupported`] if `S` does not pass [`super::signing_set::check`] (a zero or
//! repeated id, ids out of ascending order, fewer than `T` members, a member outside the
//! committee), and with [`ProtocolError::Shape`] if the responses do not come from exactly the
//! members of `S`, one each, or a response does not have `L N` coefficients.
//!
//! **How it works.** The key share `s1_i` and the nonce share `y_i` of member `i` lie on
//! polynomials of degree `T - 1`, so the Lagrange combination over `S` (exactly `T` members)
//! gives `z = y + c s1`. As in FIPS 204 signing, an attempt with `||z||_inf >= gamma1 - beta`
//! is rejected, since it would leak information on `s1`. The hints compare
//! `HighBits(A z - c t1 2^d)` with `w1` coordinate by coordinate; a signature may carry at most
//! `omega` of them. The signature is verified with the FIPS 204 verifier of `talus-core` (pure
//! signing, empty context).

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::mldsa::{high_bits, sample_challenge_poly};
use talus_core::params::N;
use talus_core::ring::Poly;
use talus_core::sharing::{lagrange_coefficient, PartyId};
use talus_core::types::{ThresholdPublicKey, ThresholdSignature};

use super::super::checked_open::Q;
use super::super::ProtocolError;
use super::signing_set;

/// What the coordinator combines.
pub struct AggregateInput<'a, L: MlDsaLevel> {
    /// The signing set, the members whose responses are combined, in ascending id order.
    pub signing_set: &'a [PartyId],
    /// The committee's ids (the signing set is a subset of them).
    pub committee: &'a [PartyId],
    /// The threshold `T`: the signing set has exactly `T` members.
    pub threshold: usize,
    /// The public key.
    pub public_key: &'a ThresholdPublicKey<L>,
    /// The message being signed.
    pub message: &'a [u8],
    /// `w1` from round 1.
    pub w1: &'a L::S2Vec,
    /// The challenge `c~ = H(mu, w1)`.
    pub challenge: &'a L::CTilde,
}

/// How an aggregation ended.
#[derive(Clone, Debug)]
pub enum AggregateOutcome<L: MlDsaLevel> {
    /// `||z||_inf >= gamma1 - beta`: the attempt is rejected (FIPS 204 rejection sampling).
    ResponseOutOfRange,
    /// More than `omega` hints: the attempt is rejected.
    TooManyHints(usize),
    /// The signature and whether it verifies under FIPS 204.
    Signed {
        /// The signature `(c~, z, h)`.
        signature: ThresholdSignature<L>,
        /// The result of FIPS 204 verification against the public key and the message.
        verified: bool,
    },
}

impl<L: MlDsaLevel> std::fmt::Display for AggregateOutcome<L> {
    /// The networked run's outcome text.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ResponseOutOfRange => write!(f, "ROUND2-REJECT zbound"),
            Self::TooManyHints(count) => write!(f, "ROUND2-REJECT hints={count}"),
            Self::Signed { verified, .. } => write!(f, "SIGNED fips_verify={verified}"),
        }
    }
}

/// The bound on `||z||_inf`: `gamma1 - beta` (FIPS 204: the rejection condition of
/// `ML-DSA.Sign_internal` and the norm check of `ML-DSA.Verify_internal`).
fn response_bound<L: MlDsaLevel>() -> u32 {
    L::GAMMA1 - L::BETA
}

/// Combines the responses `(member, z_i)` of every member of the signing set (see the module
/// documentation).
pub fn aggregate<L: MlDsaLevel>(
    input: &AggregateInput<'_, L>,
    responses: &[(PartyId, Vec<u32>)],
) -> Result<AggregateOutcome<L>, ProtocolError> {
    signing_set::check(input.signing_set, input.committee, input.threshold, None)?;
    check_responders(input.signing_set, responses)?;
    let z = combine::<L>(input.signing_set, responses)?;
    if !z.check_norm(response_bound::<L>()) {
        return Ok(AggregateOutcome::ResponseOutOfRange);
    }
    let c = sample_challenge_poly(input.challenge.as_ref(), L::TAU);
    let hints = hints::<L>(input.public_key, &z, &c, input.w1);
    if hints.len() > L::OMEGA {
        return Ok(AggregateOutcome::TooManyHints(hints.len()));
    }
    let signature = ThresholdSignature::<L>::new(input.challenge.clone(), z, hints);
    let verified = signature.verify(input.public_key, input.message);
    Ok(AggregateOutcome::Signed {
        signature,
        verified,
    })
}

/// Refuses responses that do not come from exactly the members of the signing set, one each.
fn check_responders(
    signing_set: &[PartyId],
    responses: &[(PartyId, Vec<u32>)],
) -> Result<(), ProtocolError> {
    let mut responders: Vec<PartyId> = responses.iter().map(|(member, _)| *member).collect();
    responders.sort_unstable();
    if responders != signing_set {
        return Err(ProtocolError::Shape(format!(
            "responses from {responders:?}, one from each of {signing_set:?} expected"
        )));
    }
    Ok(())
}

/// `z = sum_i lambda_i z_i mod q`, with `lambda_i` the Lagrange coefficient of member `i` at 0
/// over the signing set.
fn combine<L: MlDsaLevel>(
    signing_set: &[PartyId],
    responses: &[(PartyId, Vec<u32>)],
) -> Result<L::S1Vec, ProtocolError> {
    let length = L::L * N;
    let mut z = L::s1_zero();
    for (member, values) in responses {
        if values.len() != length {
            return Err(ProtocolError::Shape(format!(
                "response of party {member}: {} coefficients, {length} expected",
                values.len()
            )));
        }
        let lambda = lagrange_coefficient(*member, signing_set).map_err(|e| {
            ProtocolError::Unsupported(format!("signing set {signing_set:?}: {e:?}"))
        })?;
        add_scaled::<L>(&mut z, values, u64::from(lambda));
    }
    Ok(z)
}

/// `z += lambda values mod q`, coefficient by coefficient.
fn add_scaled<L: MlDsaLevel>(z: &mut L::S1Vec, values: &[u32], lambda: u64) {
    for (c, &v) in values.iter().enumerate() {
        let coefficient = &mut z.poly_mut(c / N).coeffs[c % N];
        let term = u64::from(v) % Q * lambda % Q;
        *coefficient = ((u64::from(*coefficient) + term) % Q) as u32;
    }
}

/// The coordinates `(i, j)` where `HighBits(A z - c t1 2^d)` differs from `w1`.
fn hints<L: MlDsaLevel>(
    public_key: &ThresholdPublicKey<L>,
    z: &L::S1Vec,
    c: &Poly,
    w1: &L::S2Vec,
) -> Vec<(usize, usize)> {
    let a = L::expand_a(&public_key.rho);
    let az = L::mat_vec_mul(&a, z);
    let mut hints = Vec::new();
    for i in 0..L::K {
        let ct1 = public_key.t1.poly(i).mul_ntt(c);
        for j in 0..N {
            let ct1_shifted = (u64::from(ct1.coeffs[j]) << L::D) % Q;
            let r = (u64::from(az.poly(i).coeffs[j]) + Q - ct1_shifted) % Q;
            if high_bits(r as u32, L::GAMMA2) != w1.poly(i).coeffs[j] {
                hints.push((i, j));
            }
        }
    }
    hints
}

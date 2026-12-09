//! OPTIONAL canonical decoder for an ALREADY RECONSTRUCTED Round-1 `⟨w1⟩` bit vector.
//!
//! Input: the Lagrange-RECONSTRUCTED GF(2^8) secret value of every row position, NOT any
//! holder's share bytes. Individual hash-verified row shares may be arbitrary field elements;
//! this helper never inspects them. The caller performs the existing steps first (authenticated
//! sender/quorum checks, leaf/aggregate verification, interpolation).
//!
//! Layout (public): `P::K * N` coordinates, coordinate-major, `row_bits` positions per coordinate,
//! least-significant bit first. The low `value_bits` positions (4 if `W1_MAX <= 16`, else 6, as in
//! the FIPS 204 `w1Encode` used by `compute_c_tilde_from_mu`) carry the HighBits coefficient; the
//! remaining `row_bits - value_bits` positions are public-zero padding.
//!
//! Accepts ONLY if every position is 0 or 1, every padding position is 0, and every decoded
//! coefficient is in `[0, W1_MAX)`. A nonzero field element is never mapped to 1 and padding is
//! never truncated silently.
//!
//! Scope: a local validity rule on values that are already reconstructed. It adds no message,
//! round, trust or cryptographic assumption, changes no commitment bytes, row layout or
//! sender/quorum contract. The library sign path does not call it; the `e2e_v651_*` harness
//! does. A format test at ML-DSA-44/87 is not a conversion
//! or security proof for those levels.

use talus_core::level::{MlDsaLevel, PolyVecOps};
use talus_core::params::N;

/// Why a reconstructed row vector was rejected (no partial output is returned).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum W1DecodeError {
    /// `row_bits` is smaller than the coefficient width or larger than the supported 32.
    UnsupportedRowBits { row_bits: usize, value_bits: usize },
    /// The input length is not `P::K * N * row_bits`.
    LengthMismatch { got: usize, expected: usize },
    /// A reconstructed position is a field element outside {0, 1}.
    NonBit { index: usize, value: u8 },
    /// A public-zero padding position reconstructed to 1.
    NonzeroPadding { index: usize },
    /// A decoded coefficient is not a canonical HighBits value.
    OutOfRange {
        coord: usize,
        value: u32,
        w1_max: u64,
    },
}

/// Coefficient width of the FIPS 204 `w1Encode` at level `P` (4 for ML-DSA-65/87, 6 for ML-DSA-44).
pub fn w1_value_bits<P: MlDsaLevel>() -> usize {
    if P::W1_MAX <= 16 {
        4
    } else {
        6
    }
}

/// Decode a reconstructed `⟨w1⟩` bit vector into canonical HighBits coefficients, or reject.
pub fn decode_reconstructed_w1_bits<P: MlDsaLevel>(
    bits: &[u8],
    row_bits: usize,
) -> Result<P::S2Vec, W1DecodeError> {
    let value_bits = w1_value_bits::<P>();
    if row_bits < value_bits || row_bits > 32 {
        return Err(W1DecodeError::UnsupportedRowBits {
            row_bits,
            value_bits,
        });
    }
    let coords = P::K * N;
    let expected = coords * row_bits;
    if bits.len() != expected {
        return Err(W1DecodeError::LengthMismatch {
            got: bits.len(),
            expected,
        });
    }
    // Typed check on every reconstructed position before any decoding.
    for (index, &value) in bits.iter().enumerate() {
        if value > 1 {
            return Err(W1DecodeError::NonBit { index, value });
        }
    }
    let mut w1 = P::s2_zero();
    for coord in 0..coords {
        let base = coord * row_bits;
        for i in value_bits..row_bits {
            if bits[base + i] != 0 {
                return Err(W1DecodeError::NonzeroPadding { index: base + i });
            }
        }
        let mut value = 0u32;
        for i in 0..value_bits {
            value |= (bits[base + i] as u32) << i;
        }
        if (value as u64) >= P::W1_MAX {
            return Err(W1DecodeError::OutOfRange {
                coord,
                value,
                w1_max: P::W1_MAX,
            });
        }
        w1.poly_mut(coord / N).coeffs[coord % N] = value;
    }
    Ok(w1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use talus_core::level::{MlDsa44, MlDsa65, MlDsa87};
    use talus_core::mldsa::high_bits;
    use talus_core::params::Q;
    use talus_core::types::compute_c_tilde_from_mu;

    /// Extract the rejection (the Ok type has no PartialEq).
    fn err<T>(r: Result<T, W1DecodeError>) -> W1DecodeError {
        match r {
            Err(e) => e,
            Ok(_) => panic!("expected a rejection"),
        }
    }

    /// Encode canonical coefficients into the padded layout (test helper).
    fn encode<P: MlDsaLevel>(coeffs: &[u32], row_bits: usize) -> Vec<u8> {
        let vb = w1_value_bits::<P>();
        let mut out = vec![0u8; coeffs.len() * row_bits];
        for (j, &c) in coeffs.iter().enumerate() {
            for i in 0..vb {
                out[j * row_bits + i] = ((c >> i) & 1) as u8;
            }
        }
        out
    }

    fn honest_roundtrip<P: MlDsaLevel>(row_bits: usize, seed: u64) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let coords = P::K * N;
        // FIPS path: HighBits of random residues, including the boundary values 0 and W1_MAX-1.
        let mut fips = P::s2_zero();
        let mut flat = Vec::with_capacity(coords);
        for j in 0..coords {
            let r = rng.gen_range(0..Q);
            let h = high_bits(r, P::GAMMA2);
            fips.poly_mut(j / N).coeffs[j % N] = h;
            flat.push(h);
        }
        flat[0] = 0;
        fips.poly_mut(0).coeffs[0] = 0;
        flat[1] = (P::W1_MAX - 1) as u32;
        fips.poly_mut(0).coeffs[1] = (P::W1_MAX - 1) as u32;
        let dec =
            decode_reconstructed_w1_bits::<P>(&encode::<P>(&flat, row_bits), row_bits).unwrap();
        for j in 0..coords {
            assert_eq!(
                dec.poly(j / N).coeffs[j % N],
                fips.poly(j / N).coeffs[j % N]
            );
        }
        let mu = [7u8; 64];
        assert_eq!(
            compute_c_tilde_from_mu::<P>(&mu, &dec).as_ref(),
            compute_c_tilde_from_mu::<P>(&mu, &fips).as_ref()
        );
    }

    #[test]
    fn honest_values_match_fips_encoding_all_levels() {
        honest_roundtrip::<MlDsa65>(11, 1);
        honest_roundtrip::<MlDsa65>(4, 2);
        honest_roundtrip::<MlDsa87>(11, 3);
        honest_roundtrip::<MlDsa44>(6, 4);
        honest_roundtrip::<MlDsa44>(11, 5);
    }

    #[test]
    fn rejects_every_non_bit_byte() {
        let coords = MlDsa65::K * N;
        let good = encode::<MlDsa65>(&vec![3u32; coords], 11);
        for v in 2u8..=255 {
            for &pos in &[0usize, 3, 4, 10] {
                let mut b = good.clone();
                b[pos] = v;
                assert_eq!(
                    err(decode_reconstructed_w1_bits::<MlDsa65>(&b, 11)),
                    W1DecodeError::NonBit {
                        index: pos,
                        value: v
                    }
                );
            }
        }
    }

    #[test]
    fn rejects_nonzero_padding_and_out_of_range() {
        let coords = MlDsa44::K * N;
        let mut b = encode::<MlDsa44>(&vec![0u32; coords], 11);
        b[11 * 5 + 7] = 1;
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa44>(&b, 11)),
            W1DecodeError::NonzeroPadding { index: 11 * 5 + 7 }
        );
        // ML-DSA-44: W1_MAX = 44; the 6-bit values 44..63 are rejected.
        for v in 44u32..64 {
            let mut c = vec![0u32; coords];
            c[9] = v;
            assert_eq!(
                err(decode_reconstructed_w1_bits::<MlDsa44>(
                    &encode::<MlDsa44>(&c, 6),
                    6
                )),
                W1DecodeError::OutOfRange {
                    coord: 9,
                    value: v,
                    w1_max: 44
                }
            );
        }
        // ML-DSA-65: every 4-bit value is canonical (W1_MAX = 16); padding is the only extra test.
        let coords65 = MlDsa65::K * N;
        let mut p = encode::<MlDsa65>(&vec![15u32; coords65], 11);
        p[4] = 1;
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa65>(&p, 11)),
            W1DecodeError::NonzeroPadding { index: 4 }
        );
    }

    #[test]
    fn rejects_wrong_shapes() {
        let coords = MlDsa65::K * N;
        let b = encode::<MlDsa65>(&vec![1u32; coords], 11);
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa65>(
                &b[..b.len() - 1],
                11
            )),
            W1DecodeError::LengthMismatch {
                got: b.len() - 1,
                expected: b.len()
            }
        );
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa65>(&b, 3)),
            W1DecodeError::UnsupportedRowBits {
                row_bits: 3,
                value_bits: 4
            }
        );
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa44>(&b, 5)),
            W1DecodeError::UnsupportedRowBits {
                row_bits: 5,
                value_bits: 6
            }
        );
        assert_eq!(
            err(decode_reconstructed_w1_bits::<MlDsa65>(&[], 33)),
            W1DecodeError::UnsupportedRowBits {
                row_bits: 33,
                value_bits: 4
            }
        );
        // ML-DSA-65 input given to the ML-DSA-87 decoder (different K) is a length error.
        assert!(matches!(
            decode_reconstructed_w1_bits::<MlDsa87>(&b, 11),
            Err(W1DecodeError::LengthMismatch { .. })
        ));
    }

    /// GF(2^8) translation: X -> X XOR Delta per position. With the typed rule, Delta in {0,1}
    /// is a bijection on accepted bits and Delta >= 2 rejects both nominal bits; a decoder mapping
    /// nonzero to 1 would collapse X = 0 and X = 1 (Delta = 2 gives 2 and 3, both "1").
    #[test]
    fn translation_by_two_collapse_control() {
        let loose = |w: u8| -> u8 {
            if w == 0 {
                0
            } else {
                1
            }
        };
        assert_eq!(loose(2), loose(1 ^ 2));
        let coords = MlDsa65::K * N;
        for x in 0u8..=1 {
            let mut b = encode::<MlDsa65>(&vec![0u32; coords], 11);
            b[0] = x ^ 2;
            assert!(matches!(
                decode_reconstructed_w1_bits::<MlDsa65>(&b, 11),
                Err(W1DecodeError::NonBit { index: 0, .. })
            ));
            let mut c = encode::<MlDsa65>(&vec![0u32; coords], 11);
            c[0] = x ^ 1;
            let d = decode_reconstructed_w1_bits::<MlDsa65>(&c, 11).unwrap();
            assert_eq!(d.poly(0).coeffs[0], (x ^ 1) as u32);
        }
    }

    /// ML-DSA-44: a fixed bit translation is NOT a bijection onto canonical values; whether it
    /// rejects depends on the nominal X (here Delta = bit 2: X = 40 -> 44 rejected, X = 0 -> 4 accepted).
    #[test]
    #[allow(clippy::needless_range_loop)] // the index is a coordinate shared by several arrays, as in the formula
    fn ml44_abort_depends_on_nominal_value() {
        let coords = MlDsa44::K * N;
        let run = |x: u32| {
            let mut b = encode::<MlDsa44>(&vec![0u32; coords], 6);
            for i in 0..6 {
                b[i] = (((x ^ 4) >> i) & 1) as u8;
            }
            decode_reconstructed_w1_bits::<MlDsa44>(&b, 6)
        };
        assert!(run(0).is_ok());
        assert_eq!(
            err(run(40)),
            W1DecodeError::OutOfRange {
                coord: 0,
                value: 44,
                w1_max: 44
            }
        );
    }
}

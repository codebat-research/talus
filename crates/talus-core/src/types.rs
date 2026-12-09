//! Shared types for TALUS: public key, signature, party config.

use crate::level::{MlDsaLevel, PolyVecOps};
use crate::mldsa::{sample_challenge_poly, use_hint};
use crate::params::{N, Q};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::marker::PhantomData;

/// Threshold public key (FIPS 204 compatible), parameterized by ML-DSA level.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(bound = "")]
pub struct ThresholdPublicKey<P: MlDsaLevel> {
    pub rho: [u8; 32],
    pub t: P::S2Vec,
    pub t1: P::S2Vec,
    pub t0: P::S2Vec,
}

impl<P: MlDsaLevel> ThresholdPublicKey<P> {
    /// Serialize to FIPS 204 pkEncode format: ρ || SimpleBitPack(t₁, 10 bits).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(32 + P::K * N * 10 / 8);
        bytes.extend_from_slice(&self.rho);
        let mut bit_buf: u64 = 0;
        let mut bits_in_buf: u32 = 0;
        for i in 0..P::K {
            let poly = self.t1.poly(i);
            for &coeff in &poly.coeffs {
                bit_buf |= (coeff as u64) << bits_in_buf;
                bits_in_buf += 10;
                while bits_in_buf >= 8 {
                    bytes.push(bit_buf as u8);
                    bit_buf >>= 8;
                    bits_in_buf -= 8;
                }
            }
        }
        bytes
    }

    /// Decode from FIPS 204 pkEncode bytes: ρ || SimpleBitPack(t₁, 10 bits).
    ///
    /// Note: t0 is not recoverable from pk alone (set to zero).
    pub fn from_pk_bytes(data: &[u8]) -> Option<Self> {
        let t1_bytes = P::K * N * 10 / 8;
        if data.len() != 32 + t1_bytes {
            return None;
        }
        let mut rho = [0u8; 32];
        rho.copy_from_slice(&data[0..32]);
        let mut t1 = P::s2_zero();
        let mut bit_buf: u64 = 0;
        let mut bits_in_buf: u32 = 0;
        let mut byte_idx = 32;
        for i in 0..P::K {
            let p = t1.poly_mut(i);
            for j in 0..N {
                while bits_in_buf < 10 {
                    bit_buf |= (data[byte_idx] as u64) << bits_in_buf;
                    byte_idx += 1;
                    bits_in_buf += 8;
                }
                p.coeffs[j] = (bit_buf & 0x3FF) as u32;
                bit_buf >>= 10;
                bits_in_buf -= 10;
            }
        }
        let t = P::s2_zero();
        let t0 = P::s2_zero();
        Some(Self { rho, t, t1, t0 })
    }

    /// Compute tr = SHAKE256(pkEncode(pk), 64).
    pub fn compute_tr(&self) -> [u8; 64] {
        let pk_bytes = self.to_bytes();
        let mut hasher = Shake256::default();
        hasher.update(&pk_bytes);
        let mut tr = [0u8; 64];
        hasher.finalize_xof().read(&mut tr);
        tr
    }
}

/// A threshold signature (FIPS 204 compatible)
#[derive(Clone, Debug)]
pub struct ThresholdSignature<P: MlDsaLevel> {
    pub c_tilde: P::CTilde,
    pub z: P::S1Vec,
    pub h: Vec<(usize, usize)>,
    pub _marker: PhantomData<P>,
}

impl<P: MlDsaLevel> serde::Serialize for ThresholdSignature<P> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut st = s.serialize_struct("ThresholdSignature", 3)?;
        st.serialize_field("c_tilde", &self.c_tilde)?;
        st.serialize_field("z", &self.z)?;
        st.serialize_field("h", &self.h)?;
        st.end()
    }
}

impl<'de, P: MlDsaLevel> serde::Deserialize<'de> for ThresholdSignature<P> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(serde::Deserialize)]
        struct Helper<S1, CT> {
            c_tilde: CT,
            z: S1,
            h: Vec<(usize, usize)>,
        }
        let helper = Helper::<P::S1Vec, P::CTilde>::deserialize(d)?;
        Ok(ThresholdSignature {
            c_tilde: helper.c_tilde,
            z: helper.z,
            h: helper.h,
            _marker: PhantomData,
        })
    }
}

impl<P: MlDsaLevel> ThresholdSignature<P> {
    pub fn new(c_tilde: P::CTilde, z: P::S1Vec, h: Vec<(usize, usize)>) -> Self {
        Self {
            c_tilde,
            z,
            h,
            _marker: PhantomData,
        }
    }

    /// Serialize to FIPS 204 sigEncode format.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(self.c_tilde.as_ref());
        // z: Z_ENCODE_BITS per coefficient (18 for ML-DSA-44, 20 for ML-DSA-65/87)
        let z_bits = P::Z_ENCODE_BITS;
        let mut bit_buf: u64 = 0;
        let mut bits_in_buf: u32 = 0;
        for l in 0..P::L {
            let poly = self.z.poly(l);
            for i in 0..N {
                let centered = poly.coeff_centered(i);
                let encoded = (P::GAMMA1 as i64 - centered as i64) as u32;
                bit_buf |= (encoded as u64) << bits_in_buf;
                bits_in_buf += z_bits;
                while bits_in_buf >= 8 {
                    bytes.push(bit_buf as u8);
                    bit_buf >>= 8;
                    bits_in_buf -= 8;
                }
            }
        }
        if bits_in_buf > 0 {
            bytes.push(bit_buf as u8);
        }
        // Hint: FIPS 204 hintBitPack
        let mut hint_positions: Vec<Vec<u8>> = vec![Vec::new(); P::K];
        for &(pi, ci) in &self.h {
            hint_positions[pi].push(ci as u8);
        }
        let mut h_section = vec![0u8; P::OMEGA + P::K];
        let mut offset = 0;
        for i in 0..P::K {
            hint_positions[i].sort_unstable();
            for &pos in &hint_positions[i] {
                if offset < P::OMEGA {
                    h_section[offset] = pos;
                    offset += 1;
                }
            }
            h_section[P::OMEGA + i] = offset as u8;
        }
        bytes.extend_from_slice(&h_section);
        bytes
    }

    /// Decode from FIPS 204 sigEncode bytes — with full Algorithm 14 validation.
    pub fn from_sig_bytes(data: &[u8]) -> Option<Self> {
        let z_bits = P::Z_ENCODE_BITS as usize;
        let z_bytes = P::L * N * z_bits / 8;
        let hint_bytes = P::OMEGA + P::K;
        let expected = P::C_TILDE_BYTES + z_bytes + hint_bytes;
        if data.len() != expected {
            return None;
        }
        // c̃
        let mut c_tilde = P::c_tilde_new();
        c_tilde.as_mut().copy_from_slice(&data[0..P::C_TILDE_BYTES]);
        // z
        let mut z = P::s1_zero();
        let z_mask: u64 = (1u64 << z_bits) - 1;
        let mut bit_buf: u64 = 0;
        let mut bits_in_buf: u32 = 0;
        let mut byte_idx = P::C_TILDE_BYTES;
        for l in 0..P::L {
            let p = z.poly_mut(l);
            for j in 0..N {
                while bits_in_buf < z_bits as u32 {
                    bit_buf |= (data[byte_idx] as u64) << bits_in_buf;
                    byte_idx += 1;
                    bits_in_buf += 8;
                }
                let encoded = (bit_buf & z_mask) as u32;
                bit_buf >>= z_bits;
                bits_in_buf -= z_bits as u32;
                let centered = P::GAMMA1 as i32 - encoded as i32;
                p.coeffs[j] = if centered < 0 {
                    ((centered as i64) + Q as i64) as u32
                } else {
                    centered as u32
                };
            }
        }
        // Hints — FIPS 204 Algorithm 14 (HintBitUnpack)
        let hint_start = P::C_TILDE_BYTES + z_bytes;
        let y = &data[hint_start..];
        let mut hints = Vec::new();
        let mut index = 0usize;
        for i in 0..P::K {
            let cur = y[P::OMEGA + i] as usize;
            if cur < index || cur > P::OMEGA {
                return None;
            }
            let first = index;
            while index < cur {
                if index > first && y[index] <= y[index - 1] {
                    return None;
                }
                if y[index] as usize >= N {
                    return None;
                }
                hints.push((i, y[index] as usize));
                index += 1;
            }
        }
        for item in y.iter().take(P::OMEGA).skip(index) {
            if *item != 0 {
                return None;
            }
        }
        Some(Self::new(c_tilde, z, hints))
    }

    /// Core verify with pre-computed μ (shared by all verify variants).
    pub fn verify_with_mu(&self, pk: &ThresholdPublicKey<P>, mu: &[u8; 64]) -> bool {
        // 1. z-norm check
        if !self.z.check_norm(P::GAMMA1 - P::BETA) {
            return false;
        }

        // 2. Expand challenge (SampleInBall is infallible; no invertibility guard, so a
        //    valid signature whose challenge has a zero NTT coefficient is accepted).
        let c_poly = sample_challenge_poly(self.c_tilde.as_ref(), P::TAU);

        // 3. Compute w' = Az − c·t1·2^d
        let a_matrix = P::expand_a(&pk.rho);
        let az = P::mat_vec_mul(&a_matrix, &self.z);
        let mut w_prime = P::s2_zero();
        for i in 0..P::K {
            let az_poly = az.poly(i);
            let ct1 = pk.t1.poly(i).mul_ntt(&c_poly);
            let w_poly = w_prime.poly_mut(i);
            for j in 0..N {
                let ct1_2d = (((ct1.coeffs[j] as u64) << P::D) % Q as u64) as u32;
                w_poly.coeffs[j] =
                    ((az_poly.coeffs[j] as u64 + Q as u64 - ct1_2d as u64) % Q as u64) as u32;
            }
        }

        // 4. UseHint — flat hint map avoids K inner Vec allocations
        if self.h.len() > P::OMEGA {
            return false;
        }
        let mut hint_map = vec![false; P::K * N];
        for &(pi, ci) in &self.h {
            if pi >= P::K || ci >= N {
                return false;
            }
            hint_map[pi * N + ci] = true;
        }
        let mut w1_prime = P::s2_zero();
        for i in 0..P::K {
            let wp = w_prime.poly(i);
            let w1p = w1_prime.poly_mut(i);
            let hint_row = &hint_map[i * N..(i + 1) * N];
            for ((&hint, &wp_coeff), w1p_coeff) in hint_row
                .iter()
                .zip(wp.coeffs.iter())
                .zip(w1p.coeffs.iter_mut())
            {
                *w1p_coeff = use_hint(hint, wp_coeff, P::GAMMA2);
            }
        }

        // 5. Recompute c̃ from μ
        let c_tilde_prime = compute_c_tilde_from_mu::<P>(mu, &w1_prime);
        c_tilde_prime == self.c_tilde
    }

    /// FIPS 204 Algorithm 8 — verify with pre-formed M' (internal interface).
    pub fn verify_internal(&self, pk: &ThresholdPublicKey<P>, m_prime: &[u8]) -> bool {
        let tr = pk.compute_tr();
        let mut mu_hasher = Shake256::default();
        mu_hasher.update(&tr);
        mu_hasher.update(m_prime);
        let mut mu = [0u8; 64];
        mu_hasher.finalize_xof().read(&mut mu);
        self.verify_with_mu(pk, &mu)
    }

    /// Verify signature against public key and message (FIPS 204 external interface, empty context).
    pub fn verify(&self, pk: &ThresholdPublicKey<P>, message: &[u8]) -> bool {
        let tr = pk.compute_tr();
        let mut mu_hasher = Shake256::default();
        mu_hasher.update(&tr);
        mu_hasher.update(&[0u8, 0u8]); // empty context
        mu_hasher.update(message);
        let mut mu = [0u8; 64];
        mu_hasher.finalize_xof().read(&mut mu);
        self.verify_with_mu(pk, &mu)
    }
}

/// Compute c̃ = SHAKE256(μ || w1Encode(w1), C_TILDE_BYTES).
pub fn compute_c_tilde_from_mu<P: MlDsaLevel>(mu: &[u8; 64], w1: &P::S2Vec) -> P::CTilde {
    let w1_bits = if P::W1_MAX <= 16 { 4u32 } else { 6u32 };
    let mut hasher = Shake256::default();
    hasher.update(mu);
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for i in 0..P::K {
        let poly = w1.poly(i);
        for &c in &poly.coeffs {
            bit_buf |= (c as u64) << bits_in_buf;
            bits_in_buf += w1_bits;
            while bits_in_buf >= 8 {
                hasher.update(&[bit_buf as u8]);
                bit_buf >>= 8;
                bits_in_buf -= 8;
            }
        }
    }
    if bits_in_buf > 0 {
        hasher.update(&[bit_buf as u8]);
    }
    let mut c_tilde = P::c_tilde_new();
    hasher.finalize_xof().read(c_tilde.as_mut());
    c_tilde
}

/// Compute challenge hash following FIPS 204 §5.2 (external interface, empty context).
pub fn compute_challenge_hash<P: MlDsaLevel>(
    w1: &P::S2Vec,
    message: &[u8],
    pk: &ThresholdPublicKey<P>,
) -> P::CTilde {
    let tr = pk.compute_tr();
    let mut mu_hasher = Shake256::default();
    mu_hasher.update(&tr);
    mu_hasher.update(&[0u8, 0u8]);
    mu_hasher.update(message);
    let mut mu = [0u8; 64];
    mu_hasher.finalize_xof().read(&mut mu);
    compute_c_tilde_from_mu::<P>(&mu, w1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel};
    use crate::params::Q;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    fn make_test_pk<P: MlDsaLevel>(rng: &mut ChaCha20Rng) -> ThresholdPublicKey<P> {
        let mut rho = [0u8; 32];
        rand::Rng::fill(rng, &mut rho);
        let a = P::expand_a(&rho);
        let mut rho_prime = [0u8; 64];
        rand::Rng::fill(rng, &mut rho_prime);
        let (s1, s2) = P::expand_s(&rho_prime);
        let as1 = P::mat_vec_mul(&a, &s1);
        let mut t = P::s2_zero();
        for i in 0..P::K {
            for j in 0..N {
                t.poly_mut(i).coeffs[j] = ((as1.poly(i).coeffs[j] as u64
                    + s2.poly(i).coeffs[j] as u64)
                    % Q as u64) as u32;
            }
        }
        let mut t1 = P::s2_zero();
        let mut t0 = P::s2_zero();
        for i in 0..P::K {
            for j in 0..N {
                let (hi, lo) = crate::mldsa::power2round(t.poly(i).coeffs[j], P::D);
                t1.poly_mut(i).coeffs[j] = hi;
                t0.poly_mut(i).coeffs[j] = lo;
            }
        }
        ThresholdPublicKey { rho, t, t1, t0 }
    }

    // ── Public key serialization round-trip ──

    #[test]
    fn test_pk_roundtrip_65() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let pk = make_test_pk::<MlDsa65>(&mut rng);
        let bytes = pk.to_bytes();
        let pk2 = ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&bytes).expect("decode failed");
        let bytes2 = pk2.to_bytes();
        assert_eq!(bytes, bytes2, "pk roundtrip not bit-exact");
        assert_eq!(pk.rho, pk2.rho, "rho mismatch");
        for i in 0..MlDsa65::K {
            for j in 0..N {
                assert_eq!(
                    pk.t1.poly(i).coeffs[j],
                    pk2.t1.poly(i).coeffs[j],
                    "t1 mismatch at poly={}, coeff={}",
                    i,
                    j
                );
            }
        }
    }

    #[test]
    fn test_pk_roundtrip_all_levels() {
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        // ML-DSA-44
        let pk44 = make_test_pk::<MlDsa44>(&mut rng);
        let bytes44 = pk44.to_bytes();
        assert!(ThresholdPublicKey::<MlDsa44>::from_pk_bytes(&bytes44).is_some());
        // ML-DSA-65
        let pk65 = make_test_pk::<MlDsa65>(&mut rng);
        let bytes65 = pk65.to_bytes();
        assert!(ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&bytes65).is_some());
        // ML-DSA-87
        let pk87 = make_test_pk::<MlDsa87>(&mut rng);
        let bytes87 = pk87.to_bytes();
        assert!(ThresholdPublicKey::<MlDsa87>::from_pk_bytes(&bytes87).is_some());
    }

    #[test]
    fn test_pk_decode_rejects_bad_length() {
        assert!(ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&[0u8; 0]).is_none());
        assert!(ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&[0u8; 31]).is_none());
        assert!(ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&[0u8; 1953]).is_none());
        assert!(ThresholdPublicKey::<MlDsa65>::from_pk_bytes(&[0u8; 1951]).is_none());
    }

    // ── Signature serialization round-trip ──

    fn make_test_sig<P: MlDsaLevel>(
        rng: &mut ChaCha20Rng,
        num_hints: usize,
    ) -> ThresholdSignature<P> {
        let mut c_tilde = P::c_tilde_new();
        for b in c_tilde.as_mut() {
            *b = rand::Rng::gen(rng);
        }
        let mut z = P::s1_zero();
        for l in 0..P::L {
            for j in 0..N {
                // z coefficients must be in [-γ₁+β, γ₁-β]
                let max = P::GAMMA1 - P::BETA;
                let val: u32 = rand::Rng::gen::<u32>(rng) % (2 * max);
                z.poly_mut(l).coeffs[j] = if val < max { val } else { Q - (val - max) };
            }
        }
        let mut hints = Vec::new();
        for i in 0..num_hints.min(P::OMEGA) {
            hints.push((i % P::K, (i * 37) % N)); // deterministic spread
        }
        // Sort hints by (poly_idx, coeff_idx) for valid encoding
        hints.sort();
        hints.dedup();
        ThresholdSignature::new(c_tilde, z, hints)
    }

    #[test]
    fn test_sig_roundtrip_65() {
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        for num_hints in [0, 1, 5, 20, MlDsa65::OMEGA] {
            let sig = make_test_sig::<MlDsa65>(&mut rng, num_hints);
            let bytes = sig.to_bytes();
            let sig2 = ThresholdSignature::<MlDsa65>::from_sig_bytes(&bytes)
                .unwrap_or_else(|| panic!("decode failed for {} hints", num_hints));
            let bytes2 = sig2.to_bytes();
            assert_eq!(
                bytes, bytes2,
                "sig roundtrip not bit-exact for {} hints",
                num_hints
            );
        }
    }

    #[test]
    fn test_sig_roundtrip_all_levels() {
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        for hints in [0, 5, 20] {
            let sig44 = make_test_sig::<MlDsa44>(&mut rng, hints);
            assert!(ThresholdSignature::<MlDsa44>::from_sig_bytes(&sig44.to_bytes()).is_some());
            let sig65 = make_test_sig::<MlDsa65>(&mut rng, hints);
            assert!(ThresholdSignature::<MlDsa65>::from_sig_bytes(&sig65.to_bytes()).is_some());
            let sig87 = make_test_sig::<MlDsa87>(&mut rng, hints);
            assert!(ThresholdSignature::<MlDsa87>::from_sig_bytes(&sig87.to_bytes()).is_some());
        }
    }

    // ── Hint encoding edge cases (FIPS 204 Algorithm 14) ──

    #[test]
    fn test_sig_decode_rejects_too_many_hints() {
        // Manually construct bytes with OMEGA+1 hints by setting the offset
        // counters to exceed OMEGA
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let sig = make_test_sig::<MlDsa65>(&mut rng, 0);
        let mut bytes = sig.to_bytes();
        let hint_start =
            MlDsa65::C_TILDE_BYTES + MlDsa65::L * N * MlDsa65::Z_ENCODE_BITS as usize / 8;
        // Set the last offset counter beyond OMEGA
        let last_offset_idx = hint_start + MlDsa65::OMEGA + MlDsa65::K - 1;
        bytes[last_offset_idx] = (MlDsa65::OMEGA + 1) as u8;
        assert!(
            ThresholdSignature::<MlDsa65>::from_sig_bytes(&bytes).is_none(),
            "should reject when offset exceeds OMEGA"
        );
    }

    #[test]
    fn test_sig_decode_rejects_unsorted_hints() {
        // Manually construct hint bytes with unsorted indices within a polynomial
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let sig = make_test_sig::<MlDsa65>(&mut rng, 0);
        let mut bytes = sig.to_bytes();
        let hint_start =
            MlDsa65::C_TILDE_BYTES + MlDsa65::L * N * MlDsa65::Z_ENCODE_BITS as usize / 8;
        // Put two hint indices for poly 0: [5, 3] (unsorted)
        bytes[hint_start] = 5;
        bytes[hint_start + 1] = 3;
        // Set offset for poly 0 = 2, all others = 2
        bytes[hint_start + MlDsa65::OMEGA] = 2; // poly 0 has 2 hints
        for i in 1..MlDsa65::K {
            bytes[hint_start + MlDsa65::OMEGA + i] = 2; // no more hints
        }
        assert!(
            ThresholdSignature::<MlDsa65>::from_sig_bytes(&bytes).is_none(),
            "should reject unsorted hint indices"
        );
    }

    #[test]
    fn test_sig_decode_rejects_nonzero_padding() {
        // Encode sig with 2 hints, then corrupt unused padding bytes
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        let sig = make_test_sig::<MlDsa65>(&mut rng, 2);
        let mut bytes = sig.to_bytes();
        let hint_start =
            MlDsa65::C_TILDE_BYTES + MlDsa65::L * N * MlDsa65::Z_ENCODE_BITS as usize / 8;
        // Find actual hint count from encoded offsets
        let last_offset = bytes[hint_start + MlDsa65::OMEGA + MlDsa65::K - 1] as usize;
        // Set a byte between last_offset and OMEGA to non-zero
        if last_offset < MlDsa65::OMEGA {
            bytes[hint_start + last_offset] = 0xFF;
            assert!(
                ThresholdSignature::<MlDsa65>::from_sig_bytes(&bytes).is_none(),
                "should reject non-zero padding in hint section"
            );
        }
    }

    #[test]
    fn test_sig_decode_rejects_bad_length() {
        assert!(ThresholdSignature::<MlDsa65>::from_sig_bytes(&[0u8; 0]).is_none());
        assert!(ThresholdSignature::<MlDsa65>::from_sig_bytes(&[0u8; 100]).is_none());
        // Correct size for ML-DSA-65: 48 + 5*256*20/8 + 55 + 6 = 48 + 3200 + 61 = 3309
        assert!(ThresholdSignature::<MlDsa65>::from_sig_bytes(&[0u8; 3308]).is_none());
        assert!(ThresholdSignature::<MlDsa65>::from_sig_bytes(&[0u8; 3310]).is_none());
    }

    // ── Signature size constants ──

    #[test]
    fn test_signature_sizes_fips204() {
        // FIPS 204 Table 1: signature sizes
        // ML-DSA-44: 2420 bytes
        let sig44 = make_test_sig::<MlDsa44>(&mut ChaCha20Rng::seed_from_u64(1), 0);
        assert_eq!(sig44.to_bytes().len(), 2420, "ML-DSA-44 sig size");
        // ML-DSA-65: 3309 bytes
        let sig65 = make_test_sig::<MlDsa65>(&mut ChaCha20Rng::seed_from_u64(2), 0);
        assert_eq!(sig65.to_bytes().len(), 3309, "ML-DSA-65 sig size");
        // ML-DSA-87: 4627 bytes
        let sig87 = make_test_sig::<MlDsa87>(&mut ChaCha20Rng::seed_from_u64(3), 0);
        assert_eq!(sig87.to_bytes().len(), 4627, "ML-DSA-87 sig size");
    }

    #[test]
    fn test_pk_sizes_fips204() {
        // FIPS 204 Table 1: public key sizes
        let mut rng = ChaCha20Rng::seed_from_u64(42);
        assert_eq!(
            make_test_pk::<MlDsa44>(&mut rng).to_bytes().len(),
            1312,
            "ML-DSA-44 pk size"
        );
        assert_eq!(
            make_test_pk::<MlDsa65>(&mut rng).to_bytes().len(),
            1952,
            "ML-DSA-65 pk size"
        );
        assert_eq!(
            make_test_pk::<MlDsa87>(&mut rng).to_bytes().len(),
            2592,
            "ML-DSA-87 pk size"
        );
    }
}

//! ACVP (Automated Cryptographic Validation Protocol) test vector runner.
//!
//! Exercises the **shared ML-DSA building blocks** (NTT, ExpandA/S/Mask,
//! Decompose, MakeHint, UseHint, SampleInBall) that underpin the TALUS
//! threshold protocol, by running NIST's official FIPS 204 test vectors.
//!
//! - keyGen: exercises ExpandA, ExpandS, mat_vec_mul, Power2Round
//! - sigGen: exercises ExpandMask, SampleInBall, MakeHint, signing loop
//! - sigVer: exercises ThresholdSignature::verify_internal / verify_with_mu
//!
//! Test vectors from: https://github.com/usnistgov/ACVP-Server/

use serde::Deserialize;
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::path::Path;

use talus_core::level::{MlDsa44, MlDsa65, MlDsa87, MlDsaLevel, PolyVecOps};
use talus_core::mldsa::{decompose, high_bits, make_hint, power2round, sample_challenge_poly};
use talus_core::params::{N, Q};
use talus_core::types::{compute_c_tilde_from_mu, ThresholdPublicKey, ThresholdSignature};

fn hex_decode(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn hex_encode(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02X}", b)).collect()
}

// ══════════════════════════════════════════════════════════════════════════
// FIPS 204 encoding helpers (test-only, for ACVP byte-exact comparison)
// ══════════════════════════════════════════════════════════════════════════

/// FIPS 204 Algorithm 21 (CoeffFromHalfByte) — η-bounded bit-pack.
fn bit_pack_eta<P: MlDsaLevel>(poly: &talus_core::ring::Poly, out: &mut Vec<u8>) {
    let eta = P::ETA;
    let bitlen: u32 = if eta == 2 { 3 } else { 4 };
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for j in 0..N {
        let centered = if poly.coeffs[j] > Q / 2 {
            poly.coeffs[j] as i32 - Q as i32
        } else {
            poly.coeffs[j] as i32
        };
        let z = (eta as i32 - centered) as u32;
        bit_buf |= (z as u64) << bits_in_buf;
        bits_in_buf += bitlen;
        while bits_in_buf >= 8 {
            out.push(bit_buf as u8);
            bit_buf >>= 8;
            bits_in_buf -= 8;
        }
    }
}

/// Bit-pack t₀: z = 2^(d-1) - centered(coeff), 13 bits per coefficient.
fn bit_pack_t0<P: MlDsaLevel>(poly: &talus_core::ring::Poly, out: &mut Vec<u8>) {
    let half = 1i32 << (P::D - 1);
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for j in 0..N {
        let centered = if poly.coeffs[j] > Q / 2 {
            poly.coeffs[j] as i32 - Q as i32
        } else {
            poly.coeffs[j] as i32
        };
        let z = (half - centered) as u32;
        bit_buf |= (z as u64) << bits_in_buf;
        bits_in_buf += 13;
        while bits_in_buf >= 8 {
            out.push(bit_buf as u8);
            bit_buf >>= 8;
            bits_in_buf -= 8;
        }
    }
    if bits_in_buf > 0 {
        out.push(bit_buf as u8);
    }
}

/// Bit-unpack η-bounded coefficients.
fn bit_unpack_eta<P: MlDsaLevel>(
    data: &[u8],
    offset: &mut usize,
    poly: &mut talus_core::ring::Poly,
) {
    let eta = P::ETA;
    let bitlen: u32 = if eta == 2 { 3 } else { 4 };
    let mask: u64 = (1u64 << bitlen) - 1;
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for j in 0..N {
        while bits_in_buf < bitlen {
            bit_buf |= (data[*offset] as u64) << bits_in_buf;
            *offset += 1;
            bits_in_buf += 8;
        }
        let z_val = (bit_buf & mask) as i32;
        bit_buf >>= bitlen;
        bits_in_buf -= bitlen;
        let centered = eta as i32 - z_val;
        poly.coeffs[j] = if centered < 0 {
            ((centered as i64) + Q as i64) as u32
        } else {
            centered as u32
        };
    }
}

/// Bit-unpack t₀: 13 bits.
fn bit_unpack_t0<P: MlDsaLevel>(
    data: &[u8],
    offset: &mut usize,
    poly: &mut talus_core::ring::Poly,
) {
    let half = 1i32 << (P::D - 1);
    let mut bit_buf: u64 = 0;
    let mut bits_in_buf: u32 = 0;
    for j in 0..N {
        while bits_in_buf < 13 {
            bit_buf |= (data[*offset] as u64) << bits_in_buf;
            *offset += 1;
            bits_in_buf += 8;
        }
        let z_val = (bit_buf & 0x1FFF) as i32;
        bit_buf >>= 13;
        bits_in_buf -= 13;
        let centered = half - z_val;
        poly.coeffs[j] = if centered < 0 {
            ((centered as i64) + Q as i64) as u32
        } else {
            centered as u32
        };
    }
}

/// FIPS 204 skEncode
fn sk_encode<P: MlDsaLevel>(
    rho: &[u8; 32],
    big_k: &[u8; 32],
    tr: &[u8; 64],
    s1: &P::S1Vec,
    s2: &P::S2Vec,
    t0: &P::S2Vec,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(rho);
    out.extend_from_slice(big_k);
    out.extend_from_slice(tr);
    for l in 0..P::L {
        bit_pack_eta::<P>(s1.poly(l), &mut out);
    }
    for k in 0..P::K {
        bit_pack_eta::<P>(s2.poly(k), &mut out);
    }
    for k in 0..P::K {
        bit_pack_t0::<P>(t0.poly(k), &mut out);
    }
    out
}

/// FIPS 204 skDecode (into individual components for signing)
struct DecodedSk<P: MlDsaLevel> {
    rho: [u8; 32],
    big_k: [u8; 32],
    tr: [u8; 64],
    s1: P::S1Vec,
    s2: P::S2Vec,
    t0: P::S2Vec,
}

fn sk_decode<P: MlDsaLevel>(data: &[u8]) -> Option<DecodedSk<P>> {
    let eta_bits: usize = if P::ETA == 2 { 3 } else { 4 };
    let s1_bytes = P::L * N * eta_bits / 8;
    let s2_bytes = P::K * N * eta_bits / 8;
    let t0_bytes = P::K * N * 13 / 8;
    let expected = 32 + 32 + 64 + s1_bytes + s2_bytes + t0_bytes;
    if data.len() != expected {
        return None;
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&data[0..32]);
    let mut big_k = [0u8; 32];
    big_k.copy_from_slice(&data[32..64]);
    let mut tr = [0u8; 64];
    tr.copy_from_slice(&data[64..128]);
    let mut offset = 128;
    let mut s1 = P::s1_zero();
    for l in 0..P::L {
        bit_unpack_eta::<P>(data, &mut offset, s1.poly_mut(l));
    }
    let mut s2 = P::s2_zero();
    for k in 0..P::K {
        bit_unpack_eta::<P>(data, &mut offset, s2.poly_mut(k));
    }
    let mut t0 = P::s2_zero();
    for k in 0..P::K {
        bit_unpack_t0::<P>(data, &mut offset, t0.poly_mut(k));
    }
    Some(DecodedSk {
        rho,
        big_k,
        tr,
        s1,
        s2,
        t0,
    })
}

// ══════════════════════════════════════════════════════════════════════════
// FIPS 204 Algorithm 1 (KeyGen) — using shared building blocks
// ══════════════════════════════════════════════════════════════════════════

fn acvp_keygen<P: MlDsaLevel>(xi: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    // (ρ, ρ', K) = SHAKE256(ξ || k || ℓ, 128)
    let mut hasher = Shake256::default();
    hasher.update(xi);
    hasher.update(&[P::K as u8, P::L as u8]);
    let mut hash_out = [0u8; 128];
    hasher.finalize_xof().read(&mut hash_out);

    let mut rho = [0u8; 32];
    rho.copy_from_slice(&hash_out[0..32]);
    let mut rho_prime = [0u8; 64];
    rho_prime.copy_from_slice(&hash_out[32..96]);
    let mut big_k = [0u8; 32];
    big_k.copy_from_slice(&hash_out[96..128]);

    let a_matrix = P::expand_a(&rho);
    let (s1, s2) = P::expand_s(&rho_prime);

    // t = A·s₁ + s₂
    let as1 = P::mat_vec_mul(&a_matrix, &s1);
    let mut t = P::s2_zero();
    for i in 0..P::K {
        let tp = t.poly_mut(i);
        for j in 0..N {
            tp.coeffs[j] =
                ((as1.poly(i).coeffs[j] as u64 + s2.poly(i).coeffs[j] as u64) % Q as u64) as u32;
        }
    }

    // (t₁, t₀) = Power2Round(t, d)
    let mut t1 = P::s2_zero();
    let mut t0 = P::s2_zero();
    for i in 0..P::K {
        for j in 0..N {
            let (hi, lo) = power2round(t.poly(i).coeffs[j], P::D);
            t1.poly_mut(i).coeffs[j] = hi;
            t0.poly_mut(i).coeffs[j] = lo;
        }
    }

    // pkEncode via ThresholdPublicKey::to_bytes
    let pk = ThresholdPublicKey::<P> {
        rho,
        t: P::s2_zero(),
        t1: t1.clone(),
        t0: t0.clone(),
    };
    let pk_bytes = pk.to_bytes();

    // tr = SHAKE256(pkEncode, 64)
    let tr = pk.compute_tr();

    let sk_bytes = sk_encode::<P>(&rho, &big_k, &tr, &s1, &s2, &t0);
    (pk_bytes, sk_bytes)
}

// ══════════════════════════════════════════════════════════════════════════
// FIPS 204 Algorithm 7 (Sign_internal) — using shared building blocks
// ══════════════════════════════════════════════════════════════════════════

fn acvp_sign_internal<P: MlDsaLevel>(
    sk: &DecodedSk<P>,
    mu: &[u8; 64],
    rnd: &[u8; 32],
) -> Option<Vec<u8>> {
    let a_matrix = P::expand_a(&sk.rho);

    // ρ'' = SHAKE256(K || rnd || μ, 64)
    let mut rho_pp_hasher = Shake256::default();
    rho_pp_hasher.update(&sk.big_k);
    rho_pp_hasher.update(rnd);
    rho_pp_hasher.update(mu);
    let mut rho_pp = [0u8; 64];
    rho_pp_hasher.finalize_xof().read(&mut rho_pp);

    for kappa in 0..1000usize {
        let y = P::sample_y(&rho_pp, (kappa as u16) * (P::L as u16));
        let w = P::mat_vec_mul(&a_matrix, &y);

        let mut w1 = P::s2_zero();
        for i in 0..P::K {
            for j in 0..N {
                w1.poly_mut(i).coeffs[j] = high_bits(w.poly(i).coeffs[j], P::GAMMA2);
            }
        }

        let c_tilde = compute_c_tilde_from_mu::<P>(mu, &w1);
        let c_poly = sample_challenge_poly(c_tilde.as_ref(), P::TAU);

        // z = y + c·s₁
        let mut z = P::s1_zero();
        for l in 0..P::L {
            let cs1_l = sk.s1.poly(l).mul_ntt(&c_poly);
            for n in 0..N {
                z.poly_mut(l).coeffs[n] =
                    ((y.poly(l).coeffs[n] as u64 + cs1_l.coeffs[n] as u64) % Q as u64) as u32;
            }
        }
        if !z.check_norm(P::GAMMA1 - P::BETA) {
            continue;
        }

        // r = w − c·s₂
        let mut w_minus_cs2 = P::s2_zero();
        for i in 0..P::K {
            let cs2_i = sk.s2.poly(i).mul_ntt(&c_poly);
            for j in 0..N {
                w_minus_cs2.poly_mut(i).coeffs[j] = ((w.poly(i).coeffs[j] as u64 + Q as u64
                    - cs2_i.coeffs[j] as u64)
                    % Q as u64) as u32;
            }
        }

        let mut r0_bad = false;
        for i in 0..P::K {
            for j in 0..N {
                let (_, r0) = decompose(w_minus_cs2.poly(i).coeffs[j], P::GAMMA2);
                if r0.unsigned_abs() >= P::GAMMA2 - P::BETA {
                    r0_bad = true;
                    break;
                }
            }
            if r0_bad {
                break;
            }
        }
        if r0_bad {
            continue;
        }

        // c·t₀
        let mut ct0 = P::s2_zero();
        for i in 0..P::K {
            *ct0.poly_mut(i) = sk.t0.poly(i).mul_ntt(&c_poly);
        }
        if (0..P::K).any(|i| !ct0.poly(i).check_norm(P::GAMMA2)) {
            continue;
        }

        // h = MakeHint(−ct₀, w − cs₂ + ct₀)
        let mut hints = Vec::new();
        for i in 0..P::K {
            for j in 0..N {
                let ct0_j = ct0.poly(i).coeffs[j];
                let w_prime_j =
                    ((w_minus_cs2.poly(i).coeffs[j] as u64 + ct0_j as u64) % Q as u64) as u32;
                let neg_ct0 = if ct0_j > Q / 2 {
                    (Q - ct0_j) as i32
                } else {
                    -(ct0_j as i32)
                };
                if make_hint(neg_ct0, w_prime_j as i32, P::GAMMA2) {
                    hints.push((i, j));
                }
            }
        }
        if hints.len() > P::OMEGA {
            continue;
        }

        let sig = ThresholdSignature::<P>::new(c_tilde, z, hints);
        return Some(sig.to_bytes());
    }
    None
}

// ══════════════════════════════════════════════════════════════════════════
// JSON structures
// ══════════════════════════════════════════════════════════════════════════

#[derive(Deserialize)]
struct AcvpFile {
    #[serde(rename = "testGroups")]
    test_groups: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct KeyGenGroup {
    #[serde(rename = "tgId")]
    tg_id: u32,
    #[serde(rename = "parameterSet")]
    parameter_set: String,
    tests: Vec<KeyGenPrompt>,
}

#[derive(Deserialize)]
struct KeyGenPrompt {
    #[serde(rename = "tcId")]
    tc_id: u32,
    seed: String,
}

#[derive(Deserialize)]
struct KeyGenExpected {
    #[serde(rename = "tgId")]
    _tg_id: u32,
    tests: Vec<KeyGenResult>,
}

#[derive(Deserialize)]
struct KeyGenResult {
    #[serde(rename = "tcId")]
    tc_id: u32,
    pk: String,
    sk: String,
}

#[derive(Deserialize)]
struct SigGenGroup {
    #[serde(rename = "tgId")]
    tg_id: u32,
    #[serde(rename = "parameterSet")]
    parameter_set: String,
    deterministic: Option<bool>,
    #[serde(rename = "signatureInterface")]
    signature_interface: Option<String>,
    #[serde(rename = "externalMu")]
    external_mu: Option<bool>,
    tests: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct SigVerGroup {
    #[serde(rename = "tgId")]
    tg_id: u32,
    #[serde(rename = "parameterSet")]
    parameter_set: String,
    #[serde(rename = "signatureInterface")]
    signature_interface: Option<String>,
    #[serde(rename = "externalMu")]
    external_mu: Option<bool>,
    tests: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct SigVerExpectedResult {
    #[serde(rename = "tcId")]
    tc_id: u32,
    #[serde(rename = "testPassed")]
    test_passed: bool,
}

fn acvp_dir() -> std::path::PathBuf {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    Path::new(&manifest)
        .join("../../acvp-vectors")
        .to_path_buf()
}

// ══════════════════════════════════════════════════════════════════════════
// keyGen tests
// ══════════════════════════════════════════════════════════════════════════

fn run_keygen_level<P: MlDsaLevel>(
    prompts: &[KeyGenPrompt],
    expected: &[KeyGenResult],
    label: &str,
) -> (usize, usize) {
    let mut pass = 0;
    let mut fail = 0;
    for prompt in prompts {
        let exp = expected.iter().find(|e| e.tc_id == prompt.tc_id).unwrap();
        let seed_bytes = hex_decode(&prompt.seed);
        let mut seed = [0u8; 32];
        seed.copy_from_slice(&seed_bytes);

        let (pk_bytes, sk_bytes) = acvp_keygen::<P>(&seed);
        let pk_hex = hex_encode(&pk_bytes);
        let sk_hex = hex_encode(&sk_bytes);

        if pk_hex == exp.pk && sk_hex == exp.sk {
            pass += 1;
        } else {
            fail += 1;
            if pk_hex != exp.pk {
                eprintln!(
                    "  FAIL {} tc={}: pk mismatch (first diff byte ~{})",
                    label,
                    prompt.tc_id,
                    pk_hex
                        .chars()
                        .zip(exp.pk.chars())
                        .position(|(a, b)| a != b)
                        .unwrap_or(pk_hex.len())
                        / 2
                );
            }
            if sk_hex != exp.sk {
                eprintln!(
                    "  FAIL {} tc={}: sk mismatch (first diff byte ~{})",
                    label,
                    prompt.tc_id,
                    sk_hex
                        .chars()
                        .zip(exp.sk.chars())
                        .position(|(a, b)| a != b)
                        .unwrap_or(sk_hex.len())
                        / 2
                );
            }
        }
    }
    (pass, fail)
}

#[test]
fn test_acvp_keygen() {
    let dir = acvp_dir().join("keygen");
    let prompt_path = dir.join("prompt.json");
    let expected_path = dir.join("expectedResults.json");
    if !prompt_path.exists() {
        panic!("ACVP keyGen vectors not found at {:?}; the byte-exact ACVP check cannot pass without them", prompt_path);
    }

    let prompt_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&prompt_path).unwrap()).unwrap();
    let expected_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&expected_path).unwrap()).unwrap();

    let mut total_pass = 0;
    let mut total_fail = 0;
    for (pg, eg) in prompt_data
        .test_groups
        .iter()
        .zip(expected_data.test_groups.iter())
    {
        let group: KeyGenGroup = serde_json::from_value(pg.clone()).unwrap();
        let exp_group: KeyGenExpected = serde_json::from_value(eg.clone()).unwrap();
        let (p, f) = match group.parameter_set.as_str() {
            "ML-DSA-44" => run_keygen_level::<MlDsa44>(&group.tests, &exp_group.tests, "ML-DSA-44"),
            "ML-DSA-65" => run_keygen_level::<MlDsa65>(&group.tests, &exp_group.tests, "ML-DSA-65"),
            "ML-DSA-87" => run_keygen_level::<MlDsa87>(&group.tests, &exp_group.tests, "ML-DSA-87"),
            other => {
                eprintln!("  Unknown parameterSet: {}", other);
                continue;
            }
        };
        println!(
            "  keyGen tgId={} {}: {}/{} passed",
            group.tg_id,
            group.parameter_set,
            p,
            p + f
        );
        total_pass += p;
        total_fail += f;
    }
    println!(
        "keyGen total: {}/{} passed",
        total_pass,
        total_pass + total_fail
    );
    assert_eq!(total_fail, 0, "Some keyGen test vectors failed!");
    assert!(total_pass > 0, "no keyGen test vectors were exercised");
}

// ══════════════════════════════════════════════════════════════════════════
// sigGen tests (internal deterministic)
// ══════════════════════════════════════════════════════════════════════════

fn run_siggen_internal_det<P: MlDsaLevel>(
    tests: &[serde_json::Value],
    expected: &[serde_json::Value],
    external_mu: bool,
    label: &str,
) -> (usize, usize) {
    let mut pass = 0;
    let mut fail = 0;
    let rnd = [0u8; 32];

    for test in tests {
        let tc_id = test["tcId"].as_u64().unwrap() as u32;
        let sk_hex = test["sk"].as_str().unwrap();
        let sk_bytes = hex_decode(sk_hex);
        let sk: DecodedSk<P> = match sk_decode::<P>(&sk_bytes) {
            Some(s) => s,
            None => {
                eprintln!("  FAIL {} tc={}: sk_decode failed", label, tc_id);
                fail += 1;
                continue;
            }
        };

        let mu = if external_mu {
            let mu_hex = test["mu"].as_str().unwrap();
            let mu_bytes = hex_decode(mu_hex);
            let mut mu = [0u8; 64];
            mu.copy_from_slice(&mu_bytes);
            mu
        } else {
            let msg_hex = test["message"].as_str().unwrap();
            let msg = hex_decode(msg_hex);
            let mut mu_hasher = Shake256::default();
            mu_hasher.update(&sk.tr);
            mu_hasher.update(&msg);
            let mut mu = [0u8; 64];
            mu_hasher.finalize_xof().read(&mut mu);
            mu
        };

        let sig_bytes = match acvp_sign_internal::<P>(&sk, &mu, &rnd) {
            Some(s) => s,
            None => {
                eprintln!("  FAIL {} tc={}: signing failed", label, tc_id);
                fail += 1;
                continue;
            }
        };
        let sig_hex = hex_encode(&sig_bytes);

        let exp = expected
            .iter()
            .find(|e| e["tcId"].as_u64().unwrap() as u32 == tc_id)
            .unwrap();
        let exp_sig = exp["signature"].as_str().unwrap();
        if sig_hex == exp_sig {
            pass += 1;
        } else {
            fail += 1;
            let first_diff = sig_hex
                .chars()
                .zip(exp_sig.chars())
                .position(|(a, b)| a != b)
                .unwrap_or(sig_hex.len())
                / 2;
            eprintln!(
                "  FAIL {} tc={}: sig mismatch (first diff byte ~{})",
                label, tc_id, first_diff
            );
        }
    }
    (pass, fail)
}

#[test]
fn test_acvp_siggen_internal() {
    let dir = acvp_dir().join("siggen");
    let prompt_path = dir.join("prompt.json");
    let expected_path = dir.join("expectedResults.json");
    if !prompt_path.exists() {
        panic!("ACVP sigGen vectors not found at {:?}; the byte-exact ACVP check cannot pass without them", prompt_path);
    }

    let prompt_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&prompt_path).unwrap()).unwrap();
    let expected_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&expected_path).unwrap()).unwrap();

    let mut total_pass = 0;
    let mut total_fail = 0;
    for (pg, eg) in prompt_data
        .test_groups
        .iter()
        .zip(expected_data.test_groups.iter())
    {
        let group: SigGenGroup = serde_json::from_value(pg.clone()).unwrap();
        let exp_group: serde_json::Value = eg.clone();
        let exp_tests = exp_group["tests"].as_array().unwrap();

        let iface = group.signature_interface.as_deref().unwrap_or("");
        let det = group.deterministic.unwrap_or(false);
        if iface != "internal" || !det {
            continue;
        }

        let ext_mu = group.external_mu.unwrap_or(false);
        let label = format!("{} int/det/extMu={}", group.parameter_set, ext_mu);
        let (p, f) = match group.parameter_set.as_str() {
            "ML-DSA-44" => {
                run_siggen_internal_det::<MlDsa44>(&group.tests, exp_tests, ext_mu, &label)
            }
            "ML-DSA-65" => {
                run_siggen_internal_det::<MlDsa65>(&group.tests, exp_tests, ext_mu, &label)
            }
            "ML-DSA-87" => {
                run_siggen_internal_det::<MlDsa87>(&group.tests, exp_tests, ext_mu, &label)
            }
            _ => continue,
        };
        println!(
            "  sigGen tgId={} {}: {}/{} passed",
            group.tg_id,
            label,
            p,
            p + f
        );
        total_pass += p;
        total_fail += f;
    }
    println!(
        "sigGen (internal/det) total: {}/{} passed",
        total_pass,
        total_pass + total_fail
    );
    assert_eq!(total_fail, 0, "Some sigGen test vectors failed!");
    assert!(total_pass > 0, "no sigGen test vectors were exercised");
}

// ══════════════════════════════════════════════════════════════════════════
// sigVer tests — uses ThresholdSignature::verify_internal / verify_with_mu
// ══════════════════════════════════════════════════════════════════════════

fn run_sigver_internal<P: MlDsaLevel>(
    tests: &[serde_json::Value],
    expected: &[SigVerExpectedResult],
    external_mu: bool,
    label: &str,
) -> (usize, usize) {
    let mut pass = 0;
    let mut fail = 0;

    for test in tests {
        let tc_id = test["tcId"].as_u64().unwrap() as u32;
        let pk_hex = test["pk"].as_str().unwrap();
        let sig_hex = test["signature"].as_str().unwrap();
        let pk_bytes = hex_decode(pk_hex);
        let sig_bytes = hex_decode(sig_hex);

        // Decode using the threshold types directly
        let pk: ThresholdPublicKey<P> = match ThresholdPublicKey::from_pk_bytes(&pk_bytes) {
            Some(p) => p,
            None => {
                let exp = expected.iter().find(|e| e.tc_id == tc_id).unwrap();
                if !exp.test_passed {
                    pass += 1;
                } else {
                    eprintln!(
                        "  FAIL {} tc={}: pk_decode failed but expected pass",
                        label, tc_id
                    );
                    fail += 1;
                }
                continue;
            }
        };

        let sig: ThresholdSignature<P> = match ThresholdSignature::from_sig_bytes(&sig_bytes) {
            Some(s) => s,
            None => {
                let exp = expected.iter().find(|e| e.tc_id == tc_id).unwrap();
                if !exp.test_passed {
                    pass += 1;
                } else {
                    eprintln!(
                        "  FAIL {} tc={}: sig_decode failed but expected pass",
                        label, tc_id
                    );
                    fail += 1;
                }
                continue;
            }
        };

        // Verify using the threshold signature's verify methods
        let result = if external_mu {
            let mu_hex = test["mu"].as_str().unwrap();
            let mu_bytes = hex_decode(mu_hex);
            let mut mu = [0u8; 64];
            mu.copy_from_slice(&mu_bytes);
            sig.verify_with_mu(&pk, &mu)
        } else {
            let msg_hex = test["message"].as_str().unwrap();
            let msg = hex_decode(msg_hex);
            sig.verify_internal(&pk, &msg)
        };

        let exp = expected.iter().find(|e| e.tc_id == tc_id).unwrap();
        if result == exp.test_passed {
            pass += 1;
        } else {
            fail += 1;
            eprintln!(
                "  FAIL {} tc={}: got {} expected {}",
                label, tc_id, result, exp.test_passed
            );
        }
    }
    (pass, fail)
}

#[test]
fn test_acvp_sigver_internal() {
    let dir = acvp_dir().join("sigver");
    let prompt_path = dir.join("prompt.json");
    let expected_path = dir.join("expectedResults.json");
    if !prompt_path.exists() {
        panic!("ACVP sigVer vectors not found at {:?}; the byte-exact ACVP check cannot pass without them", prompt_path);
    }

    let prompt_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&prompt_path).unwrap()).unwrap();
    let expected_data: AcvpFile =
        serde_json::from_str(&std::fs::read_to_string(&expected_path).unwrap()).unwrap();

    let mut total_pass = 0;
    let mut total_fail = 0;
    for (pg, eg) in prompt_data
        .test_groups
        .iter()
        .zip(expected_data.test_groups.iter())
    {
        let group: SigVerGroup = serde_json::from_value(pg.clone()).unwrap();
        let exp_results: Vec<SigVerExpectedResult> = {
            let eg_obj: serde_json::Value = eg.clone();
            serde_json::from_value(eg_obj["tests"].clone()).unwrap()
        };

        let iface = group.signature_interface.as_deref().unwrap_or("");
        if iface != "internal" {
            continue;
        }

        let ext_mu = group.external_mu.unwrap_or(false);
        let label = format!("{} int/extMu={}", group.parameter_set, ext_mu);
        let (p, f) = match group.parameter_set.as_str() {
            "ML-DSA-44" => {
                run_sigver_internal::<MlDsa44>(&group.tests, &exp_results, ext_mu, &label)
            }
            "ML-DSA-65" => {
                run_sigver_internal::<MlDsa65>(&group.tests, &exp_results, ext_mu, &label)
            }
            "ML-DSA-87" => {
                run_sigver_internal::<MlDsa87>(&group.tests, &exp_results, ext_mu, &label)
            }
            _ => continue,
        };
        println!(
            "  sigVer tgId={} {}: {}/{} passed",
            group.tg_id,
            label,
            p,
            p + f
        );
        total_pass += p;
        total_fail += f;
    }
    println!(
        "sigVer (internal) total: {}/{} passed",
        total_pass,
        total_pass + total_fail
    );
    assert_eq!(total_fail, 0, "Some sigVer test vectors failed!");
    assert!(total_pass > 0, "no sigVer test vectors were exercised");
}

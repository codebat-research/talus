// The profile helpers of the frozen harness (os-model encoding) and two test shims, included at
// the root of the equivalence test because the frozen generator calls them as `crate::...`.
// Block 3 is a verbatim copy of `src/bin/e2e_v651_tags.rs` (see `frozen_bank/mod.rs`).

use sha3::{digest::{ExtendableOutput, Update, XofReader}, Shake256};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

/// Test shim: the profile switch (the frozen file sets it once in `main`).
pub static E4_OS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn e4_os() -> bool {
    E4_OS.load(std::sync::atomic::Ordering::SeqCst)
}
/// Test shim: the archived deterministic stream in both profiles (the frozen file uses the OS
/// generator in os-model).
fn e4_rng_or(test_seed: u64) -> ChaCha20Rng {
    ChaCha20Rng::seed_from_u64(test_seed)
}

// BEGIN FROZEN BLOCK 3
/// os-model: H = H' = SHAKE256; the first n output bytes (prefix semantics).
pub(crate) fn e4_shake(input: &[u8], n: usize) -> Vec<u8> {
    let mut h = Shake256::default();
    h.update(input);
    let mut o = vec![0u8; n];
    h.finalize_xof().read(&mut o);
    o
}
/// os-model: the SHAKE256 output stream of one H query (read sequentially).
pub(crate) fn e4_xof(input: &[u8]) -> impl XofReader {
    let mut h = Shake256::default();
    h.update(input);
    h.finalize_xof()
}

/// Direct expansion-stream Fisher-Yates: no SHA3/ChaCha reseeding of a short public coin.
fn e4_shuffle<R: XofReader>(rd: &mut R, size: usize) -> Vec<usize> {
    let mut p: Vec<usize> = (0..size).collect();
    for i in (1..size).rev() {
        let top = u64::try_from(i).expect("shuffle size exceeds u64");
        let bits = 64 - top.leading_zeros();
        let nbytes = ((bits + 7) / 8) as usize;
        let mask = u64::MAX >> (64 - bits);
        let j = loop {
            let mut b = [0u8; 8];
            rd.read(&mut b[..nbytes]);
            let x = u64::from_le_bytes(b) & mask;
            if x <= top { break usize::try_from(x).expect("shuffle index exceeds usize"); }
        };
        p.swap(i, j);
    }
    p
}
fn e4_public_permutations(input: &[u8], suppliers: usize, size: usize) -> Vec<Vec<usize>> {
    // re-evaluates the SAME 213-byte expansion input (not a new distinct H input)
    e4_count(&E4Q_PERM_REEVAL);
    let mut rd = e4_xof(input);
    // First 30 bytes were used for the existing Kp coin/header. Use independent suffix bytes.
    let mut prefix = [0u8; 30];
    rd.read(&mut prefix);
    (0..suppliers).map(|_| e4_shuffle(&mut rd, size)).collect()
}
/// a 32-byte context from an existing context string. The paper does not specify ctx_B; this is ONE extra
/// SHAKE256 evaluation per use, NOT in the paper's query ledger (recorded as an open item).
/// per-role counters of SHAKE256 evaluations in os-model (printed; used for the query-ledger delta).
pub(crate) static E4Q_CTX: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_COM: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_EXP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_PERM_REEVAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) static E4Q_VALID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(crate) fn e4_count(c: &std::sync::atomic::AtomicU64) {
    c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
}
fn e4_counts() -> String {
    let g = |c: &std::sync::atomic::AtomicU64| c.load(std::sync::atomic::Ordering::SeqCst);
    format!("e4q[ctx={},com_evals={},exp={},perm_reeval={},valid={}]", g(&E4Q_CTX), g(&E4Q_COM), g(&E4Q_EXP), g(&E4Q_PERM_REEVAL), g(&E4Q_VALID))
}
/// ctx_B from TWO components, each LE64-length-prefixed (injective; replaces the ambiguous "cc|ctx" join).
/// Still ONE extra SHAKE256 evaluation per distinct context, outside the paper's current query ledger (counted).
pub(crate) fn e4_ctx32_2(tag: &[u8], a: &str, b: &str) -> [u8; 32] {
    let mut i = tag.to_vec();
    for s in [a, b] {
        i.extend_from_slice(&(s.len() as u64).to_le_bytes());
        i.extend_from_slice(s.as_bytes());
    }
    e4_count(&E4Q_CTX);
    let v = e4_shake(&i, 32);
    let mut o = [0u8; 32];
    o.copy_from_slice(&v);
    o
}
pub(crate) fn e4_ctx32(tag: &[u8], s: &str) -> [u8; 32] {
    e4_count(&E4Q_CTX);
    let mut i = tag.to_vec();
    i.extend_from_slice(&(s.len() as u64).to_le_bytes());
    i.extend_from_slice(s.as_bytes());
    let v = e4_shake(&i, 32);
    let mut o = [0u8; 32];
    o.copy_from_slice(&v);
    o
}
/// VALID manifest accumulator. test-deterministic: SHA3-256 of the concatenation (byte-identical to the archived
/// streaming hash). os-model: SHAKE256("TALUS-bank-valid-digest\0" (24 B) || ctx_B || len(M) (8 B LE) || M), 32 bytes.
pub(crate) struct E4Manifest {
    buf: Vec<u8>,
}
impl E4Manifest {
    pub(crate) fn new() -> Self {
        E4Manifest { buf: Vec::new() }
    }
    pub(crate) fn update(&mut self, b: impl AsRef<[u8]>) {
        // os-model: canonical M(B) = sequence of LE64-length-framed components (injective);
        // test-deterministic: raw concatenation (byte-compatible with the archived SHA3 manifest)
        if e4_os() {
            self.buf.extend_from_slice(&(b.as_ref().len() as u64).to_le_bytes());
        }
        self.buf.extend_from_slice(b.as_ref());
    }
    pub(crate) fn finish(&self, bank_ctx: &str) -> Vec<u8> {
        if e4_os() {
            let ctx_b = e4_ctx32(b"TALUS-v1-bank-context-derivation\x00", bank_ctx);
            let mut i = b"TALUS-bank-valid-digest\x00".to_vec();
            assert_eq!(i.len(), 24, "VALID tag length");
            i.extend_from_slice(&ctx_b);
            i.extend_from_slice(&(self.buf.len() as u64).to_le_bytes());
            i.extend_from_slice(&self.buf);
            e4_count(&E4Q_VALID);
            e4_shake(&i, 32)
        } else {
            let mut h = sha3::Sha3_256::default();
            sha3::Digest::update(&mut h, &self.buf);
            sha3::Digest::finalize(h).to_vec()
        }
    }
}
// END FROZEN BLOCK 3

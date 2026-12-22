//! Browser-side V2 Circle STARK prover and relayer request builder (`BrowserPayment`).
//!
//! 1. Reconstructs the width-24 forest and seals fresh X-Wing + symmetric `ASC8` v2
//!    envelopes (`prepare_24`).
//! 2. Reserves `(statement_sha256, master_seed)` in the browser worker's durable OPFS
//!    `nonces.bin` BEFORE every prover attempt (including retries).
//! 3. Runs the pinned V2-PIN-5 prover (`f5w24_prover::prove_f5w24_with_nonce_store`, with
//!    CSPRNG seeding, uniform rejection sampling, private rank guard, and SIMD128).
//! 4. Host-verifies the 65,372-byte proof before returning the binary `POST /submit/async`
//!    payload for `relayer_v2`.
//! 5. After the relayer reports `settled`, `settle()` verifies the deterministic B1
//!    `ASNF24V1` nullifier marker, lane root, and withdrawal destination delta on chain.

use crate::local_payment_v2::{hex, prepare_24, verify_settlement_24, PreparedPayment24};
use crate::rpc_bridge::{reserve_nonce, Bridge24};
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::{
    c1_subtrees_range_24, c2_subtrees_range_24, folded_subtrees_range_24,
    prove_f5w24_with_nonce_store, ProverSessionC1, ProverSessionC2, ProverSessionFolded,
    WorkerScratch24,
};
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalRequest24;
use serde_json::{json, Value};
use std::cell::RefCell;
use wasm_bindgen::prelude::*;

thread_local! {
    static WORKER_SCRATCH: RefCell<Option<WorkerScratch24>> = const { RefCell::new(None) };
}

fn with_worker_scratch<R>(f: impl FnOnce(&mut WorkerScratch24) -> Result<R, JsValue>) -> Result<R, JsValue> {
    WORKER_SCRATCH.with(|cell| {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            *opt = Some(WorkerScratch24::new().map_err(js)?);
        }
        f(opt.as_mut().unwrap())
    })
}

fn parse_salt32(salt: &[u8]) -> Result<[u8; 32], JsValue> {
    salt.try_into().map_err(|_| js("expected 32-byte salt seed"))
}

#[wasm_bindgen]
pub fn c1_subtrees_range(packed: &[u8], salt: &[u8], start_blk: usize, end_blk: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| c1_subtrees_range_24(ws, packed, &salt32, start_blk, end_blk).map_err(js))
}

#[wasm_bindgen]
pub fn c2_subtrees_range(packed: &[u8], salt: &[u8], start_blk: usize, end_blk: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| c2_subtrees_range_24(ws, packed, &salt32, start_blk, end_blk).map_err(js))
}

#[wasm_bindgen]
pub fn folded_subtrees_range(packed: &[u8], salt: &[u8], start_sid: usize, end_sid: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| folded_subtrees_range_24(ws, packed, &salt32, start_sid, end_sid).map_err(js))
}

#[wasm_bindgen]
pub struct PackedJob {
    packed: Vec<u8>,
    salt: Vec<u8>,
}

#[wasm_bindgen]
impl PackedJob {
    pub fn packed(&self) -> Vec<u8> {
        self.packed.clone()
    }

    pub fn salt(&self) -> Vec<u8> {
        self.salt.clone()
    }
}

fn frame_relay_body(prepared: &PreparedPayment24, proof: &[u8]) -> Result<Vec<u8>, JsValue> {
    let req_bytes = prepared.request.encode().map_err(js)?;
    let afterstate_bytes = prepared.statement.transition.candidate_afterstate.encode();
    let carrier_len = u16::try_from(prepared.carrier.len()).map_err(js)?;
    let mut body = Vec::with_capacity(
        8 + req_bytes.len() + afterstate_bytes.len() + proof.len() + 4 + 2 + prepared.carrier.len(),
    );
    body.extend_from_slice(V2_RELAY_MAGIC);
    body.extend_from_slice(&req_bytes);
    body.extend_from_slice(&afterstate_bytes);
    body.extend_from_slice(proof);
    body.extend_from_slice(&prepared.bump_hints);
    body.extend_from_slice(&carrier_len.to_le_bytes());
    body.extend_from_slice(&prepared.carrier);
    Ok(body)
}

/// Multi-worker `SharedArrayBuffer` session wrapper for `BrowserPayment`.
/// Reserves `(stmt_hash, seed)` in durable OPFS `nonces.bin` before every attempt,
/// mirroring `prove_f5w24_with_nonce_store`, and verifies the finished 65,372-byte
/// proof locally before returning the `AS2REL01` body.
#[wasm_bindgen]
pub struct BrowserPaymentSession {
    config: Value,
    prepared: PreparedPayment24,
    stmt_hash: [u8; 32],
    c1: Option<ProverSessionC1>,
    c2: Option<ProverSessionC2>,
    folded: Option<ProverSessionFolded>,
    body: Vec<u8>,
    proof_bytes: usize,
    attempt: u8,
    rpc: Bridge24,
}

#[wasm_bindgen]
impl BrowserPaymentSession {
    #[wasm_bindgen(constructor)]
    pub fn new(config: &str) -> Result<BrowserPaymentSession, JsValue> {
        let config: Value = serde_json::from_str(config).map_err(js)?;
        let mut rpc = Bridge24::new();
        let prepared = prepare_24(&config, &mut rpc).map_err(js)?;
        let pub_bytes = prepared.statement.encode_public_bytes().map_err(js)?;
        let stmt_hash = aspis_prover::host_hashv(&[&pub_bytes]);
        Ok(Self {
            config,
            prepared,
            stmt_hash,
            c1: None,
            c2: None,
            folded: None,
            body: Vec::new(),
            proof_bytes: 0,
            attempt: 0,
            rpc,
        })
    }

    pub fn begin_attempt(&mut self, attempt_idx: u8) -> Result<PackedJob, JsValue> {
        self.c1 = None;
        self.c2 = None;
        self.folded = None;
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|_| js("Entropy"))?;
        if !reserve_nonce(&self.stmt_hash, &seed) {
            return Err(js("Entropy"));
        }
        let (sess, packed, salt) =
            ProverSessionC1::start_attempt(self.prepared.statement.clone(), &self.prepared.trace, &seed)
                .map_err(js)?;
        self.c1 = Some(sess);
        self.attempt = attempt_idx;
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_c1(&mut self, c1_top_leaves: &[u8]) -> Result<PackedJob, JsValue> {
        let sess = self.c1.take().ok_or_else(|| js("no active C1 session"))?;
        let (c2, packed, salt) = sess.finish_c1(c1_top_leaves).map_err(js)?;
        self.c2 = Some(c2);
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_c2(&mut self, c2_top_leaves: &[u8]) -> Result<PackedJob, JsValue> {
        let sess = self.c2.take().ok_or_else(|| js("no active C2 session"))?;
        let (folded, packed, salt) = sess.finish_c2(c2_top_leaves).map_err(js)?;
        self.folded = Some(folded);
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_folded(&mut self, folded_top_leaves: &[u8]) -> Result<usize, JsValue> {
        let sess = self.folded.take().ok_or_else(|| js("no active folded session"))?;
        let (proof, _ranks) = sess.finish_folded(folded_top_leaves).map_err(js)?;
        if proof.len() != PROOF_BYTES {
            return Err(js(format!(
                "unexpected proof length {} != {PROOF_BYTES}",
                proof.len()
            )));
        }
        f5w24_one_tx::verify_unobserved(&self.prepared.statement, &proof, LegacyHashFn(HOST_HASH))
            .map_err(js)?;
        self.body = frame_relay_body(&self.prepared, &proof)?;
        self.proof_bytes = proof.len();
        Ok(self.proof_bytes)
    }

    pub fn body(&self) -> Vec<u8> {
        self.body.clone()
    }

    pub fn proof_len(&self) -> usize {
        self.proof_bytes
    }

    pub fn attempt(&self) -> u8 {
        self.attempt
    }

    pub fn request_hex(&self) -> Result<String, JsValue> {
        Ok(hex(&self.prepared.request.encode().map_err(js)?))
    }

    pub fn settle(&mut self) -> Result<String, JsValue> {
        let settlement =
            verify_settlement_24(&self.config, &self.prepared.request, &mut self.rpc).map_err(js)?;
        Ok(json!({
            "request": self.request_hex()?,
            "settlement": settlement,
            "proof_bytes": self.proof_bytes,
            "attempt": self.attempt,
            "closed": true,
        })
        .to_string())
    }
}

#[cfg(feature = "bench-seed")]
fn parse_seed_hex(seed_hex: &str) -> Result<[u8; 32], JsValue> {
    let raw = crate::local_payment_v2::unhex(seed_hex).map_err(js)?;
    raw.try_into().map_err(|_| js("expected 32-byte hex seed"))
}

/// Test-only fixed-statement fixture (gated behind `bench-seed`) so single-threaded
/// and multi-worker `SharedArrayBuffer` runs share the exact same `delivery_digest`,
/// statement, trace, and seed for byte-identical proof verification in Chrome.
#[cfg(feature = "bench-seed")]
#[wasm_bindgen]
pub struct BenchFixture {
    prepared: PreparedPayment24,
}

#[cfg(feature = "bench-seed")]
#[wasm_bindgen]
impl BenchFixture {
    #[wasm_bindgen(constructor)]
    pub fn new(config: &str) -> Result<BenchFixture, JsValue> {
        let cfg: Value = serde_json::from_str(config).map_err(js)?;
        let mut rpc = Bridge24::new();
        let prepared = prepare_24(&cfg, &mut rpc).map_err(js)?;
        Ok(Self { prepared })
    }

    pub fn prove_single(&self, seed_hex: &str) -> Result<Vec<u8>, JsValue> {
        let seed = parse_seed_hex(seed_hex)?;
        let (proof, _ranks) =
            aspis_r1_cost_probe::f5w24_prover::prove_f5w24_attempt_seeded_test(
                &self.prepared.statement,
                &self.prepared.trace,
                &seed,
            )
            .map_err(js)?;
        f5w24_one_tx::verify_unobserved(&self.prepared.statement, &proof, LegacyHashFn(HOST_HASH))
            .map_err(js)?;
        Ok(proof)
    }

    pub fn start_session(&self, seed_hex: &str) -> Result<BenchSeededSession, JsValue> {
        let seed = parse_seed_hex(seed_hex)?;
        Ok(BenchSeededSession {
            prepared: PreparedPayment24 {
                deployment: self.prepared.deployment.clone(),
                request: self.prepared.request.clone(),
                statement: self.prepared.statement.clone(),
                trace: self.prepared.trace.clone(),
                carrier: self.prepared.carrier.clone(),
                bump_hints: self.prepared.bump_hints,
            },
            seed,
            c1: None,
            c2: None,
            folded: None,
        })
    }
}

/// Test-only fixed-seed single-thread proof helper (gated behind `bench-seed`).
#[cfg(feature = "bench-seed")]
#[wasm_bindgen]
pub fn bench_single_seeded(config: &str, seed_hex: &str) -> Result<Vec<u8>, JsValue> {
    let cfg: Value = serde_json::from_str(config).map_err(js)?;
    let seed = parse_seed_hex(seed_hex)?;
    let mut rpc = Bridge24::new();
    let prepared = prepare_24(&cfg, &mut rpc).map_err(js)?;
    let (proof, _ranks) =
        aspis_r1_cost_probe::f5w24_prover::prove_f5w24_attempt_seeded_test(
            &prepared.statement,
            &prepared.trace,
            &seed,
        )
        .map_err(js)?;
    f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
        .map_err(js)?;
    Ok(proof)
}

/// Test-only fixed-seed split-commitment session (gated behind `bench-seed`).
#[cfg(feature = "bench-seed")]
#[wasm_bindgen]
pub struct BenchSeededSession {
    prepared: PreparedPayment24,
    seed: [u8; 32],
    c1: Option<ProverSessionC1>,
    c2: Option<ProverSessionC2>,
    folded: Option<ProverSessionFolded>,
}

#[cfg(feature = "bench-seed")]
#[wasm_bindgen]
impl BenchSeededSession {
    #[wasm_bindgen(constructor)]
    pub fn new(config: &str, seed_hex: &str) -> Result<BenchSeededSession, JsValue> {
        let cfg: Value = serde_json::from_str(config).map_err(js)?;
        let seed = parse_seed_hex(seed_hex)?;
        let mut rpc = Bridge24::new();
        let prepared = prepare_24(&cfg, &mut rpc).map_err(js)?;
        Ok(Self {
            prepared,
            seed,
            c1: None,
            c2: None,
            folded: None,
        })
    }

    pub fn begin_attempt(&mut self) -> Result<PackedJob, JsValue> {
        let (sess, packed, salt) = ProverSessionC1::start_attempt(
            self.prepared.statement.clone(),
            &self.prepared.trace,
            &self.seed,
        )
        .map_err(js)?;
        self.c1 = Some(sess);
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_c1(&mut self, c1_top_leaves: &[u8]) -> Result<PackedJob, JsValue> {
        let sess = self.c1.take().ok_or_else(|| js("no active C1 session"))?;
        let (c2, packed, salt) = sess.finish_c1(c1_top_leaves).map_err(js)?;
        self.c2 = Some(c2);
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_c2(&mut self, c2_top_leaves: &[u8]) -> Result<PackedJob, JsValue> {
        let sess = self.c2.take().ok_or_else(|| js("no active C2 session"))?;
        let (folded, packed, salt) = sess.finish_c2(c2_top_leaves).map_err(js)?;
        self.folded = Some(folded);
        Ok(PackedJob {
            packed,
            salt: salt.to_vec(),
        })
    }

    pub fn finish_folded(&mut self, folded_top_leaves: &[u8]) -> Result<Vec<u8>, JsValue> {
        let sess = self.folded.take().ok_or_else(|| js("no active folded session"))?;
        let (proof, _ranks) = sess.finish_folded(folded_top_leaves).map_err(js)?;
        f5w24_one_tx::verify_unobserved(&self.prepared.statement, &proof, LegacyHashFn(HOST_HASH))
            .map_err(js)?;
        Ok(proof)
    }
}

/// Binary framing magic for V2 relayer `POST /submit/async` payload.
const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";

fn js(e: impl std::fmt::Debug) -> JsValue {
    JsValue::from_str(&format!("{e:?}"))
}

#[wasm_bindgen]
pub struct BrowserPayment {
    config: Value,
    request: PairForestTerminalRequest24,
    body: Vec<u8>,
    proof_bytes: usize,
    attempt: u8,
    rpc: Bridge24,
}

#[wasm_bindgen]
impl BrowserPayment {
    #[wasm_bindgen(constructor)]
    pub fn new(config: &str) -> Result<BrowserPayment, JsValue> {
        let config: Value = serde_json::from_str(config).map_err(js)?;
        let mut rpc = Bridge24::new();
        let prepared = prepare_24(&config, &mut rpc).map_err(js)?;
        let (proof, _ranks, attempt) = prove_f5w24_with_nonce_store(
            &prepared.statement,
            &prepared.trace,
            Variant::S2,
            |stmt_hash, seed| reserve_nonce(stmt_hash, seed),
        )
        .map_err(js)?;
        if proof.len() != PROOF_BYTES {
            return Err(js(format!(
                "unexpected proof length {} != {PROOF_BYTES}",
                proof.len()
            )));
        }
        // Fail-closed local verification before handing the proof to the relayer.
        f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
            .map_err(js)?;

        let req_bytes = prepared.request.encode().map_err(js)?;
        let afterstate_bytes = prepared.statement.transition.candidate_afterstate.encode();
        let carrier_len = u16::try_from(prepared.carrier.len()).map_err(js)?;

        // Framing: MAGIC(8) || request(429) || afterstate(848) || proof(65372) || hints(4) || carrier_len(2) || carrier
        let mut body = Vec::with_capacity(
            8 + req_bytes.len() + afterstate_bytes.len() + proof.len() + 4 + 2 + prepared.carrier.len(),
        );
        body.extend_from_slice(V2_RELAY_MAGIC);
        body.extend_from_slice(&req_bytes);
        body.extend_from_slice(&afterstate_bytes);
        body.extend_from_slice(&proof);
        body.extend_from_slice(&prepared.bump_hints);
        body.extend_from_slice(&carrier_len.to_le_bytes());
        body.extend_from_slice(&prepared.carrier);

        Ok(Self {
            config,
            request: prepared.request,
            body,
            proof_bytes: proof.len(),
            attempt,
            rpc,
        })
    }

    pub fn body(&self) -> Vec<u8> {
        self.body.clone()
    }

    pub fn proof_len(&self) -> usize {
        self.proof_bytes
    }

    pub fn attempt(&self) -> u8 {
        self.attempt
    }

    pub fn request_hex(&self) -> Result<String, JsValue> {
        Ok(hex(&self.request.encode().map_err(js)?))
    }

    pub fn settle(&mut self) -> Result<String, JsValue> {
        let settlement = verify_settlement_24(&self.config, &self.request, &mut self.rpc).map_err(js)?;
        Ok(json!({
            "request": self.request_hex()?,
            "settlement": settlement,
            "proof_bytes": self.proof_bytes,
            "attempt": self.attempt,
            "closed": true,
        })
        .to_string())
    }
}

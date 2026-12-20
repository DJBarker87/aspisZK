//! Browser-side V2 Circle STARK prover and relayer request builder (`BrowserPayment`).
//!
//! 1. Reconstructs the width-24 forest and seals fresh X-Wing + symmetric `ASC8` v2
//!    envelopes (`prepare_24`).
//! 2. Reserves `(statement_sha256, master_seed)` in the browser worker's durable OPFS
//!    `nonces.bin` BEFORE every prover attempt (including retries).
//! 3. Runs the pinned V2 prover (`f5w24_prover::prove_f5w24_with_nonce_store`, with
//!    CSPRNG seeding, uniform rejection sampling, private rank guard, and SIMD128).
//! 4. Host-verifies the 65,372-byte proof before returning the binary `POST /submit/async`
//!    payload for `relayer_v2`.
//! 5. After the relayer reports `settled`, `settle()` verifies the deterministic B1
//!    `ASNF24V1` nullifier marker, lane root, and withdrawal destination delta on chain.

use crate::local_payment_v2::{hex, prepare_24, verify_settlement_24};
use crate::rpc_bridge::{reserve_nonce, Bridge24};
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_nonce_store;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalRequest24;
use serde_json::{json, Value};
use wasm_bindgen::prelude::*;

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
            HOST_HASH,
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

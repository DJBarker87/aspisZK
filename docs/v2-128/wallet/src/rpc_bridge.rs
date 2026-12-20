//! Synchronous worker RPC and OPFS ledger bridge for Aspis V2 browser wallet.

use crate::local_payment_v2::{hex, ReadRpc24};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_program::pubkey::Pubkey;
use std::str::FromStr;
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(catch, js_name = demoRpcBridge)]
    fn bridge_call(request: &str) -> Result<String, JsValue>;
}

pub struct Bridge24;

impl Bridge24 {
    pub fn new() -> Self {
        Self
    }

    pub fn call(&mut self, q: Value) -> Result<Value, String> {
        let response = bridge_call(&q.to_string()).map_err(|e| format!("bridge error: {e:?}"))?;
        let v: Value = serde_json::from_str(&response).map_err(|e| format!("bridge json: {e}"))?;
        if let Some(err) = v.get("error") {
            return Err(format!("bridge refused: {err}"));
        }
        v.get("ok")
            .cloned()
            .ok_or_else(|| "missing ok in bridge response".to_string())
    }

    pub fn rpc(&mut self, method: &str, params: Value) -> Result<Value, String> {
        self.call(json!({"op": "rpc", "method": method, "params": params}))
    }
}

impl ReadRpc24 for Bridge24 {
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, String> {
        let a = self.rpc(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
        )?;
        decode_owned_value(&a["value"], address, owner)
    }

    fn read_owned_many(
        &mut self,
        addresses: &[Pubkey],
        owner: Pubkey,
    ) -> Vec<Result<Vec<u8>, String>> {
        let keys: Vec<String> = addresses.iter().map(ToString::to_string).collect();
        match self.rpc(
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": "finalized"}]),
        ) {
            Ok(resp) => match resp["value"].as_array() {
                Some(vals) if vals.len() == addresses.len() => addresses
                    .iter()
                    .zip(vals.iter())
                    .map(|(addr, v)| decode_owned_value(v, *addr, owner))
                    .collect(),
                _ => addresses
                    .iter()
                    .map(|_| Err("getMultipleAccounts length mismatch".into()))
                    .collect(),
            },
            Err(e) => addresses.iter().map(|_| Err(e.clone())).collect(),
        }
    }

    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> Result<Vec<(Pubkey, Vec<u8>)>, String> {
        let resp = self.rpc(
            "getProgramAccounts",
            json!([
                program.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "finalized",
                    "filters": [
                        {"dataSize": data_size},
                        {"memcmp": {"offset": memcmp_offset, "bytes": memcmp_b58}}
                    ]
                }
            ]),
        )?;
        let rows = resp
            .as_array()
            .ok_or_else(|| "getProgramAccounts expected array".to_string())?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let pk_s = row["pubkey"].as_str().ok_or("missing pubkey")?;
            let pk = Pubkey::from_str(pk_s).map_err(|_| "bad pubkey")?;
            let data = decode_owned_value(&row["account"], pk, program)?;
            out.push((pk, data));
        }
        Ok(out)
    }

    fn balance(&mut self, address: Pubkey) -> Result<u64, String> {
        self.rpc(
            "getBalance",
            json!([address.to_string(), {"commitment": "finalized"}]),
        )?["value"]
            .as_u64()
            .ok_or_else(|| "missing balance value".to_string())
    }
}

fn decode_owned_value(value: &Value, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, String> {
    if value.is_null() {
        return Err(format!("account {address} not found"));
    }
    if value["owner"].as_str() != Some(&owner.to_string()) {
        return Err(format!(
            "account {address} owner mismatch: got {:?}, expected {owner}",
            value["owner"]
        ));
    }
    let data = STANDARD
        .decode(value["data"][0].as_str().ok_or("missing account data")?)
        .map_err(|e| format!("base64 decode: {e}"))?;
    if data.len() > 1_000_000 {
        return Err("account data exceeds limit".into());
    }
    Ok(data)
}

/// Reserve `(statement_digest, nonce)` in the worker's durable OPFS `nonces.bin` store
/// before any V2 prover attempt consumes that nonce.
pub fn reserve_nonce(statement: &[u8; 32], nonce: &[u8; 32]) -> bool {
    Bridge24::new()
        .call(json!({
            "op": "reserve_nonce",
            "statement": hex(statement),
            "nonce": hex(nonce),
        }))
        .ok()
        == Some(json!(true))
}

#[wasm_bindgen]
pub fn bridge_public(seed: &[u8]) -> Result<String, JsValue> {
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(
        Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&bytes)
                .verifying_key()
                .to_bytes(),
        )
        .to_string(),
    )
}

#[wasm_bindgen]
pub fn bridge_sign(seed: &[u8], message: &[u8]) -> Result<Vec<u8>, JsValue> {
    use ed25519_dalek::Signer;
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(ed25519_dalek::SigningKey::from_bytes(&bytes)
        .sign(message)
        .to_bytes()
        .to_vec())
}

#[wasm_bindgen]
pub fn bridge_verify(public: &str, message: &[u8], signature: &[u8]) -> Result<bool, JsValue> {
    let key = Pubkey::from_str(public).map_err(|_| JsValue::from_str("public key"))?;
    let key = ed25519_dalek::VerifyingKey::from_bytes(&key.to_bytes())
        .map_err(|_| JsValue::from_str("key"))?;
    let sig = ed25519_dalek::Signature::from_slice(signature)
        .map_err(|_| JsValue::from_str("signature"))?;
    Ok(key.verify_strict(message, &sig).is_ok())
}

#[wasm_bindgen]
pub fn bridge_hash(bytes: &[u8]) -> Vec<u8> {
    solana_program::hash::hash(bytes).to_bytes().to_vec()
}

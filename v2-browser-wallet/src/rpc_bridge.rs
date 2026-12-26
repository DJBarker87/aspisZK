//! Synchronous worker RPC and OPFS ledger bridge for Aspis V2 browser wallet.

use crate::local_payment_v2::{destination_amount_from_facts_24, hex, ReadRpc24};
pub use crate::local_payment_v2::{
    bridge_read_owned_24, bridge_reserve_nonce_24, bridge_select_lane_from_8_24,
    decode_owned_response_24, fixed_8_lane_order_24, reserve_nonce_accepted_24,
    validate_multiple_accounts_len_24, validate_owned_account_24, BridgeValidationError24,
    RpcBridgeTransport24, RpcOwnedAccountResponse24, MAX_RPC_ACCOUNT_DATA_BYTES,
};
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
                Some(vals) if validate_multiple_accounts_len_24(addresses.len(), vals.len()).is_ok() => addresses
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

    fn destination_native_balance(&mut self, dest: Pubkey) -> Result<u64, String> {
        let facts = self.call(json!({"op": "account_facts", "address": dest.to_string()}))?;
        destination_amount_from_facts_24(&facts, true, Pubkey::default(), Pubkey::default())
    }

    fn destination_token_amount(
        &mut self,
        dest: Pubkey,
        token_program: Pubkey,
        mint: Pubkey,
    ) -> Result<u64, String> {
        let facts = self.call(json!({"op": "account_facts", "address": dest.to_string()}))?;
        destination_amount_from_facts_24(&facts, false, token_program, mint)
    }
}

fn decode_owned_value(value: &Value, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, String> {
    let is_null = value.is_null();
    let owner_matches = !is_null && value["owner"].as_str() == Some(&owner.to_string());
    if is_null {
        let _ = decode_owned_response_24(RpcOwnedAccountResponse24 {
            is_null: true,
            owner_matches: false,
            data: Vec::new(),
        });
        return Err(format!("account {address} not found"));
    }
    if !owner_matches {
        let _ = decode_owned_response_24(RpcOwnedAccountResponse24 {
            is_null: false,
            owner_matches: false,
            data: Vec::new(),
        });
        return Err(format!(
            "account {address} owner mismatch: got {:?}, expected {owner}",
            value["owner"]
        ));
    }
    let data = STANDARD
        .decode(value["data"][0].as_str().ok_or("missing account data")?)
        .map_err(|e| format!("base64 decode: {e}"))?;
    decode_owned_response_24(RpcOwnedAccountResponse24 {
        is_null: false,
        owner_matches: true,
        data,
    })
    .map_err(|_| "account data exceeds limit".to_string())
}

struct WasmReserveNonceTransport24;

impl RpcBridgeTransport24 for WasmReserveNonceTransport24 {
    fn fetch_owned_account(
        &mut self,
        _slot: usize,
    ) -> Result<RpcOwnedAccountResponse24, BridgeValidationError24> {
        Err(BridgeValidationError24::NotFound)
    }

    fn fetch_lanes_batch(
        &mut self,
        _order: &[u8; 8],
    ) -> Result<Vec<RpcOwnedAccountResponse24>, BridgeValidationError24> {
        Err(BridgeValidationError24::LengthMismatch)
    }

    fn reserve_nonce_call(&mut self, statement: &[u8; 32], nonce: &[u8; 32]) -> Result<bool, ()> {
        match Bridge24::new().call(json!({
            "op": "reserve_nonce",
            "statement": hex(statement),
            "nonce": hex(nonce),
        })) {
            Ok(val) => Ok(val == json!(true)),
            Err(_) => Err(()),
        }
    }
}

/// Reserve `(statement_digest, nonce)` in the worker's durable OPFS `nonces.bin` store
/// before any V2 prover attempt consumes that nonce.
pub fn reserve_nonce(statement: &[u8; 32], nonce: &[u8; 32]) -> bool {
    let mut transport = WasmReserveNonceTransport24;
    bridge_reserve_nonce_24(&mut transport, statement, nonce)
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

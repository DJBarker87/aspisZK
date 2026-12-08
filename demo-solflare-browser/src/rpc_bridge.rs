//! Browser counterpart of examples/devnet_a2/support.rs.
use aspis_wallet::{submission::{Finalized, Rpc}, upload::{RetainBase, SelectedUpload}, Error};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_program::{hash::Hash, instruction::Instruction, message::AddressLookupTableAccount, pubkey::Pubkey};
use std::str::FromStr;
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(catch, js_name = demoRpcBridge)]
    fn bridge_call(request: &str) -> Result<String, JsValue>;
}
fn hex(b: &[u8]) -> String { b.iter().map(|b| format!("{b:02x}")).collect() }
fn unhex(s: &str) -> Vec<u8> { (0..s.len()).step_by(2).filter_map(|i| s.get(i..i+2).and_then(|x| u8::from_str_radix(x, 16).ok())).collect() }
fn ji(i: &Instruction) -> Value { json!({"program":i.program_id.to_string(),"accounts":i.accounts.iter().map(|a|json!([a.pubkey.to_string(),a.is_signer,a.is_writable])).collect::<Vec<_>>(),"data":hex(&i.data)}) }
pub struct Bridge { session_number: u32, session: Option<Pubkey> }
impl Bridge {
    pub fn new() -> Self { Self { session_number: 0, session: None } }
    pub fn with_session(session: Pubkey) -> Self { Self { session_number: 0, session: Some(session) } }
    pub fn call(&mut self, q: Value) -> Result<Value, Error> {
        let response = bridge_call(&q.to_string()).map_err(|_| Error::Failed)?;
        let v: Value = serde_json::from_str(&response).map_err(|_| Error::Failed)?;
        if v.get("error").is_some() { return Err(Error::Failed); }
        v.get("ok").cloned().ok_or(Error::Failed)
    }
    pub fn rpc(&mut self, method: &str, params: Value) -> Result<Value, Error> {
        self.call(json!({"op":"rpc","method":method,"params":params}))
    }
    fn account(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        let a = self.rpc("getAccountInfo", json!([address.to_string(), {"encoding":"base64","commitment":"finalized"}]))?;
        let value = &a["value"];
        if value["owner"].as_str() != Some(&owner.to_string()) { return Err(Error::InvalidBinding); }
        let data = STANDARD.decode(value["data"][0].as_str().ok_or(Error::Failed)?).map_err(|_| Error::Failed)?;
        if data.len() > 1_000_000 { return Err(Error::Failed); }
        Ok(data)
    }
}
fn status(v: &Value) -> Result<Finalized, Error> {
    match v.as_str() {
        Some("Success") => Ok(Finalized::Success),
        Some("Rejected") => Ok(Finalized::Rejected),
        _ => Err(Error::Failed),
    }
}
impl RetainBase for Bridge {
    fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
        self.call(json!({"op":"retain","public":public.to_string(),"secret":hex(secret)}))?;
        Ok(())
    }
}
impl Rpc for Bridge {
    fn approve_payment(&mut self, request: &[u8], allowance: u64, calls: u32) -> Result<(), Error> {
        self.session_number += 1;
        self.call(json!({"op":"approve_session","number":self.session_number,"request":hex(request),"allowance":allowance,"calls":calls}))?;
        Ok(())
    }
    fn fund_authorized(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        self.open(payer, signer, instructions)
    }

    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        let a = self.rpc("getAccountInfo", json!(["txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL", {"encoding":"base64","commitment":"finalized"}]))?;
        let v = &a["value"];
        if v["owner"] != "Feature111111111111111111111111111111111111" {
            return Err(Error::TransactionV1Unsupported);
        }
        let data = STANDARD
            .decode(
                v["data"][0]
                    .as_str()
                    .ok_or(Error::TransactionV1Unsupported)?,
            )
            .map_err(|_| Error::TransactionV1Unsupported)?;
        if data.len() != 9 || data[0] != 1 {
            return Err(Error::TransactionV1Unsupported);
        }
        Ok(())
    }

    fn rent(&mut self, bytes: usize) -> Result<u64, Error> {
        self.rpc("getMinimumBalanceForRentExemption", json!([bytes]))?
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn slot(&mut self) -> Result<u64, Error> {
        self.rpc("getSlot", json!([{"commitment":"confirmed"}]))?
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn recent_slot(&mut self) -> Result<u64, Error> {
        self.rpc("getSlot", json!([{"commitment":"finalized"}]))?
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn wait_until_slot(&mut self, slot: u64) -> Result<(), Error> {
        self.call(json!({"op":"wait","slot":slot}))?;
        Ok(())
    }
    fn retain_plan(&mut self, instructions: &[Instruction]) -> Result<(), Error> {
        self.call(json!({"op":"retain_plan","instructions":instructions.iter().map(ji).collect::<Vec<_>>()}))?;
        Ok(())
    }
    fn approve_funding(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        self.open(payer, signer, instructions)
    }

    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        // One blockhash for the whole batch: every transaction is signed first, then all are
        // submitted without waiting for one another (the proof writes are disjoint).
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?
            .to_bytes();
        // A session fee-payer adds one key/signature to the frozen upload wire.
        // Rechunk only the adapter's contiguous WRITE batch, without changing
        // the pinned wallet WRITE_CHUNK or its proof bytes/offset semantics.
        let mut normalized = batches.to_vec();
        if !batches.is_empty() && batches.iter().all(|b| b.len()==1 && b[0].program_id==signer.program() && b[0].data.starts_with(&[1,32]) && b[0].data.len()>=38) {
            let template=&batches[0][0];
            let start=u32::from_le_bytes(template.data[34..38].try_into().map_err(|_|Error::InvalidBinding)?);
            let mut payload=Vec::new();
            for batch in batches {
                let ix=&batch[0];
                let offset=u32::from_le_bytes(ix.data[34..38].try_into().map_err(|_|Error::InvalidBinding)?);
                if ix.data[..34]!=template.data[..34] || offset as usize != start as usize + payload.len() { return Err(Error::InvalidBinding); }
                payload.extend_from_slice(&ix.data[38..]);
            }
            normalized=payload.chunks(3600).enumerate().map(|(index,chunk)| {
                let mut ix=template.clone();ix.data.truncate(34);
                ix.data.extend_from_slice(&(start+index as u32*3600).to_le_bytes());ix.data.extend_from_slice(chunk);vec![ix]
            }).collect();
        }
        let wires = normalized
            .iter()
            .map(|ixs| {
                if lookup.is_some() { return Err(Error::InvalidBinding); }
                self.session_wire(ixs, signer, hash).map(|w| hex(&w))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let signatures = wires
            .iter()
            .map(|w| wire_signature(w))
            .collect::<Result<Vec<_>, _>>()?;
        let r = self.call(json!({"op":"batch","signatures":signatures,"wires":wires,"negative":false}))?;
        let values = r.as_array().ok_or(Error::Failed)?;
        if values.len() != normalized.len() {
            return Err(Error::Failed);
        }
        let mut results = Vec::new();
        for value in values {
            let result = status(value)?;
            if result != Finalized::Success {
                return Err(Error::Failed);
            }
            results.push(result);
        }
        Ok(vec![Finalized::Success; batches.len()])
    }
    fn read_owned(&mut self, a: Pubkey, o: Pubkey) -> Result<Vec<u8>, Error> {
        self.account(a, o)
    }
    fn balance(&mut self, a: Pubkey) -> Result<u64, Error> {
        self.rpc(
            "getBalance",
            json!([a.to_string(),{"commitment":"finalized"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn fee(&mut self, ixs: &[Instruction], payer: Pubkey) -> Result<u64, Error> {
        // Upload CLOSE drains its base in full: the session, rather than that base, pays fees.
        if self.session.is_some_and(|session| session != payer) { return Ok(0); }
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?;
        let m = aspis_wallet::transaction_v1::message(ixs, payer, hash.to_bytes())?;
        self.rpc(
            "getFeeForMessage",
            json!([STANDARD.encode(m.serialize()),{"commitment":"confirmed"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
}

fn wire_signature(w: &str) -> Result<String, Error> {
    let tx: solana_transaction_v1::versioned::VersionedTransaction =
        wincode::deserialize(&unhex(w)).map_err(|_| Error::TransactionV1Compile)?;
    Ok(tx.signatures[0].to_string())
}
impl Bridge {
    fn session_wire(&mut self, instructions: &[Instruction], signer: &SelectedUpload, hash: [u8;32]) -> Result<Vec<u8>, Error> {
        let payer = self.session.ok_or(Error::InvalidBinding)?;
        let m = aspis_wallet::transaction_v1::message(instructions, payer, hash)?;
        if m.header().num_required_signatures != 2
            || m.static_account_keys()[0].as_ref() != payer.as_ref()
            || m.static_account_keys()[1].as_ref() != signer.base().as_ref() { return Err(Error::InvalidBinding); }
        let bytes = m.serialize();
        let sig = self.call(json!({"op":"sign_session","message":hex(&bytes)}))?;
        let session: [u8;64] = unhex(sig.as_str().ok_or(Error::Failed)?).try_into().map_err(|_|Error::Failed)?;
        aspis_wallet::transaction_v1::wire(m, vec![session, signer.sign(&bytes)])
    }
    fn open(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?
            .to_bytes();
        if Some(payer) != self.session { return Err(Error::InvalidBinding); }
        let wire = self.session_wire(instructions, signer, hash)?;
        let signature = wire_signature(&hex(&wire))?;
        let results = self.call(json!({"op":"batch","wires":[hex(&wire)],"signatures":[signature],"label":"payment-open"}))?;
        status(&results[0])
    }
}

#[wasm_bindgen]
pub fn bridge_public(seed: &[u8]) -> Result<String, JsValue> {
    let bytes: [u8; 32] = seed.try_into().map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(Pubkey::new_from_array(ed25519_dalek::SigningKey::from_bytes(&bytes).verifying_key().to_bytes()).to_string())
}

#[wasm_bindgen]
pub fn bridge_sign(seed: &[u8], message: &[u8]) -> Result<Vec<u8>, JsValue> {
    use ed25519_dalek::Signer;
    let bytes: [u8; 32] = seed.try_into().map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(ed25519_dalek::SigningKey::from_bytes(&bytes).sign(message).to_bytes().to_vec())
}

#[wasm_bindgen]
pub fn bridge_probe() -> Result<String, JsValue> {
    let mut bridge = Bridge::new();
    let rent = bridge.rent(7).map_err(|_| JsValue::from_str("rent failed"))?;
    let confirmed = bridge.slot().map_err(|_| JsValue::from_str("slot failed"))?;
    let finalized = bridge.recent_slot().map_err(|_| JsValue::from_str("recent slot failed"))?;
    Ok(json!({"rent":rent, "confirmed":confirmed, "finalized":finalized}).to_string())
}

#[wasm_bindgen]
pub fn bridge_verify(public: &str, message: &[u8], signature: &[u8]) -> Result<bool, JsValue> {
    let key = Pubkey::from_str(public).map_err(|_|JsValue::from_str("public key"))?;
    let key = ed25519_dalek::VerifyingKey::from_bytes(&key.to_bytes()).map_err(|_|JsValue::from_str("key"))?;
    let sig = ed25519_dalek::Signature::from_slice(signature).map_err(|_|JsValue::from_str("signature"))?;
    Ok(key.verify_strict(message, &sig).is_ok())
}
pub fn reserve_nonce(statement: &[u8;32], nonce: &[u8;32]) -> bool {
    Bridge::new().call(json!({"op":"reserve_nonce","statement":hex(statement),"nonce":hex(nonce)})).ok() == Some(json!(true))
}
#[wasm_bindgen]
pub fn bridge_hash(bytes: &[u8]) -> Vec<u8> {
    solana_program::hash::hash(bytes).to_bytes().to_vec()
}

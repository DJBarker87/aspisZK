//! Deposit and viewing-key scan use the same library entry points as native examples.
use crate::{local_payment::*,rpc_bridge::Bridge};
use aspis_wallet::{
    delivery::Delivery,
    notes,
    pq_notes::{derive_pq_wallet_keys_from_account_seed, AccountSeed},
    submission::Rpc,
    ChangeNoteKey, ViewingSecretKeyV1,
};
use aspis_pool::*;
use aspis_statement::{encode_digest_canonical,pool_v1::*};
use serde_json::{json,Value};
use solana_program::{message::{v0,VersionedMessage},hash::Hash};
use std::str::FromStr;
use wasm_bindgen::prelude::*;
fn js(e:impl std::fmt::Debug)->JsValue {JsValue::from_str(&format!("{e:?}"))}
fn note(n:&notes::Note)->Value {json!({"key":hex(&encode_digest_canonical(n.nullifier_key())),"owner":hex(n.opening().owner_key()),"salt":hex(n.opening().salt()),"value":n.opening().value()})}
#[wasm_bindgen]
pub fn flow_identity()->Result<String,JsValue> {
    let mut seed=[0;32];getrandom::fill(&mut seed).map_err(js)?;
    flow_identity_from_seed(&seed)
}
/// Identity from a wallet-derived 32-byte seed. Preserves legacy v1 fields and adds v2 PQ keys (`change_key`, `xwing_seed`, `xwing_public`, `address`, `fingerprint`).
#[wasm_bindgen]
pub fn flow_identity_from_seed(seed:&[u8])->Result<String,JsValue> {
    let seed:[u8;32]=seed.try_into().map_err(|_|js("seed length"))?;
    let key=notes::identity_key_from_seed(&seed).map_err(js)?;
    let owner=aspis_statement::derive_owner_key(&key);
    let view=notes::viewing_secret_from_seed(&seed);
    let public=ViewingSecretKeyV1::from_bytes(view).map_err(js)?.public_key().map_err(js)?;
    let pq=derive_pq_wallet_keys_from_account_seed(&AccountSeed::from_bytes(seed),0);
    let xwing_pub=pq.xwing_decapsulation_key().public_key();
    Ok(json!({
        "key":hex(&encode_digest_canonical(&key)),
        "owner":hex(&encode_digest_canonical(&owner)),
        "view":hex(&view),
        "view_public":hex(public.as_bytes()),
        "change_key":hex(pq.change_note_key().as_bytes()),
        "xwing_seed":hex(pq.xwing_decapsulation_key().to_seed_bytes()),
        "xwing_public":hex(xwing_pub.as_bytes()),
        "address":pq.address().encode(),
        "fingerprint":pq.address().fingerprint_grouped()
    }).to_string())
}
/// A note owned by the account identity (its nullifier key and owner key), so a rescan from the derived keys recovers it.
/// A zero-valued note cannot be built this way and falls back to a random change record (it holds no funds).
fn self_note(key:&str,owner:&str,value:u32)->Result<Value,JsValue> {
    if value==0 {return Ok(note(&notes::generate_change(0,77).map_err(js)?))}
    let o=notes::generate_recipient(dg(&json!(owner)),value,77).map_err(js)?;
    Ok(json!({"key":key,"owner":hex(o.owner_key()),"salt":hex(o.salt()),"value":o.value()}))
}
#[wasm_bindgen]
pub fn flow_notes(owner:&str,value:u32,pay:u32,fee:u32,self_key:&str,self_owner:&str)->Result<String,JsValue> {
    if pay as u64+fee as u64>value as u64 {return Err(js("payment and fee exceed note value"))}
    let recipient=notes::generate_recipient(dg(&json!(owner)),pay,77).map_err(js)?;
    Ok(json!({"input":self_note(self_key,self_owner,value)?,"recipient":{"owner":hex(recipient.owner_key()),"salt":hex(recipient.salt()),"value":recipient.value()},"change":self_note(self_key,self_owner,value-pay-fee)?}).to_string())
}
#[wasm_bindgen]
pub fn flow_change(value:u32,self_key:&str,self_owner:&str)->Result<String,JsValue> {Ok(self_note(self_key,self_owner,value)?.to_string())}
#[wasm_bindgen]
pub fn flow_deposit(config:&str)->Result<String,JsValue> {
    let v:Value=serde_json::from_str(config).map_err(js)?;let d=deployment(&v);let mut rpc=Bridge::new();
    let connected=p(v["connected"].as_str().ok_or_else(||js("connected account"))?);
    if !aspis_wallet::native::is_native_sol_deployment(&d) {return Err(js("native SOL pool required"))}
    let master=pool_v1_pair_forest_master_address(&d.pool,&d.mint).0;
    let lane=pool_v1_pair_forest_deposit_lane_v1(&cm(&v["input"])).map_err(js)?;
    let address=pool_v1_pair_forest_lane_address(&d.pool,&master,lane).map_err(js)?.0;
    let state=decode_pool_v1_pair_forest_lane_state_v1(&rpc.read_owned(address,d.pool).map_err(js)?,&POOL_V1_PAIR_EMPTY_ROOTS).map_err(js)?;
    let change_key_bytes:[u8;32]=bytes(v["change_key"].as_str().ok_or_else(||js("change_key"))?).try_into().map_err(|_|js("change_key length"))?;
    let change_key=ChangeNoteKey::from_bytes(change_key_bytes);
    let opening=opening(&v["input"]);
    // Native SOL: depositor is the sole signer and fee payer; no wrapping, no token account, no relayer co-sign.
    let ix=aspis_wallet::native::shield_sol_instruction(&d,[5;32],connected,state.tree.next_leaf_index,false,Delivery{opening:&opening,change_key:&change_key}).map_err(js)?;
    let block=rpc.rpc("getLatestBlockhash",json!([{"commitment":"confirmed"}])).map_err(js)?;
    let hash=Hash::from_str(block["value"]["blockhash"].as_str().unwrap()).map_err(js)?;
    let mut ixs=aspis_wallet::submission::terminal_resources(1_400_000).map_err(js)?;
    ixs.push(ix.clone());
    let message=VersionedMessage::V0(v0::Message::try_compile(&connected,&ixs,&[],hash).map_err(js)?);
    Ok(json!({"message":hex(&message.serialize()),"event":hex(&ix.data),"commitment":hex(&encode_digest_canonical(&cm(&v["input"]))),"value":v["input"]["value"],"format":"v0","source":connected.to_string(),"connected":connected.to_string(),"lane":lane,"index":state.tree.next_leaf_index}).to_string())
}

/// Canonical Pool-owned native SOL vault PDA (refused as a withdrawal destination).
#[wasm_bindgen]
pub fn native_vault_address(pool:&str)->Result<String,JsValue> {
    Ok(aspis_wallet::native::native_sol_vault(&p(pool)).to_string())
}

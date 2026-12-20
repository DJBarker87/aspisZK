//! WASM browser identity, note construction, and SOL/SPL `AS2D` deposit builder for Aspis V2.

use crate::envelope_v2::{encrypt_change_note_24, opfs_open_bytes, opfs_seal_bytes, NoteContext24};
use crate::local_payment_v2::{
    cm24, deployment24, dg24, hex, opening24, p, read_all_8_lanes_24, unhex, unhex_fixed,
};
use crate::note_format_v2::{
    construct_change_note_24, construct_deposit_note_24, construct_recipient_note_24,
    derive_identity_key_24, owner_key_from_nullifier_key_24, OwnedNote24, DIGEST24_BYTES,
    NOTE_FORMAT_VERSION,
};
use crate::pq_address_v2::PqAddressV2;
use crate::rpc_bridge::Bridge24;
use aspis_pool::pair_forest_w24::encode_pair_forest_deposit_w24_instruction_with_payload;
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_master_address, pool_v1_root_page_address,
    pool_v1_vault_token_account_address, NATIVE_SOL_ASSET_MINT,
};
use aspis_pq_notes::{
    derive_change_key_from_account_seed, derive_xwing_key_from_account_seed, AccountSeed,
    ChangeNoteKey,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestLaneState24, ROOT_PAGE_24_CAPACITY,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, VersionedMessage},
    pubkey::Pubkey,
};
use std::str::FromStr;
use wasm_bindgen::prelude::*;

const COMPUTE_BUDGET_ID: &str = "ComputeBudget111111111111111111111111111111";

fn js(e: impl std::fmt::Debug) -> JsValue {
    JsValue::from_str(&format!("{e:?}"))
}

fn note_json(n: &OwnedNote24) -> Value {
    // Never include spending `key` (nullifier_key) in serialised note objects (Defect D6).
    json!({
        "owner": hex(n.opening().owner_key_bytes()),
        "salt": hex(n.opening().salt_bytes()),
        "value": n.opening().value(),
        "asset": n.opening().asset_id(),
    })
}

/// Authenticated symmetric encryption for sensitive OPFS cache values (Defect D6).
#[wasm_bindgen]
pub fn opfs_seal(change_key_hex: &str, storage_key: &str, plaintext: &str) -> Result<String, JsValue> {
    let ck_bytes: [u8; 32] = unhex_fixed(change_key_hex).map_err(js)?;
    let ck = ChangeNoteKey::from_bytes(ck_bytes);
    let ct = opfs_seal_bytes(&ck, storage_key, plaintext.as_bytes()).map_err(js)?;
    Ok(hex(&ct))
}

/// Authenticated symmetric decryption for sensitive OPFS cache values (Defect D6).
#[wasm_bindgen]
pub fn opfs_open(change_key_hex: &str, storage_key: &str, ciphertext_hex: &str) -> Result<String, JsValue> {
    let ck_bytes: [u8; 32] = unhex_fixed(change_key_hex).map_err(js)?;
    let ck = ChangeNoteKey::from_bytes(ck_bytes);
    let ct = unhex(ciphertext_hex).map_err(js)?;
    let pt = opfs_open_bytes(&ck, storage_key, &ct).map_err(js)?;
    String::from_utf8(pt).map_err(js)
}

fn compute_budget_limit(units: u32) -> Instruction {
    let mut data = Vec::with_capacity(5);
    data.push(2u8);
    data.extend_from_slice(&units.to_le_bytes());
    Instruction {
        program_id: Pubkey::from_str(COMPUTE_BUDGET_ID).unwrap(),
        accounts: vec![],
        data,
    }
}

#[wasm_bindgen]
pub fn note_format_version() -> String {
    NOTE_FORMAT_VERSION.to_string()
}

#[wasm_bindgen]
pub fn flow_identity() -> Result<String, JsValue> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).map_err(js)?;
    flow_identity_from_seed(&seed)
}

/// Derive width-24 spending/owner keys, X-Wing KEM keypair, symmetric `ChangeNoteKey`,
/// and width-24 PQ payment address (`aspis1...`, version 3) from a 32-byte account seed.
#[wasm_bindgen]
pub fn flow_identity_from_seed(seed: &[u8]) -> Result<String, JsValue> {
    let seed_arr: [u8; 32] = seed.try_into().map_err(|_| js("seed length"))?;
    let nk = derive_identity_key_24(&seed_arr);
    let owner = owner_key_from_nullifier_key_24(&nk);
    let owner_bytes = encode_digest24_canonical(&owner);
    let acct_seed = AccountSeed::from_bytes(seed_arr);
    let change_key = derive_change_key_from_account_seed(&acct_seed);
    let xwing_sk = derive_xwing_key_from_account_seed(&acct_seed);
    let xwing_pub = xwing_sk.public_key();
    let pq_addr = PqAddressV2::new(owner_bytes, xwing_pub).map_err(js)?;
    Ok(json!({
        "key": hex(&encode_digest24_canonical(&nk)),
        "owner": hex(&owner_bytes),
        "view": hex(change_key.as_bytes()),
        "view_public": hex(xwing_pub.as_bytes()),
        "change_key": hex(change_key.as_bytes()),
        "xwing_seed": hex(xwing_sk.to_seed_bytes()),
        "xwing_public": hex(xwing_pub.as_bytes()),
        "address": pq_addr.encode(),
        "fingerprint": pq_addr.fingerprint_grouped(),
        "note_format": NOTE_FORMAT_VERSION,
    })
    .to_string())
}

/// Build fresh input (deposit), recipient, and change notes via the single `note_format_v2` module.
#[wasm_bindgen]
pub fn flow_notes(
    recipient_owner_hex: &str,
    value: u32,
    pay: u32,
    fee: u32,
    self_key_hex: &str,
    _self_owner_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    if u64::from(pay) + u64::from(fee) > u64::from(value) {
        return Err(js("payment and fee exceed note value"));
    }
    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let rec_owner = dg24(&json!(recipient_owner_hex)).map_err(js)?;
    let input = construct_deposit_note_24(&self_nk, value, asset_id).map_err(js)?;
    let recipient = construct_recipient_note_24(&rec_owner, pay, asset_id).map_err(js)?;
    let change = construct_change_note_24(&self_nk, value - pay - fee, asset_id).map_err(js)?;
    Ok(json!({
        "input": note_json(&input),
        "recipient": {
            "owner": hex(recipient.owner_key_bytes()),
            "salt": hex(recipient.salt_bytes()),
            "value": recipient.value(),
            "asset": recipient.asset_id(),
        },
        "change": note_json(&change),
    })
    .to_string())
}

#[wasm_bindgen]
pub fn flow_change(
    value: u32,
    self_key_hex: &str,
    _self_owner_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let change = construct_change_note_24(&self_nk, value, asset_id).map_err(js)?;
    Ok(note_json(&change).to_string())
}

/// Build an unsigned v0 transaction carrying one width-24 `AS2D` deposit instruction
/// (for either a native SOL pool or a legacy SPL token pool) with its `152`-byte
/// symmetric encrypted-note payload for fresh-device rescan recovery.
#[wasm_bindgen]
pub fn flow_deposit(config: &str) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config).map_err(js)?;
    let d = deployment24(&v).map_err(js)?;
    let mut rpc = Bridge24::new();
    let connected = p(v["connected"].as_str().ok_or_else(|| js("connected account"))?).map_err(js)?;
    let master = d.master();
    let opening = opening24(&v["input"], d.asset_id).map_err(js)?;
    let cm = cm24(&v["input"], d.asset_id).map_err(js)?;
    let lane_id = pair_forest_output_lane_24(&cm).map_err(js)?;
    let (lane_pks, mut all_lanes_raw) = read_all_8_lanes_24(&mut rpc, &d, &master).map_err(js)?;
    let lane_pk = lane_pks[usize::from(lane_id)];
    let lane_raw = std::mem::replace(&mut all_lanes_raw[usize::from(lane_id)], Err("moved".into()))
        .map_err(js)?;
    let lane_state = PairForestLaneState24::decode(&lane_raw).map_err(js)?;
    let cur_seq = lane_state.tree.next_leaf_index;
    let next_seq = cur_seq + 1;
    let cur_page_num = cur_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = next_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let is_genesis = cur_seq == 0;
    let is_rollover = next_page_num != cur_page_num;
    let cur_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, cur_page_num).0;
    let next_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, next_page_num).0;

    let change_key_bytes: [u8; 32] =
        unhex_fixed(v["change_key"].as_str().ok_or_else(|| js("change_key"))?).map_err(js)?;
    let change_key = ChangeNoteKey::from_bytes(change_key_bytes);
    let ctx = NoteContext24::new(
        master.to_bytes(),
        d.domain,
        cur_seq * 2,
        opening.commitment_bytes(),
    )
    .map_err(js)?;
    let payload = encrypt_change_note_24(&opening, &ctx, &change_key).map_err(js)?;

    let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
        &opening.owner_key(),
        &opening.salt(),
        opening.value(),
        &payload,
    )
    .map_err(js)?;

    let (vault_pk, _) = d.vault();
    let system_pk = Pubkey::default();
    let fee_payer = if d.is_native_sol() {
        connected
    } else if let Some(sp) = v.get("deposit_sponsor").and_then(Value::as_str) {
        p(sp).map_err(js)?
    } else {
        connected
    };
    let (accounts, source_str) = if d.is_native_sol() {
        let mut accs = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            accs.push(AccountMeta::new_readonly(cur_page_pk, false));
            accs.push(AccountMeta::new(next_page_pk, false));
        } else {
            accs.push(AccountMeta::new(cur_page_pk, false));
        }
        accs.push(AccountMeta::new(connected, true));
        accs.push(AccountMeta::new(vault_pk, false));
        accs.push(AccountMeta::new_readonly(system_pk, false));
        (accs, connected.to_string())
    } else {
        let src_token = p(v["source_token_account"]
            .as_str()
            .or_else(|| v.get("deployment").and_then(|x| x["source_token_account"].as_str()))
            .ok_or_else(|| js("source_token_account required for SPL deposit"))?)
        .map_err(js)?;
        let mut accs = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            accs.push(AccountMeta::new_readonly(cur_page_pk, false));
            accs.push(AccountMeta::new(next_page_pk, false));
        } else {
            accs.push(AccountMeta::new(cur_page_pk, false));
        }
        accs.push(AccountMeta::new_readonly(d.mint, false));
        accs.push(AccountMeta::new(src_token, false));
        accs.push(AccountMeta::new_readonly(connected, true));
        accs.push(AccountMeta::new(vault_pk, false));
        accs.push(AccountMeta::new_readonly(d.token_program, false));
        if is_genesis || is_rollover {
            accs.push(AccountMeta::new(fee_payer, true));
            accs.push(AccountMeta::new_readonly(system_pk, false));
        }
        (accs, src_token.to_string())
    };

    let deposit_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let block = rpc
        .rpc("getLatestBlockhash", json!([{"commitment": "confirmed"}]))
        .map_err(js)?;
    let hash = Hash::from_str(block["value"]["blockhash"].as_str().ok_or_else(|| js("blockhash"))?)
        .map_err(js)?;
    let ixs = vec![compute_budget_limit(1_299_999), deposit_ix.clone()];
    let message =
        VersionedMessage::V0(v0::Message::try_compile(&fee_payer, &ixs, &[], hash).map_err(js)?);
    Ok(json!({
        "message": hex(&message.serialize()),
        "fee_payer": fee_payer.to_string(),
        "event": hex(&deposit_ix.data),
        "commitment": hex(&encode_digest24_canonical(&cm)),
        "value": opening.value(),
        "format": "v0",
        "source": source_str,
        "connected": connected.to_string(),
        "lane": lane_id,
        "index": cur_seq,
    })
    .to_string())
}

#[wasm_bindgen]
pub fn native_vault_address(pool: &str) -> Result<String, JsValue> {
    let pool_pk = p(pool).map_err(js)?;
    let master = pool_v1_pair_forest_master_address(&pool_pk, &NATIVE_SOL_ASSET_MINT).0;
    Ok(pool_v1_native_vault_address(&pool_pk, &master).0.to_string())
}

#[wasm_bindgen]
pub fn spl_vault_address(pool: &str, mint: &str) -> Result<String, JsValue> {
    let pool_pk = p(pool).map_err(js)?;
    let mint_pk = p(mint).map_err(js)?;
    let master = pool_v1_pair_forest_master_address(&pool_pk, &mint_pk).0;
    Ok(pool_v1_vault_token_account_address(&pool_pk, &master).0.to_string())
}

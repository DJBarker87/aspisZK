//! WASM browser identity, Faerie Gold note construction, and SOL/SPL `AS2D` v2 deposit builder for Aspis V2-PIN-5.

use crate::envelope_v2::{encrypt_change_note_24, opfs_open_bytes, opfs_seal_bytes, NoteContext24};
use crate::local_payment_v2::{
    deployment24, dg24, hex, p, read_all_8_lanes_24, unhex, unhex_fixed,
    validate_browser_note_args, validate_deposit_amount_u64,
};
use crate::note_format_v2::{
    compute_note_commitment_24, construct_transfer_outputs_24,
    construct_withdrawal_change_24, derive_deposit_salt_24, derive_identity_key_24,
    owner_key_from_nullifier_key_24, NoteOpening24, OwnedNote24, DIGEST24_BYTES,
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
    PairForestLaneState24, PAIR_CAPACITY_24, ROOT_PAGE_24_CAPACITY,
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

/// Build derived `(recipient, change)` notes for a `V2-PIN-5` private transfer via
/// `derive_output_salts_24(self_nk, input_salt)` (`FAERIE-V2.md` §2.2).
#[wasm_bindgen]
pub fn flow_notes(
    recipient_owner_hex: &str,
    value: u32,
    pay: u32,
    fee: u32,
    self_key_hex: &str,
    input_salt_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, pay, fee, asset_id).map_err(js)?;
    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let input_salt_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let input_salt = decode_digest24_canonical(&input_salt_bytes).map_err(js)?;
    let rec_owner = dg24(&json!(recipient_owner_hex)).map_err(js)?;
    let (recipient, change) = construct_transfer_outputs_24(
        &self_nk,
        &input_salt,
        &rec_owner,
        pay,
        &self_nk,
        value - pay - fee,
        asset_id,
    )
    .map_err(js)?;
    Ok(json!({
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

/// Build the derived change note for a `V2-PIN-5` withdrawal via
/// `derive_output_salts_24(self_nk, input_salt)` (`FAERIE-V2.md` §2.2).
#[wasm_bindgen]
pub fn flow_change(
    value: u32,
    self_key_hex: &str,
    input_salt_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, 0, 0, asset_id).map_err(js)?;
    let self_nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(self_key_hex).map_err(js)?;
    let self_nk = decode_digest24_canonical(&self_nk_bytes).map_err(js)?;
    let input_salt_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let input_salt = decode_digest24_canonical(&input_salt_bytes).map_err(js)?;
    let change =
        construct_withdrawal_change_24(&self_nk, &input_salt, &self_nk, value, asset_id)
            .map_err(js)?;
    Ok(note_json(&change).to_string())
}

/// Build an unsigned v0 transaction carrying one width-24 `AS2D` v2 deposit instruction
/// (`64`-byte header, depositor-chosen `lane_id`, live `expected_leaf_index`, Pool-derived
/// deposit salt; Option B3 accepts every canonical commitment unconditionally with no
/// `cm[9] == 0` refusal or retry) and its `152`-byte symmetric encrypted-note payload.
#[wasm_bindgen]
pub fn flow_deposit(config: &str) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config).map_err(js)?;
    let d = deployment24(&v).map_err(js)?;
    let mut rpc = Bridge24::new();
    let connected = p(v["connected"].as_str().ok_or_else(|| js("connected account"))?).map_err(js)?;
    let master = d.master();
    let owner_hex = v["input"]["owner"]
        .as_str()
        .or_else(|| v.get("owner").and_then(Value::as_str))
        .ok_or_else(|| js("deposit owner required"))?;
    let owner_key = dg24(&json!(owner_hex)).map_err(js)?;
    let raw_amount = v["input"]["value"]
        .as_u64()
        .or_else(|| v.get("amount").and_then(Value::as_u64))
        .ok_or_else(|| js("deposit amount required"))?;
    let amount = validate_deposit_amount_u64(raw_amount).map_err(js)?;

    let (lane_pks, mut all_lanes_raw) = read_all_8_lanes_24(&mut rpc, &d, &master).map_err(js)?;
    let mut lane_order: Vec<usize> = if let Some(lid) = v.get("lane_id").and_then(Value::as_u64) {
        if lid >= 8 {
            return Err(js("lane_id must be in 0..8"));
        }
        vec![lid as usize]
    } else {
        let mut r = [0u8; 1];
        getrandom::fill(&mut r).map_err(js)?;
        let start = (r[0] & 7) as usize;
        (0..8).map(|k| (start + k) & 7).collect()
    };
    let mut chosen = None;
    for lidx in lane_order.drain(..) {
        let raw = std::mem::replace(&mut all_lanes_raw[lidx], Err("moved".into())).map_err(js)?;
        let lane_state = PairForestLaneState24::decode(&raw).map_err(js)?;
        let seq = lane_state.tree.next_leaf_index;
        if seq >= PAIR_CAPACITY_24 {
            continue;
        }
        let salt = derive_deposit_salt_24(lidx as u8, seq).map_err(js)?;
        let cm = compute_note_commitment_24(&owner_key, amount, d.asset_id, &salt);
        chosen = Some((lidx as u8, seq, salt, cm));
        break;
    }
    let (lane_id, cur_seq, salt, cm) =
        chosen.ok_or_else(|| js("no available lane has remaining deposit capacity"))?;
    let opening = NoteOpening24::from_digests(&owner_key, amount, d.asset_id, &salt).map_err(js)?;
    let lane_pk = lane_pks[usize::from(lane_id)];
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
        opening.value(),
        lane_id,
        cur_seq,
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
    let (mut accounts, source_str) = if d.is_native_sol() {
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

    // Automatic Pool deposit-limits detection and pre-check (V2-PIN-9 vs V2-PIN-10-POOL).
    let limits_mode = match v.get("deposit_limits_mode").and_then(Value::as_str) {
        Some(s) => crate::deposit_limits_v2::DepositLimitsMode::parse(s).map_err(js)?,
        None => crate::deposit_limits_v2::DepositLimitsMode::Auto,
    };
    let (limits_det, limits_acct) = crate::deposit_limits_v2::detect_pool_deposit_limits(
        &d.pool,
        &master,
        limits_mode,
        |pk, slice| {
            let mut opts = json!({"encoding": "base64", "commitment": "confirmed"});
            if let Some((off, len)) = slice {
                opts["dataSlice"] = json!({"offset": off, "length": len});
            }
            let resp = rpc.rpc("getAccountInfo", json!([pk.to_string(), opts]))?;
            parse_rpc_account_raw(&resp["value"])
        },
    )
    .map_err(js)?;
    if limits_det.supports_limits {
        let base_units = u64::from(amount).checked_mul(d.unit).ok_or_else(|| js("deposit amount overflow"))?;
        crate::deposit_limits_v2::check_deposit_limits_before_send(
            &d.pool,
            &master,
            limits_acct.as_ref(),
            base_units,
            || read_vault_spendable_bridge(&mut rpc, &d, &vault_pk),
        )
        .map_err(js)?;
        let limits_pk = crate::deposit_limits_v2::pool_v24_deposit_limits_address(&d.pool, &master).0;
        accounts.push(AccountMeta::new_readonly(limits_pk, false));
    }

    let deposit_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let block = rpc
        .rpc("getLatestBlockhash", json!([{"commitment": "confirmed"}]))
        .map_err(js)?;
    let hash_str = block["value"]["blockhash"]
        .as_str()
        .ok_or_else(|| js("blockhash"))?;
    let hash = Hash::from_str(hash_str).map_err(js)?;
    let last_valid_block_height = block["value"]["lastValidBlockHeight"].as_u64();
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
        "blockhash": hash_str,
        "last_valid_block_height": last_valid_block_height,
        "note": {
            "owner": hex(opening.owner_key_bytes()),
            "salt": hex(opening.salt_bytes()),
            "value": opening.value(),
            "asset": opening.asset_id(),
            "commitment": hex(&encode_digest24_canonical(&cm)),
        },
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

#[wasm_bindgen]
pub fn pool_deposit_limits_pda(pool: &str, mint: &str) -> Result<String, JsValue> {
    let pool_pk = p(pool).map_err(js)?;
    let mint_pk = p(mint).map_err(js)?;
    let master = pool_v1_pair_forest_master_address(&pool_pk, &mint_pk).0;
    Ok(crate::deposit_limits_v2::pool_v24_deposit_limits_address(&pool_pk, &master).0.to_string())
}

fn parse_rpc_account_raw(val: &Value) -> Result<Option<crate::deposit_limits_v2::RpcAccountRaw>, String> {
    if val.is_null() {
        return Ok(None);
    }
    let owner = p(val["owner"].as_str().ok_or("account owner")?)?;
    let lamports = val["lamports"].as_u64().unwrap_or(0);
    let data_b64 = val["data"][0].as_str().ok_or("account data base64")?;
    use base64::{engine::general_purpose::STANDARD, Engine};
    let data = STANDARD.decode(data_b64).map_err(|e| format!("base64: {e}"))?;
    Ok(Some(crate::deposit_limits_v2::RpcAccountRaw { owner, data, lamports }))
}

fn read_vault_spendable_bridge(
    rpc: &mut Bridge24,
    d: &crate::local_payment_v2::Deployment24,
    vault_pk: &Pubkey,
) -> Result<u64, String> {
    let vault = rpc.rpc(
        "getAccountInfo",
        json!([vault_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
    )?;
    let vv = &vault["value"];
    if vv.is_null() {
        return Err("pool vault account not found".into());
    }
    if d.is_native_sol() {
        let lamports = vv["lamports"].as_u64().ok_or("vault lamports")?;
        let rent0 = rpc
            .rpc("getMinimumBalanceForRentExemption", json!([0]))?
            .as_u64()
            .ok_or("rent0")?;
        Ok(lamports.saturating_sub(rent0))
    } else {
        use base64::{engine::general_purpose::STANDARD, Engine};
        let b64 = vv["data"][0].as_str().ok_or("vault token data")?;
        let raw = STANDARD.decode(b64).map_err(|e| format!("vault base64: {e}"))?;
        let slice = raw.get(64..72).ok_or("vault token data too short")?;
        Ok(u64::from_le_bytes(slice.try_into().unwrap()))
    }
}

/// Inspect the deployed Pool's deposit-limits capability, current limits, and vault balance.
#[wasm_bindgen]
pub fn flow_pool_deposit_limits(config: &str) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config).map_err(js)?;
    let d = deployment24(&v).map_err(js)?;
    let master = d.master();
    let (vault_pk, _) = d.vault();
    let mut rpc = Bridge24::new();
    let mode = match v.get("deposit_limits_mode").and_then(Value::as_str) {
        Some(s) => crate::deposit_limits_v2::DepositLimitsMode::parse(s).map_err(js)?,
        None => crate::deposit_limits_v2::DepositLimitsMode::Auto,
    };
    let (det, limits_acct) = crate::deposit_limits_v2::detect_pool_deposit_limits(
        &d.pool,
        &master,
        mode,
        |pk, slice| {
            let mut opts = json!({"encoding": "base64", "commitment": "confirmed"});
            if let Some((off, len)) = slice {
                opts["dataSlice"] = json!({"offset": off, "length": len});
            }
            let resp = rpc.rpc("getAccountInfo", json!([pk.to_string(), opts]))?;
            parse_rpc_account_raw(&resp["value"])
        },
    )
    .map_err(js)?;
    let limits_pda = crate::deposit_limits_v2::pool_v24_deposit_limits_address(&d.pool, &master).0;
    let decoded = limits_acct
        .as_ref()
        .filter(|a| a.owner == d.pool && !a.data.is_empty())
        .map(|a| crate::deposit_limits_v2::decode_deposit_limits_account_v1(&a.data))
        .transpose()
        .map_err(js)?;
    let vault_spendable = if det.supports_limits && decoded.is_some() {
        Some(read_vault_spendable_bridge(&mut rpc, &d, &vault_pk).map_err(js)?)
    } else {
        None
    };
    Ok(json!({
        "supports_limits": det.supports_limits,
        "source": det.source,
        "deploy_slot": det.deploy_slot,
        "elf_sha256": det.elf_sha256,
        "limits_pda": limits_pda.to_string(),
        "initialized": decoded.is_some(),
        "paused": decoded.map_or(false, |x| x.paused),
        "max_deposit": decoded.map_or(0, |x| x.max_deposit),
        "max_total": decoded.map_or(0, |x| x.max_total),
        "vault_spendable": vault_spendable,
        "unit": d.unit,
    })
    .to_string())
}

/// Filter pool events to the exact prefix covered by a checkpoint's 8 lane sequences.
#[wasm_bindgen]
pub fn flow_anchor_events(events_json: &str, ckpt_lane_seqs_json: &str) -> Result<String, JsValue> {
    let events: Vec<Value> = serde_json::from_str(events_json).map_err(js)?;
    let seqs_v: Vec<u64> = serde_json::from_str(ckpt_lane_seqs_json).map_err(js)?;
    if seqs_v.len() != 8 {
        return Err(js("ckpt_lane_seqs must have length 8"));
    }
    let seqs: [u64; 8] = seqs_v.try_into().unwrap();
    let out = crate::local_payment_v2::anchor_events_at_24(&events, &seqs).map_err(js)?;
    serde_json::to_string(&out).map_err(js)
}

/// Locate the `(lane, index)` pair position of a note commitment inside the pool event forest.
#[wasm_bindgen]
pub fn flow_note_position(events_json: &str, asset_id: u32, commitment_hex: &str) -> Result<String, JsValue> {
    let events: Vec<Value> = serde_json::from_str(events_json).map_err(js)?;
    let (lane, index) =
        crate::local_payment_v2::note_position_24(&events, asset_id, &json!(commitment_hex))
            .map_err(js)?;
    Ok(json!({"lane": lane, "index": index}).to_string())
}

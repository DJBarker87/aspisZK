//! WebAssembly exports for the R10 key hierarchy (`keys_v2`): seed modes, per-address and
//! per-change keys, the incoming viewing key, uniform coin selection, and note builders that
//! take a separate change key. New functions only; no existing export changes.

use crate::keys_v2::{
    account_master, argon2_stretch, decode_ivk, generate_passphrase,
    master_from_signature_and_password, master_from_signature_and_stretched, master_to_mnemonic,
    mnemonic_to_master, passphrase_acceptable, pick_uniform_sufficient, random_master,
    wordlist_sha256_hex, KeyScheme, KeyTree, OwnerTable, ViewKeys, ARGON2_M_KIB, ARGON2_P,
    ARGON2_T,
};
use crate::local_payment_v2::{dg24, hex, unhex_fixed, validate_browser_note_args};
use crate::note_format_v2::{
    construct_transfer_outputs_24, construct_withdrawal_change_24, DIGEST24_BYTES,
    NOTE_FORMAT_VERSION,
};
use crate::pq_address_v2::PqAddressV2;
use crate::scan_resolve_v2::{nk_for_note_json, Resolver};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical};
use serde_json::{json, Value};
use wasm_bindgen::prelude::*;

fn js(e: impl std::fmt::Debug) -> JsValue {
    JsValue::from_str(&format!("{e:?}"))
}

fn scheme_of(s: &str) -> Result<KeyScheme, JsValue> {
    match s {
        "tree-v1" => Ok(KeyScheme::TreeV1),
        "legacy" => Ok(KeyScheme::Legacy),
        _ => Err(js("unknown key scheme")),
    }
}

fn tree(master_hex: &str, scheme: &str) -> Result<KeyTree, JsValue> {
    let m: [u8; 32] = unhex_fixed(master_hex).map_err(js)?;
    Ok(KeyTree::new(scheme_of(scheme)?, &m))
}

#[wasm_bindgen]
pub fn keys_new_master() -> Result<String, JsValue> {
    Ok(hex(&*random_master().map_err(js)?))
}

#[wasm_bindgen]
pub fn keys_phrase_from_master(master_hex: &str) -> Result<String, JsValue> {
    let m: [u8; 32] = unhex_fixed(master_hex).map_err(js)?;
    Ok(master_to_mnemonic(&m))
}

#[wasm_bindgen]
pub fn keys_master_from_phrase(phrase: &str) -> Result<String, JsValue> {
    Ok(hex(&*mnemonic_to_master(phrase).map_err(js)?))
}

#[wasm_bindgen]
pub fn keys_wordlist_sha256() -> String {
    wordlist_sha256_hex()
}

#[wasm_bindgen]
pub fn keys_passphrase_ok(p: &str) -> bool {
    passphrase_acceptable(p)
}

#[wasm_bindgen]
pub fn keys_generate_passphrase(words: u32) -> Result<String, JsValue> {
    generate_passphrase(words as usize).map_err(js)
}

/// Argon2id parameters of the Solflare + password mode: `[m_kib, t, p]`.
#[wasm_bindgen]
pub fn keys_argon2_params() -> String {
    json!([ARGON2_M_KIB, ARGON2_T, ARGON2_P]).to_string()
}

/// Master for the Solflare + password mode (run in a worker: about one second of Argon2id).
#[wasm_bindgen]
pub fn keys_master_password(sig_hex: &str, password: &str, wallet_pubkey_hex: &str) -> Result<String, JsValue> {
    let sig: [u8; 64] = unhex_fixed(sig_hex).map_err(js)?;
    let pk: [u8; 32] = unhex_fixed(wallet_pubkey_hex).map_err(js)?;
    Ok(hex(&*master_from_signature_and_password(&sig, password, &pk).map_err(js)?))
}

/// Same derivation with explicit Argon2 parameters (timing pages and tests only).
#[wasm_bindgen]
pub fn keys_master_password_params(
    sig_hex: &str,
    password: &str,
    wallet_pubkey_hex: &str,
    m_kib: u32,
    t: u32,
    p: u32,
) -> Result<String, JsValue> {
    let sig: [u8; 64] = unhex_fixed(sig_hex).map_err(js)?;
    let pk: [u8; 32] = unhex_fixed(wallet_pubkey_hex).map_err(js)?;
    let a = argon2_stretch(password, &pk, m_kib, t, p).map_err(js)?;
    Ok(hex(&*master_from_signature_and_stretched(&sig, &a).map_err(js)?))
}

/// Master of account `n` (account 0 is the master itself).
#[wasm_bindgen]
pub fn keys_account_master(master_hex: &str, n: u32) -> Result<String, JsValue> {
    let m: [u8; 32] = unhex_fixed(master_hex).map_err(js)?;
    Ok(hex(&*account_master(&m, n)))
}

fn identity_json(t: &KeyTree, d: u32, master_hex: Option<&str>) -> Result<Value, JsValue> {
    let (xw, ck) = t.viewing_keys();
    let addr = t.address(d).map_err(js)?;
    let mut v = json!({
        "scheme": t.scheme_tag(),
        "index": d,
        "owner": hex(addr.owner_key()),
        "view": hex(ck.as_bytes()),
        "view_public": hex(xw.public_key().as_bytes()),
        "change_key": hex(ck.as_bytes()),
        "xwing_seed": hex(xw.to_seed_bytes()),
        "xwing_public": hex(xw.public_key().as_bytes()),
        "address": addr.encode(),
        "fingerprint": addr.fingerprint_grouped(),
        "note_format": NOTE_FORMAT_VERSION,
        "watch_only": false,
    });
    if let Some(m) = master_hex {
        v["master"] = json!(m);
    }
    if t.scheme() == KeyScheme::Legacy {
        // Pre-key-tree accounts keep the single spending key `key`.
        v["key"] = json!(hex(&encode_digest24_canonical(&t.nk_addr(0).map_err(js)?)));
    }
    Ok(v)
}

/// Identity of receiving address `d` of a spending wallet.
#[wasm_bindgen]
pub fn keys_identity(master_hex: &str, scheme: &str, d: u32) -> Result<String, JsValue> {
    let t = tree(master_hex, scheme)?;
    Ok(identity_json(&t, d, Some(master_hex))?.to_string())
}

/// Identity of receiving address `d` of a watch-only wallet (incoming viewing key).
#[wasm_bindgen]
pub fn keys_identity_watch(ivk: &str, d: u32) -> Result<String, JsValue> {
    let vk: ViewKeys = decode_ivk(ivk).map_err(js)?;
    let addr = vk.address(d as usize).map_err(js)?;
    let xw = vk.xwing_sk();
    Ok(json!({
        "scheme": "watch",
        "index": d,
        "owner": hex(addr.owner_key()),
        "view": hex(&vk.change_key),
        "view_public": hex(xw.public_key().as_bytes()),
        "change_key": hex(&vk.change_key),
        "xwing_seed": hex(&vk.xwing_seed),
        "xwing_public": hex(xw.public_key().as_bytes()),
        "address": addr.encode(),
        "fingerprint": addr.fingerprint_grouped(),
        "note_format": NOTE_FORMAT_VERSION,
        "watch_only": true,
        "ivk": ivk,
        "owners": vk.owners.len(),
    })
    .to_string())
}

#[wasm_bindgen]
pub fn keys_export_ivk(master_hex: &str, scheme: &str, owners: u32) -> Result<String, JsValue> {
    tree(master_hex, scheme)?.export_ivk(owners).map_err(js)
}

/// Full viewing key: incoming viewing key plus the spend-visibility key (key-tree accounts).
#[wasm_bindgen]
pub fn keys_export_fvk(master_hex: &str, scheme: &str, owners: u32) -> Result<String, JsValue> {
    tree(master_hex, scheme)?.export_fvk(owners).map_err(js)
}

/// Spend-visibility key (hex) written into the change envelope of each payment; empty for a
/// pre-tree account, which keeps random change-envelope salts.
#[wasm_bindgen]
pub fn keys_tag_key(master_hex: &str, scheme: &str) -> Result<String, JsValue> {
    let t = tree(master_hex, scheme)?;
    if t.scheme() != KeyScheme::TreeV1 {
        return Ok(String::new());
    }
    Ok(hex(&*t.tag_key()))
}

/// Address number `k` of the issue range, from a viewing key alone (watch-only hosts).
#[wasm_bindgen]
pub fn keys_issue_address(ivk: &str, k: u32) -> Result<String, JsValue> {
    let vk: ViewKeys = decode_ivk(ivk).map_err(js)?;
    let a = vk
        .issue_address(k as usize)
        .map_err(|_| js("issue range exhausted; export a fresh viewing key from the spending wallet"))?;
    Ok(json!({
        "issue_index": k,
        "owner": hex(a.owner_key()),
        "address": a.encode(),
        "fingerprint": a.fingerprint_grouped(),
        "remaining": vk.issue_owners.len() as u32 - k - 1,
    })
    .to_string())
}

/// Pool program, pool account and domain a disclosure package names, from the page config.
#[wasm_bindgen]
pub fn disclosure_context(config_json: &str) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config_json).map_err(js)?;
    let d = crate::local_payment_v2::deployment24(&v).map_err(js)?;
    Ok(json!({
        "pool_program": d.pool.to_string(),
        "pool_account": d.master().to_string(),
        "domain": hex(&d.domain),
    })
    .to_string())
}

/// Disclosure package for one note (see `history_v2`).
#[wasm_bindgen]
pub fn disclosure_build(
    pool_program: &str,
    pool_account: &str,
    domain_hex: &str,
    signature: &str,
    slot: u64,
    role: &str,
    note_json: &str,
    payee_address: &str,
) -> Result<String, JsValue> {
    let n: Value = serde_json::from_str(note_json).map_err(js)?;
    if role == "withdrawal" {
        return Ok(json!({
            "format": crate::history_v2::DISCLOSURE_FORMAT,
            "pool_program": pool_program, "pool_account": pool_account, "domain": domain_hex,
            "signature": signature, "slot": slot, "role": "withdrawal",
        })
        .to_string());
    }
    let op = crate::note_format_v2::NoteOpening24::new(
        unhex_fixed(n["owner"].as_str().ok_or_else(|| js("owner"))?).map_err(js)?,
        n["value"].as_u64().ok_or_else(|| js("value"))? as u32,
        n["asset"].as_u64().ok_or_else(|| js("asset"))? as u32,
        unhex_fixed(n["salt"].as_str().ok_or_else(|| js("salt"))?).map_err(js)?,
    )
    .map_err(js)?;
    let addr = (!payee_address.is_empty()).then_some(payee_address);
    Ok(crate::history_v2::disclosure_package(
        pool_program, pool_account, domain_hex, signature, slot, role, &op, addr,
    )
    .to_string())
}

/// Verify a disclosure package against the finalized transaction JSON.
#[wasm_bindgen]
pub fn disclosure_verify(pkg_json: &str, tx_json: &str, expect_pool: &str) -> Result<String, JsValue> {
    let pkg: Value = serde_json::from_str(pkg_json).map_err(js)?;
    let tx: Value = serde_json::from_str(tx_json).map_err(js)?;
    let v = crate::history_v2::verify_disclosure(&pkg, &tx, (!expect_pool.is_empty()).then_some(expect_pool))
        .map_err(js)?;
    let mut out = json!({
        "verified": true, "kind": v.kind, "signature": v.signature, "slot": v.slot,
        "value": v.value, "asset": v.asset, "owner": v.owner.map(|o| hex(&o)),
        "pool_program": pkg["pool_program"], "pool_account": pkg["pool_account"],
    });
    if let (Some(a), Some(owner)) = (pkg["payee_address"].as_str(), v.owner) {
        out["payee_address_matches_owner"] =
            json!(PqAddressV2::decode(a).map(|p| *p.owner_key() == owner).unwrap_or(false));
    }
    Ok(out.to_string())
}

/// Spending key (hex) of a scanned note, re-derived from the master; `high_water` is the
/// scan's highest matched address index.
#[wasm_bindgen]
pub fn keys_note_nk(master_hex: &str, scheme: &str, note_json: &str, high_water: u32) -> Result<String, JsValue> {
    let t = tree(master_hex, scheme)?;
    let note: Value = serde_json::from_str(note_json).map_err(js)?;
    let nk = nk_for_note_json(&Resolver::Tree(&t), &note, high_water).map_err(js)?;
    Ok(hex(&encode_digest24_canonical(&nk)))
}

/// Change spending key for a spend of `(input_nk, input_salt)`.
#[wasm_bindgen]
pub fn keys_change_nk(master_hex: &str, scheme: &str, input_nk_hex: &str, input_salt_hex: &str) -> Result<String, JsValue> {
    let t = tree(master_hex, scheme)?;
    let nkb: [u8; DIGEST24_BYTES] = unhex_fixed(input_nk_hex).map_err(js)?;
    let sb: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let nk = decode_digest24_canonical(&nkb).map_err(js)?;
    let salt = decode_digest24_canonical(&sb).map_err(js)?;
    Ok(hex(&encode_digest24_canonical(&t.change_nk_for_spend(&nk, &salt).0)))
}

/// Uniform index among `values >= need`, from the CSPRNG only; -1 if none is sufficient.
#[wasm_bindgen]
pub fn keys_pick_uniform(values_json: &str, need: u32) -> Result<i32, JsValue> {
    let vals: Vec<u32> = serde_json::from_str(values_json).map_err(js)?;
    Ok(pick_uniform_sufficient(&vals, need).map(|i| i as i32).unwrap_or(-1))
}

/// Owner keys of receiving addresses `0..n` of a spending wallet (public values).
#[wasm_bindgen]
pub fn keys_owner_table(master_hex: &str, scheme: &str, n: u32) -> Result<String, JsValue> {
    let t = tree(master_hex, scheme)?;
    let tab: OwnerTable = t.owner_table(n);
    Ok(json!(tab.owners.iter().map(|o| hex(o)).collect::<Vec<_>>()).to_string())
}

/// `flow_notes` with a separate change spending key (per-change keys).
#[wasm_bindgen]
pub fn flow_notes_keyed(
    recipient_owner_hex: &str,
    value: u32,
    pay: u32,
    fee: u32,
    input_key_hex: &str,
    input_salt_hex: &str,
    change_key_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, pay, fee, asset_id).map_err(js)?;
    let nk_in = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_key_hex).map_err(js)?).map_err(js)?;
    let nk_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_key_hex).map_err(js)?).map_err(js)?;
    let salt = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_salt_hex).map_err(js)?).map_err(js)?;
    let rec_owner = dg24(&json!(recipient_owner_hex)).map_err(js)?;
    let (recipient, change) =
        construct_transfer_outputs_24(&nk_in, &salt, &rec_owner, pay, &nk_chg, value - pay - fee, asset_id)
            .map_err(js)?;
    Ok(json!({
        "recipient": {
            "owner": hex(recipient.owner_key_bytes()),
            "salt": hex(recipient.salt_bytes()),
            "value": recipient.value(),
            "asset": recipient.asset_id(),
        },
        "change": {
            "owner": hex(change.opening().owner_key_bytes()),
            "salt": hex(change.opening().salt_bytes()),
            "value": change.opening().value(),
            "asset": change.opening().asset_id(),
        },
    })
    .to_string())
}

/// `flow_change` with a separate change spending key.
#[wasm_bindgen]
pub fn flow_change_keyed(
    value: u32,
    input_key_hex: &str,
    input_salt_hex: &str,
    change_key_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, 0, 0, asset_id).map_err(js)?;
    let nk_in = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_key_hex).map_err(js)?).map_err(js)?;
    let nk_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_key_hex).map_err(js)?).map_err(js)?;
    let salt = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_salt_hex).map_err(js)?).map_err(js)?;
    let change = construct_withdrawal_change_24(&nk_in, &salt, &nk_chg, value, asset_id).map_err(js)?;
    Ok(json!({
        "owner": hex(change.opening().owner_key_bytes()),
        "salt": hex(change.opening().salt_bytes()),
        "value": change.opening().value(),
        "asset": change.opening().asset_id(),
    })
    .to_string())
}

#[allow(dead_code)]
fn _address_type_check(a: &PqAddressV2) -> usize {
    a.owner_key().len()
}

// ===========================================================================
// V2-PIN-8 Split Nullifier Key WASM Exports (browser_keys_v2.rs)
// ===========================================================================

fn decode_scope(pool_b58: &str, domain_hex: &str) -> Result<([u8; 32], [u8; 32]), JsValue> {
    let pool_pk = std::str::FromStr::from_str(pool_b58)
        .map(|p: solana_program::pubkey::Pubkey| p.to_bytes())
        .map_err(js)?;
    let domain: [u8; 32] = unhex_fixed(domain_hex).map_err(js)?;
    Ok((pool_pk, domain))
}

fn split_tree(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
) -> Result<crate::keys_v2::SplitKeyTree, JsValue> {
    let m: [u8; 32] = unhex_fixed(master_hex).map_err(js)?;
    let (pool, domain) = decode_scope(pool_b58, domain_hex)?;
    Ok(crate::keys_v2::SplitKeyTree::new(&m, pool, domain))
}

/// Identity of deposit address `d` of a V2-PIN-8 split-key spending wallet.
#[wasm_bindgen]
pub fn keys_identity_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
    d: u32,
) -> Result<String, JsValue> {
    let t = split_tree(master_hex, pool_b58, domain_hex)?;
    let (xw, ck) = t.viewing_keys();
    let addr = t.address_deposit(d).map_err(js)?;
    let ak_hex = hex(&encode_digest24_canonical(&t.auth_key()));
    Ok(json!({
        "scheme": "split-v1",
        "index": d,
        "pool_account": pool_b58,
        "domain": domain_hex,
        "ak": ak_hex,
        "owner": hex(addr.owner_key()),
        "view": hex(ck.as_bytes()),
        "view_public": hex(xw.public_key().as_bytes()),
        "change_key": hex(ck.as_bytes()),
        "xwing_seed": hex(xw.to_seed_bytes()),
        "xwing_public": hex(xw.public_key().as_bytes()),
        "address": addr.encode(),
        "fingerprint": addr.fingerprint_grouped(),
        "note_format": NOTE_FORMAT_VERSION,
        "watch_only": false,
        "master": master_hex,
    })
    .to_string())
}

/// Identity of deposit address `d` of a V2-PIN-8 watch-only wallet (`aspisfvk2:` or `aspisivk2:`).
#[wasm_bindgen]
pub fn keys_identity_watch_split(
    vk_str: &str,
    pool_b58: &str,
    domain_hex: &str,
    d: u32,
) -> Result<String, JsValue> {
    let (pool, domain) = decode_scope(pool_b58, domain_hex)?;
    let vk = crate::keys_v2::decode_split_vk(vk_str).map_err(js)?;
    if *vk.pool() != pool || *vk.domain() != domain {
        return Err(js("viewing key pool/domain scope mismatch"));
    }
    let addr = vk.address_deposit(d).map_err(js)?;
    let xw = vk.xwing_sk();
    let seal = vk.local_seal_key();
    let watch_kind = if vk.is_full() { "fvk" } else { "ivk" };
    Ok(json!({
        "scheme": "split-watch",
        "watch_kind": watch_kind,
        "index": d,
        "pool_account": pool_b58,
        "domain": domain_hex,
        "owner": hex(addr.owner_key()),
        "view": hex(seal.as_bytes()),
        "view_public": hex(xw.public_key().as_bytes()),
        "change_key": hex(seal.as_bytes()),
        "xwing_seed": hex(xw.to_seed_bytes()),
        "xwing_public": hex(xw.public_key().as_bytes()),
        "address": addr.encode(),
        "fingerprint": addr.fingerprint_grouped(),
        "note_format": NOTE_FORMAT_VERSION,
        "watch_only": true,
        "ivk": vk_str,
        "vk": vk_str,
    })
    .to_string())
}

/// Export V2-PIN-8 full viewing key (`aspisfvk2:...`). Never contains `account`, `prk`, or `sk`.
#[wasm_bindgen]
pub fn keys_export_fvk_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
) -> Result<String, JsValue> {
    split_tree(master_hex, pool_b58, domain_hex)?.export_fvk().map_err(js)
}

/// Export V2-PIN-8 incoming viewing key (`aspisivk2:...`). Contains only `xwing_seed` and bounded owner tables.
#[wasm_bindgen]
pub fn keys_export_ivk_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
    owners: u32,
    issue: u32,
) -> Result<String, JsValue> {
    split_tree(master_hex, pool_b58, domain_hex)?
        .export_ivk(owners, issue)
        .map_err(js)
}

/// Issue address `k` from a V2-PIN-8 viewing key (`aspisfvk2:` unlimited up to 2^20; `aspisivk2:` bounded table).
#[wasm_bindgen]
pub fn keys_issue_address_split(
    vk_str: &str,
    pool_b58: &str,
    domain_hex: &str,
    k: u32,
) -> Result<String, JsValue> {
    let (pool, domain) = decode_scope(pool_b58, domain_hex)?;
    let vk = crate::keys_v2::decode_split_vk(vk_str).map_err(js)?;
    if *vk.pool() != pool || *vk.domain() != domain {
        return Err(js("viewing key pool/domain scope mismatch"));
    }
    let a = vk.address_issue(k).map_err(|_| {
        js("issue range exhausted; export a fresh viewing key from the spending wallet")
    })?;
    let remaining = match &vk {
        crate::keys_v2::SplitViewKeys::Full(_) => crate::keys_v2::MAX_ADDRESS_INDEX - k - 1,
        crate::keys_v2::SplitViewKeys::Incoming(i) => (i.issue_owners.len() as u32) - k - 1,
    };
    Ok(json!({
        "issue_index": k,
        "owner": hex(a.owner_key()),
        "address": a.encode(),
        "fingerprint": a.fingerprint_grouped(),
        "remaining": remaining,
    })
    .to_string())
}

/// Authentication secret `sk = D(E(prk, ":auth"))` for witness construction (never persisted).
#[wasm_bindgen]
pub fn keys_auth_secret_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
) -> Result<String, JsValue> {
    let t = split_tree(master_hex, pool_b58, domain_hex)?;
    Ok(hex(&encode_digest24_canonical(&t.auth_secret())))
}

/// Resolve `nk` of a scanned note under a V2-PIN-8 split-key tree.
#[wasm_bindgen]
pub fn keys_note_nk_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
    note_json: &str,
    high_water: u32,
) -> Result<String, JsValue> {
    let t = split_tree(master_hex, pool_b58, domain_hex)?;
    let note: Value = serde_json::from_str(note_json).map_err(js)?;
    let nk = nk_for_note_json(&Resolver::SplitTree(&t), &note, high_water).map_err(js)?;
    Ok(hex(&encode_digest24_canonical(&nk)))
}

/// Change `(nk, owner, salt)` for spending `(input_nk, input_salt)` under a V2-PIN-8 split-key tree.
#[wasm_bindgen]
pub fn keys_change_nk_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
    input_nk_hex: &str,
    input_salt_hex: &str,
) -> Result<String, JsValue> {
    let t = split_tree(master_hex, pool_b58, domain_hex)?;
    let nkb: [u8; DIGEST24_BYTES] = unhex_fixed(input_nk_hex).map_err(js)?;
    let sb: [u8; DIGEST24_BYTES] = unhex_fixed(input_salt_hex).map_err(js)?;
    let nk = decode_digest24_canonical(&nkb).map_err(js)?;
    let salt = decode_digest24_canonical(&sb).map_err(js)?;
    let (chg_nk, chg_salt) = t.change_nk_for_spend(&nk, &salt);
    let chg_owner = t.owner_change(&chg_salt);
    Ok(json!({
        "nk": hex(&encode_digest24_canonical(&chg_nk)),
        "owner": hex(&chg_owner),
        "salt": hex(&encode_digest24_canonical(&chg_salt)),
    })
    .to_string())
}

/// Deposit owner table `0..n` for a V2-PIN-8 split-key tree.
#[wasm_bindgen]
pub fn keys_owner_table_split(
    master_hex: &str,
    pool_b58: &str,
    domain_hex: &str,
    n: u32,
) -> Result<String, JsValue> {
    let t = split_tree(master_hex, pool_b58, domain_hex)?;
    let tab = t.owner_table(n);
    Ok(json!(tab.owners.iter().map(|o| hex(o)).collect::<Vec<_>>()).to_string())
}

/// Build `(recipient, change)` transfer outputs under V2-PIN-8 split owner derivation.
#[wasm_bindgen]
pub fn flow_notes_split(
    recipient_owner_hex: &str,
    value: u32,
    pay: u32,
    fee: u32,
    input_key_hex: &str,
    input_salt_hex: &str,
    change_ak_hex: &str,
    change_key_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, pay, fee, asset_id).map_err(js)?;
    let nk_in = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_key_hex).map_err(js)?).map_err(js)?;
    let ak_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_ak_hex).map_err(js)?).map_err(js)?;
    let nk_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_key_hex).map_err(js)?).map_err(js)?;
    let salt = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_salt_hex).map_err(js)?).map_err(js)?;
    let rec_owner = dg24(&json!(recipient_owner_hex)).map_err(js)?;
    let (recipient, change) = crate::note_format_v2::construct_transfer_outputs_split_24(
        &nk_in,
        &salt,
        &rec_owner,
        pay,
        &ak_chg,
        &nk_chg,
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
        "change": {
            "owner": hex(change.opening().owner_key_bytes()),
            "salt": hex(change.opening().salt_bytes()),
            "value": change.opening().value(),
            "asset": change.opening().asset_id(),
        },
    })
    .to_string())
}

/// Build withdrawal change output under V2-PIN-8 split owner derivation.
#[wasm_bindgen]
pub fn flow_change_split(
    value: u32,
    input_key_hex: &str,
    input_salt_hex: &str,
    change_ak_hex: &str,
    change_key_hex: &str,
    asset_id: u32,
) -> Result<String, JsValue> {
    validate_browser_note_args(value, 0, 0, asset_id).map_err(js)?;
    let nk_in = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_key_hex).map_err(js)?).map_err(js)?;
    let ak_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_ak_hex).map_err(js)?).map_err(js)?;
    let nk_chg = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(change_key_hex).map_err(js)?).map_err(js)?;
    let salt = decode_digest24_canonical(&unhex_fixed::<DIGEST24_BYTES>(input_salt_hex).map_err(js)?).map_err(js)?;
    let change = crate::note_format_v2::construct_withdrawal_change_split_24(
        &nk_in,
        &salt,
        &ak_chg,
        &nk_chg,
        value,
        asset_id,
    )
    .map_err(js)?;
    Ok(json!({
        "owner": hex(change.opening().owner_key_bytes()),
        "salt": hex(change.opening().salt_bytes()),
        "value": change.opening().value(),
        "asset": change.opening().asset_id(),
    })
    .to_string())
}

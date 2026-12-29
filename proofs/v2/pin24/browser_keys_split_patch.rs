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

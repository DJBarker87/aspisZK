//! Worker-only width-24 balance calculation over the complete finalized V2 Pool history.
//!
//! Authenticates all 8 `ASPF24L1` v3 lane accounts (`928` B), all `ASNF24V1` deterministic B1
//! nullifier markers (`48` B, checking exact `create_with_seed` address against `master`),
//! scans every finalized `AS2D` v2 and `[ASC8, ASQ2]` transaction since `AS2I` creation,
//! reconstructs Pool-derived deposit salts from `(lane_id, leaf_index)`,
//! decrypts self-deposits, symmetric change envelopes, and X-Wing recipient envelopes,
//! skips and records malformed/mismatched payloads without aborting (Defect D2),
//! verifies all 8 lane roots and leaf counts match the snapshot (failing closed on any
//! missing/pruned/reordered history), and retains Q6 A duplicate-nullifier dedup.

use crate::balance_summary_v2::summarize_balance_24_with_skipped;
use crate::history_v2::{outgoing_history, spent_inputs, Candidate, SpendEvent};
use crate::keys_v2::{decode_ivk, decode_split_vk, KeyScheme, KeyTree, SplitKeyTree, FVK2_PREFIX, IVK2_PREFIX};
use crate::scan_resolve_v2::{resolve_decoded, Decoded24, Resolver};
use crate::envelope_v2::{
    decode_carrier_24, scan_note_24_resilient, NoteContext24, ScanPayloadOutcome24,
    CHANGE_ENVELOPE_24_BYTES,
};
use crate::local_payment_v2::{deployment24, forest24, hex, root_and_path_24, unhex_fixed};
use crate::note_format_v2::{
    compute_note_commitment_24, derive_deposit_salt_24, derive_note_nullifier_24,
    note_matches_spending_key_24, DIGEST24_BYTES,
};
use crate::received_v2::ReceivedNoteEntry24;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
    NULLIFIER_MARKER_24_BYTES, NULLIFIER_MARKER_24_MAGIC, POOL_V24_DEPOSIT_HEADER_BYTES,
    POOL_V24_DEPOSIT_MAGIC, W24_BUMP_HINTS_BYTES,
};
use aspis_pool::pool_v1_pair_forest_lane_address;
use aspis_pq_notes::{ChangeNoteKey, XWingDecapsulationKey};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestLaneState24, PairForestTerminalRequest24,
    PaymentPublic24, LANE_ACCOUNT_24_BYTES, MAGIC_REQUEST_24, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use wasm_bindgen::prelude::*;

const NOOP_PROGRAM: &str = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV";

fn err(e: impl std::fmt::Debug) -> JsValue {
    JsValue::from_str(&format!("{e:?}"))
}

fn un58(s: &str) -> Result<Vec<u8>, JsValue> {
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits = vec![0u32];
    for b in s.bytes() {
        let mut carry = alphabet
            .iter()
            .position(|x| *x == b)
            .ok_or_else(|| err("base58"))? as u32;
        for d in &mut digits {
            carry += *d * 58;
            *d = carry % 256;
            carry /= 256;
        }
        while carry > 0 {
            digits.push(carry % 256);
            carry /= 256;
        }
    }
    while digits.last() == Some(&0) {
        digits.pop();
    }
    let mut out = vec![0u8; s.bytes().take_while(|b| *b == b'1').count()];
    out.extend(digits.into_iter().rev().map(|x| x as u8));
    Ok(out)
}

/// Legacy entry point: one identity plus explicit spending keys (pre key-tree accounts).
#[wasm_bindgen]
pub fn flow_balance(
    config: &str,
    identity: &str,
    spending: &str,
    transactions: &str,
    accounts_snapshot: &str,
) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config).map_err(err)?;
    let identity: Value = serde_json::from_str(identity).map_err(err)?;
    let spending: Vec<Value> = serde_json::from_str(spending).map_err(err)?;
    let txs: Vec<Value> = serde_json::from_str(transactions).map_err(err)?;
    let snapshot_rows: Vec<Value> = serde_json::from_str(accounts_snapshot).map_err(err)?;

    let xwing_sk = identity
        .get("xwing_seed")
        .and_then(Value::as_str)
        .map(|s| -> Result<XWingDecapsulationKey, JsValue> {
            let seed: [u8; 32] = unhex_fixed(s).map_err(err)?;
            Ok(XWingDecapsulationKey::from_seed(seed))
        })
        .transpose()?;
    let change_key = identity
        .get("change_key")
        .and_then(Value::as_str)
        .map(|s| -> Result<ChangeNoteKey, JsValue> {
            let ck: [u8; 32] = unhex_fixed(s).map_err(err)?;
            Ok(ChangeNoteKey::from_bytes(ck))
        })
        .transpose()?;
    let mut nks: Vec<Digest24> = Vec::new();
    for key_obj in std::iter::once(&identity).chain(spending.iter()) {
        let Some(khex) = key_obj.get("key").and_then(Value::as_str) else {
            continue;
        };
        let Ok(secret): Result<[u8; DIGEST24_BYTES], _> = unhex_fixed(khex) else {
            continue;
        };
        nks.push(decode_digest24_canonical(&secret).map_err(err)?);
    }
    let out = balance_inner(&v, xwing_sk, change_key, Resolver::Fixed(nks), 0, txs, snapshot_rows)?;
    Ok(out.summary.to_string())
}

/// Key-tree entry point. `keys` is `{"scheme":"tree-v1"|"legacy","master":hex}` (spending
/// wallet) or `{"ivk":"aspisivk1:..."}` (watch-only), with `high_water` (the highest receiving
/// address index matched by earlier scans) and `unresolved` (decrypted openings kept from
/// earlier scans). The result is the usual summary plus a `scan` object: `high_water`,
/// `unresolved` for the next scan, and the eight public lane counts.
#[wasm_bindgen]
pub fn flow_balance_tree(
    config: &str,
    keys: &str,
    transactions: &str,
    accounts_snapshot: &str,
) -> Result<String, JsValue> {
    let v: Value = serde_json::from_str(config).map_err(err)?;
    let k: Value = serde_json::from_str(keys).map_err(err)?;
    let txs: Vec<Value> = serde_json::from_str(transactions).map_err(err)?;
    let snapshot_rows: Vec<Value> = serde_json::from_str(accounts_snapshot).map_err(err)?;
    let high_water = k["high_water"].as_u64().unwrap_or(0) as u32;
    let carried: Vec<Value> = k["unresolved"].as_array().cloned().unwrap_or_default();
    // Payee addresses (aspis1...) the wallet can test against recipient commitments, and its own
    // record of whom it paid, keyed by the spent note's commitment.
    let mut cands: Vec<Candidate> = Vec::new();
    for c in k["payees"].as_array().into_iter().flatten() {
        if let Some(a) = c["address"].as_str() {
            let pq = crate::pq_address_v2::PqAddressV2::decode(a).map_err(err)?;
            cands.push(Candidate {
                label: c["label"].as_str().unwrap_or(a).to_string(),
                owner: *pq.owner_key(),
            });
        }
    }
    let mut sent: BTreeMap<String, String> = BTreeMap::new();
    if let Some(m) = k["sent"].as_object() {
        for (cm, to) in m {
            if let Some(t) = to.as_str() {
                sent.insert(cm.clone(), t.to_string());
            }
        }
    }
    for to in sent.values() {
        if let Ok(pq) = crate::pq_address_v2::PqAddressV2::decode(to) {
            cands.push(Candidate { label: to.clone(), owner: *pq.owner_key() });
        }
    }
    let mut out = if let Some(vk_str) = k["vk"].as_str().or_else(|| {
        k["ivk"].as_str().filter(|s| s.starts_with(FVK2_PREFIX) || s.starts_with(IVK2_PREFIX))
    }) {
        let dep = deployment24(&v).map_err(err)?;
        let vk = decode_split_vk(vk_str).map_err(err)?;
        if *vk.pool() != dep.master().to_bytes() || *vk.domain() != dep.domain {
            return Err(err("viewing key pool/domain scope mismatch"));
        }
        balance_inner_with(
            &v, Some(vk.xwing_sk()), vk.onchain_change_key(), Resolver::SplitWatch(&vk),
            high_water, &carried, &cands, &sent, txs, snapshot_rows,
        )?
    } else if let Some(ivk) = k["ivk"].as_str() {
        let vk = decode_ivk(ivk).map_err(err)?;
        balance_inner_with(
            &v, Some(vk.xwing_sk()), Some(vk.change_note_key()), Resolver::Watch(&vk),
            high_water, &carried, &cands, &sent, txs, snapshot_rows,
        )?
    } else if k["scheme"].as_str() == Some("split-v1") {
        let dep = deployment24(&v).map_err(err)?;
        let master: [u8; 32] = unhex_fixed(k["master"].as_str().ok_or_else(|| err("master"))?).map_err(err)?;
        let tree = SplitKeyTree::new(&master, dep.master().to_bytes(), dep.domain);
        let (xw, ck) = tree.viewing_keys();
        balance_inner_with(
            &v, Some(xw), Some(ck), Resolver::SplitTree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,
        )?
    } else {
        let scheme = match k["scheme"].as_str() {
            Some("legacy") => KeyScheme::Legacy,
            Some("tree-v1") => KeyScheme::TreeV1,
            _ => return Err(err("scheme")),
        };
        let master: [u8; 32] = unhex_fixed(k["master"].as_str().ok_or_else(|| err("master"))?).map_err(err)?;
        let tree = KeyTree::new(scheme, &master);
        let (xw, ck) = tree.viewing_keys();
        balance_inner_with(
            &v, Some(xw), Some(ck), Resolver::Tree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,
        )?
    };
    out.summary["scan"] = json!({
        "high_water": out.high_water,
        "unresolved": out.unresolved,
        "lane_counts": out.lane_counts,
        "history": out.history,
    });
    Ok(out.summary.to_string())
}

struct BalanceOut {
    /// Outgoing payments recovered from chain data (empty without a spend-visibility key).
    history: Vec<Value>,
    summary: Value,
    high_water: u32,
    unresolved: Vec<Value>,
    lane_counts: Vec<u64>,
}

fn balance_inner(
    v: &Value,
    xwing_sk: Option<XWingDecapsulationKey>,
    change_key: Option<ChangeNoteKey>,
    resolver: Resolver,
    high_water: u32,
    txs: Vec<Value>,
    snapshot_rows: Vec<Value>,
) -> Result<BalanceOut, JsValue> {
    balance_inner_with(v, xwing_sk, change_key, resolver, high_water, &[], &[], &BTreeMap::new(), txs, snapshot_rows)
}

fn balance_inner_with(
    v: &Value,
    xwing_sk: Option<XWingDecapsulationKey>,
    change_key: Option<ChangeNoteKey>,
    resolver: Resolver,
    high_water: u32,
    carried: &[Value],
    payee_candidates: &[Candidate],
    sent_log: &BTreeMap<String, String>,
    txs: Vec<Value>,
    snapshot_rows: Vec<Value>,
) -> Result<BalanceOut, JsValue> {
    let d = deployment24(v).map_err(err)?;
    let master = d.master();

    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = BTreeSet::new();
    let mut lanes: BTreeMap<usize, PairForestLaneState24> = BTreeMap::new();

    for row in snapshot_rows {
        if row["account"]["owner"] != d.pool.to_string() {
            return Err(err("snapshot account owner mismatch"));
        }
        let raw = STANDARD
            .decode(row["account"]["data"][0].as_str().ok_or_else(|| err("account bytes"))?)
            .map_err(err)?;
        if raw.len() == LANE_ACCOUNT_24_BYTES {
            let lane = PairForestLaneState24::decode(&raw).map_err(err)?;
            if lane.master == master.to_bytes() {
                let expected = pool_v1_pair_forest_lane_address(&d.pool, &master, lane.lane_id)
                    .map_err(err)?
                    .0;
                if row["pubkey"] != expected.to_string() {
                    return Err(err("lane address mismatch"));
                }
                lanes.insert(usize::from(lane.lane_id), lane);
            }
            continue;
        }
        if raw.len() == NULLIFIER_MARKER_24_BYTES && &raw[0..8] == NULLIFIER_MARKER_24_MAGIC {
            let nf_bytes: [u8; DIGEST24_BYTES] = raw[8..48].try_into().unwrap();
            if decode_digest24_canonical(&nf_bytes).is_err() {
                continue;
            }
            // Deterministic B1 marker authentication: accept ONLY markers derived from THIS pool's master!
            if let Ok((expected_marker, _)) =
                pool_v1_pair_forest_nullifier_marker_24_address(&d.pool, &master, &nf_bytes)
            {
                if row["pubkey"] == expected_marker.to_string() {
                    spent.insert(nf_bytes);
                }
            }
        }
    }

    let mut events: Vec<Value> = Vec::new();
    let mut counts = [0u64; 8];
    let mut decoded: Vec<Decoded24> = Vec::new();
    for (i, u) in carried.iter().enumerate() {
        decoded.push(Decoded24::from_json((1u64 << 40) + i as u64, u).map_err(err)?);
    }
    let mut event_id: u64 = 0;
    let mut skipped_payloads: Vec<Value> = Vec::new();
    let mut spend_events: Vec<SpendEvent> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut carriers = 0usize;

    for t in txs {
        if t.is_null() || t["meta"].is_null() {
            return Err(err("missing transaction history; balance unavailable"));
        }
        if !t["meta"]["err"].is_null() {
            continue;
        }
        let signature = t["transaction"]["signatures"][0]
            .as_str()
            .ok_or_else(|| err("signature"))?;
        if !seen.insert(signature.to_owned()) {
            return Err(err("duplicate history"));
        }
        let message = &t["transaction"]["message"];
        let mut keys = message["accountKeys"]
            .as_array()
            .ok_or_else(|| err("keys"))?
            .clone();
        for group in ["writable", "readonly"] {
            if let Some(extra) = t["meta"]["loadedAddresses"][group].as_array() {
                keys.extend(extra.clone());
            }
        }
        let ixs = message["instructions"]
            .as_array()
            .ok_or_else(|| err("instructions"))?;
        for (pos, ix) in ixs.iter().enumerate() {
            let prog_idx = ix["programIdIndex"]
                .as_u64()
                .ok_or_else(|| err("programIdIndex"))? as usize;
            if keys.get(prog_idx).and_then(Value::as_str) != Some(&d.pool.to_string()) {
                continue;
            }
            let data = un58(ix["data"].as_str().ok_or_else(|| err("instruction bytes"))?)?;
            let account = |at: usize| -> Result<&str, JsValue> {
                let idx = ix["accounts"][at]
                    .as_u64()
                    .ok_or_else(|| err("account index"))? as usize;
                keys.get(idx)
                    .and_then(Value::as_str)
                    .ok_or_else(|| err("account key"))
            };
            if account(0)? != master.to_string() {
                continue;
            }

            let mut payloads: Vec<([u8; DIGEST24_BYTES], u64, Vec<u8>)> = Vec::new();
            let mut public_deposit_opening: Option<(
                [u8; DIGEST24_BYTES],
                crate::note_format_v2::NoteOpening24,
            )> = None;
            let lane: usize;

            if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
                let dep = decode_pair_forest_deposit_w24_instruction(&data).map_err(err)?;
                let enc_payload = &data[POOL_V24_DEPOSIT_HEADER_BYTES
                    ..POOL_V24_DEPOSIT_HEADER_BYTES + usize::from(dep.encrypted_note_payload_len)];
                lane = usize::from(dep.lane_id);
                let leaf_index = counts[lane];
                if dep.expected_leaf_index != leaf_index {
                    return Err(err("deposit expected_leaf_index mismatch"));
                }
                let expected_lane =
                    pool_v1_pair_forest_lane_address(&d.pool, &master, dep.lane_id)
                        .map_err(err)?
                        .0;
                if account(1)? != expected_lane.to_string() {
                    return Err(err("deposit lane mismatch"));
                }
                let dep_salt = derive_deposit_salt_24(dep.lane_id, leaf_index).map_err(err)?;
                let cm =
                    compute_note_commitment_24(&dep.owner_key, dep.amount, d.asset_id, &dep_salt);
                let cm_bytes = encode_digest24_canonical(&cm);
                if !enc_payload.is_empty() {
                    payloads.push((cm_bytes, leaf_index * 2, enc_payload.to_vec()));
                }
                if let Ok(op) = crate::note_format_v2::NoteOpening24::from_digests(
                    &dep.owner_key,
                    dep.amount,
                    d.asset_id,
                    &dep_salt,
                ) {
                    public_deposit_opening = Some((cm_bytes, op));
                }
            } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
                && data.starts_with(MAGIC_REQUEST_24)
            {
                let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                    .map_err(err)?;
                if req.pool != d.pool.to_bytes() {
                    return Err(err("terminal pool program mismatch"));
                }
                lane = usize::from(
                    pair_forest_output_lane_24(&req.payment.nullifier()).map_err(err)?,
                );
                let (pool, domain, withdrawal, delivery_digest, recipient_cm, change_cm) =
                    match req.payment {
                        PaymentPublic24::PrivateTransfer(p) => (
                            p.pool,
                            p.deployment_domain,
                            false,
                            p.delivery_digest,
                            Some(p.recipient_commitment),
                            p.change_commitment,
                        ),
                        PaymentPublic24::Withdrawal(p) => (
                            p.pool,
                            p.deployment_domain,
                            true,
                            p.delivery_digest,
                            None,
                            p.change_commitment,
                        ),
                    };
                if pool != master.to_bytes() || domain != d.domain {
                    return Err(err("terminal pool or domain mismatch"));
                }
                let mut chg_env: Option<Vec<u8>> = None;
                if let Some(prev) = pos.checked_sub(1).and_then(|p_idx| ixs.get(p_idx)) {
                    let cp = prev["programIdIndex"]
                        .as_u64()
                        .ok_or_else(|| err("carrier program"))? as usize;
                    let raw = un58(prev["data"].as_str().ok_or_else(|| err("carrier bytes"))?)?;
                    if raw.starts_with(b"ASC8")
                        && keys.get(cp).and_then(Value::as_str) == Some(NOOP_PROGRAM)
                    {
                        match decode_carrier_24(&raw, withdrawal, &delivery_digest) {
                            Ok((rec_ct, chg_ct)) => {
                                chg_env = Some(chg_ct.to_vec());
                                if let (Some(rcm), Some(rct)) = (recipient_cm, rec_ct) {
                                    payloads.push((
                                        encode_digest24_canonical(&rcm),
                                        counts[lane] * 2,
                                        rct.to_vec(),
                                    ));
                                }
                                payloads.push((
                                    encode_digest24_canonical(&change_cm),
                                    counts[lane] * 2 + u64::from(recipient_cm.is_some()),
                                    chg_ct.to_vec(),
                                ));
                            }
                            Err(e) => {
                                skipped_payloads.push(json!({
                                    "signature": signature,
                                    "lane": lane,
                                    "note_index": counts[lane] * 2,
                                    "reason": format!("Carrier:{e:?}"),
                                }));
                            }
                        }
                    }
                }
                spend_events.push(SpendEvent::from_request(
                    signature,
                    t["slot"].as_u64().unwrap_or(0),
                    &req,
                    chg_env.as_deref(),
                ));
            } else {
                continue;
            }

            events.push(json!(hex(&data)));
            counts[lane] += 1;
            event_id += 1;

            for (cm_bytes, note_index, payload) in payloads {
                carriers += 1;
                let ctx = NoteContext24::new(master.to_bytes(), d.domain, note_index, cm_bytes)
                    .map_err(err)?;
                match scan_note_24_resilient(
                    xwing_sk.as_ref(),
                    change_key.as_ref(),
                    &ctx,
                    &payload,
                ) {
                    ScanPayloadOutcome24::Recovered(opening) => {
                        decoded.push(Decoded24 {
                            event_id,
                            cm: cm_bytes,
                            opening,
                            from_payload: true,
                            change_kind: payload.len() == CHANGE_ENVELOPE_24_BYTES,
                            meta: json!({"slot": t["slot"], "received_at": t["blockTime"]}),
                        });
                    }
                    ScanPayloadOutcome24::NotForKeys => {}
                    ScanPayloadOutcome24::SkippedMalformed(e) => {
                        // Defect D2: skip and record malformed/mismatched payloads; never abort.
                        skipped_payloads.push(json!({
                            "signature": signature,
                            "lane": lane,
                            "note_index": note_index,
                            "reason": format!("{e:?}"),
                        }));
                    }
                }
            }
            // Also detect third-party public `AS2D` deposits directed to our owner key
            // (including adversarial duplicate-salt deposits without a matching ChangeNoteKey payload).
            if let Some((cm_bytes, opening)) = public_deposit_opening {
                decoded.push(Decoded24 {
                    event_id,
                    cm: cm_bytes,
                    opening,
                    from_payload: false,
                    change_kind: false,
                    meta: json!({"slot": t["slot"], "received_at": t["blockTime"]}),
                });
            }
        }
    }

    let resolved = resolve_decoded(&decoded, &resolver, high_water);
    let recovered = resolved.notes;

    // Fail-closed completeness check: reconstructed roots and counts must match all 8 on-chain lanes.
    let leaves = forest24(&events, d.asset_id).map_err(err)?;
    for lane in 0..8 {
        let state = lanes
            .get(&lane)
            .ok_or_else(|| err("Pool lane missing from bulk snapshot"))?;
        let (recomputed_root, _) = root_and_path_24(&leaves[lane], 0);
        if state.tree.next_leaf_index != counts[lane] || state.tree.root != recomputed_root {
            return Err(err(format!(
                "Pool history incomplete or reordered: lane {lane}, history {}, snapshot {}, transactions {}",
                counts[lane],
                state.tree.next_leaf_index,
                seen.len()
            )));
        }
    }

    // Spend visibility: the spending wallet and a full viewing key recognise the input of each
    // tagged spend. Spending wallets mark spends by nullifier already; a watch-only key has the
    // commitment standing in for the nullifier, so the tagged inputs are marked spent here.
    let notes_json: Vec<Value> = recovered.iter().map(|e| e.meta.clone()).collect();
    let tag_key: Option<[u8; 32]> = match &resolver {
        Resolver::Tree(t) if t.scheme() == KeyScheme::TreeV1 => Some(*t.tag_key()),
        Resolver::Watch(v) => v.tag_key,
        _ => None,
    };
    let mut history: Vec<Value> = Vec::new();
    if let Some(tk) = tag_key {
        if matches!(resolver, Resolver::Watch(_)) {
            for cm in spent_inputs(&spend_events, &notes_json, &tk).keys() {
                spent.insert(*cm);
            }
        }
        let mut cands: Vec<Candidate> = Vec::new();
        if let Resolver::Tree(t) = &resolver {
            let tab = {
                let mut tab = t.owner_table(1);
                tab.extend_for(t, resolved.high_water);
                tab
            };
            for (i, o) in tab.owners.iter().enumerate() {
                cands.push(Candidate { label: format!("own address {i}"), owner: *o });
            }
            for (i, o) in tab.issue.iter().enumerate() {
                cands.push(Candidate { label: format!("own issued address {i}"), owner: *o });
            }
        }
        for c in payee_candidates {
            cands.push(c.clone());
        }
        let nk_of = |n: &Value| -> Option<Digest24> {
            crate::scan_resolve_v2::nk_for_note_json(&resolver, n, resolved.high_water).ok()
        };
        history = outgoing_history(&spend_events, &notes_json, &tk, &nk_of, &cands, sent_log);
    }

    let summary =
        summarize_balance_24_with_skipped(recovered, spent, carriers, seen.len(), skipped_payloads)
            .map_err(err)?;
    Ok(BalanceOut {
        history,
        summary,
        high_water: resolved.high_water,
        unresolved: resolved.unresolved.iter().map(Decoded24::to_json).collect(),
        lane_counts: counts.to_vec(),
    })
}

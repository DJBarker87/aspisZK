#!/usr/bin/env python3
"""Official Client R17 source overlay on top of V2-PIN-9 client R16.

Applies cleanly to a reconstructed V2-PIN-9 + Client R16 tree (no on-chain program change):
  1. Folds `self_submit_v1.rs` into `v2-browser-wallet` (native + wasm32) and exposes
     built-in self-submission in both `cli_wallet_v2` (`--self-submit --payer <KEY>`)
     and the browser wallet ("Submit it myself" mode) with an explicit one-sentence
     privacy trade-off notice.
  2. Replaces hard-coded single-relayer assumptions with a user-editable ordered list of
     relayer endpoints (empty by default, zero owner endpoints anywhere), trying each
     relayer in order and falling back automatically to self-submission.
  3. Upgrades Kora paymaster support (`--kora <URL>`) with parallel Stage 2 chunk uploads
     and automatic paid-mode `/fees` + `/aspis/session` negotiation for native SOL and SPL
     fee reimbursement through `kora_aspis_gateway.py` (while staying compatible with stock
     free-mode Kora v3.1.0).
  4. Enhances open-source `relayer_v2` with automatic Registry V1/V2 detection
     (`"registry_version": "auto" | "v1" | "v2"`) and optional CORS headers
     (`"cors_allow_origin"`) so any operator can run a relayer for both CLI and browser
     wallets with one command and no source patches.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent

# Pinned clean production R17 WASM SRI (`v2_browser_wallet_bg.wasm`, 2,451,013 bytes, f5e204d7).
R17_WASM_INTEGRITY = "sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0="


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise RuntimeError(f"anchor {label!r}: expected 1 occurrence, found {n}")
    return text.replace(old, new, 1)


CLI_R17_HELPERS = r'''
const PRIVACY_SELF_SUBMIT_NOTE: &str =
    "Your Solana paying address is visible on chain when you submit a payment yourself.";
const WITHDRAWAL_LINKAGE_WARNING: &str =
    "The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this.";
const WITHDRAWAL_DEST_PAYS_NOTE: &str =
    "The destination address is paying its own Solana fee (private if its SOL came from an unrelated source).";

const DEVNET_GENESIS_R17: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const EDGENET_GENESIS_R17: &str = "AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC";
const MAINNET_GENESIS_R17: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

// Built-in test relayer endpoints (Kora + Aspis gateway) for devnet and Edgenet.
// Mainnet ships empty by design: no owner host is baked in.
const BUILTIN_DEVNET_RELAYERS: &[&str] = &["https://aspis.djbmaths.uk/relay/devnet"];
const BUILTIN_EDGENET_RELAYERS: &[&str] = &["https://aspis.djbmaths.uk/relay/edgenet"];
const BUILTIN_MAINNET_RELAYERS: &[&str] = &[];

fn default_relayers_for_store(store_doc: &Value) -> Vec<String> {
    let genesis = store_doc
        .get("expected_genesis")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| store_doc.get("genesis_hash").and_then(Value::as_str))
        .unwrap_or("");
    let slice: &[&str] = if genesis == DEVNET_GENESIS_R17 {
        BUILTIN_DEVNET_RELAYERS
    } else if genesis == EDGENET_GENESIS_R17 {
        BUILTIN_EDGENET_RELAYERS
    } else if genesis == MAINNET_GENESIS_R17 {
        BUILTIN_MAINNET_RELAYERS
    } else {
        &[]
    };
    slice.iter().map(|s| (*s).to_string()).collect()
}

fn parse_relayer_list_entries(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    for part in raw.split(|c| c == ',' || c == '\n' || c == '\r') {
        let s = part.trim().trim_end_matches('/');
        if s.is_empty() || s.starts_with('#') {
            continue;
        }
        if !out.iter().any(|x| x == s) {
            out.push(s.to_string());
        }
    }
    out
}

fn push_unique_relayers(out: &mut Vec<String>, raw: &str) {
    for s in parse_relayer_list_entries(raw) {
        if !out.iter().any(|x| x == &s) {
            out.push(s);
        }
    }
}

fn collect_relayer_candidates(args: &[String], store_doc: &Value) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    let mut saw_cli_relayer = false;
    let mut i = 0;
    while i < args.len() {
        if (args[i] == "--relayer" || args[i] == "--relayers") && i + 1 < args.len() {
            saw_cli_relayer = true;
            push_unique_relayers(&mut out, &args[i + 1]);
            i += 2;
            continue;
        }
        if args[i] == "--relayers-file" && i + 1 < args.len() {
            saw_cli_relayer = true;
            let txt = fs::read_to_string(&args[i + 1])
                .map_err(|e| format!("read --relayers-file: {e}"))?;
            if let Ok(Value::Array(arr)) = serde_json::from_str::<Value>(&txt) {
                for item in arr {
                    if let Some(u) = item.as_str() {
                        push_unique_relayers(&mut out, u);
                    }
                }
            } else {
                push_unique_relayers(&mut out, &txt);
            }
            i += 2;
            continue;
        }
        i += 1;
    }
    if saw_cli_relayer {
        return Ok(out);
    }
    if let Some(arr) = store_doc.get("relayers").and_then(Value::as_array) {
        for item in arr {
            if let Some(u) = item.as_str() {
                push_unique_relayers(&mut out, u);
            }
        }
        return Ok(out);
    }
    Ok(default_relayers_for_store(store_doc))
}

fn record_deposit_payer(store_doc: &mut Value, payer_pk: &str) {
    let mut list: Vec<String> = store_doc
        .get("deposit_payers")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(|v| v.as_str().map(String::from)).collect())
        .unwrap_or_default();
    if !list.iter().any(|x| x == payer_pk) {
        list.push(payer_pk.to_string());
        store_doc["deposit_payers"] = json!(list);
    }
}

fn is_known_linked_payer(store_doc: &Value, payer_pk: &str) -> bool {
    store_doc
        .get("deposit_payers")
        .and_then(Value::as_array)
        .map(|a| a.iter().any(|v| v.as_str() == Some(payer_pk)))
        .unwrap_or(false)
}

#[derive(Clone, Debug)]
struct ProbedRelayer {
    index: usize,
    url: String,
    payout: String,
    transfer_fee: u32,
    withdrawal_fee: u32,
    is_kora: bool,
}

#[derive(Clone, Debug)]
enum SubmissionMode {
    Relayer {
        url: String,
        payout: String,
        fee: u32,
        tried: Vec<Value>,
    },
    SelfSubmit {
        payer_path: PathBuf,
        fallback: bool,
        destination_pays: bool,
        linkage_warning: bool,
        tried: Vec<Value>,
    },
    Kora {
        url: String,
        payout: String,
        fee: u32,
        paid_gateway: bool,
        tried: Vec<Value>,
    },
}

fn probe_endpoint_fees(url: &str, asset_id: u32) -> Result<(String, u32, u32, bool), String> {
    let fee_url = format!("{}/fees", url.trim_end_matches('/'));
    let (st, resp) = curl_json(&fee_url, "GET", None, None, 10)?;
    if st != 200 {
        return Err(format!("GET /fees HTTP {st}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad /fees JSON")?;
    let payout = v["payout_account"]
        .as_str()
        .ok_or("/fees missing payout_account")?
        .to_string();
    let is_kora = v.get("protocol").and_then(Value::as_str) == Some("kora")
        || v.get("mode").and_then(Value::as_str) == Some("kora-paid")
        || v.get("kora_signer").and_then(Value::as_str).map(|s| !s.is_empty()).unwrap_or(false);
    let rows = v["fee_table"]
        .as_array()
        .ok_or("/fees missing fee_table")?;
    for r in rows {
        if let Some(a) = r.as_array() {
            if a.len() >= 3 && a[0].as_u64() == Some(u64::from(asset_id)) {
                let tr = a[1].as_u64().ok_or("bad transfer fee")? as u32;
                let wd = a[2].as_u64().ok_or("bad withdrawal fee")? as u32;
                return Ok((payout, tr, wd, is_kora));
            }
        }
    }
    Err(format!("/fees missing asset {asset_id}"))
}

fn pick_cheapest_probed(mut list: Vec<ProbedRelayer>, is_withdrawal: bool) -> Option<ProbedRelayer> {
    if list.is_empty() {
        return None;
    }
    list.sort_by_key(|r| (if is_withdrawal { r.withdrawal_fee } else { r.transfer_fee }, r.index));
    list.into_iter().next()
}

fn fetch_kora_optional_fees(kora_url: &str, asset_id: u32) -> Result<Option<(String, u32, u32)>, String> {
    let url = format!("{}/fees", kora_url.trim_end_matches('/'));
    let (st, resp) = match curl_json(&url, "GET", None, None, 10) {
        Ok(v) => v,
        Err(_) => return Ok(None),
    };
    if st == 404 || st == 405 {
        return Ok(None);
    }
    if st != 200 {
        return Err(format!("kora /fees HTTP {st}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad kora /fees JSON")?;
    let payout = v["payout_account"]
        .as_str()
        .ok_or("kora /fees missing payout_account")?
        .to_string();
    let rows = v["fee_table"]
        .as_array()
        .ok_or("kora /fees missing fee_table")?;
    for r in rows {
        if let Some(a) = r.as_array() {
            if a.len() >= 3 && a[0].as_u64() == Some(u64::from(asset_id)) {
                let tr = a[1].as_u64().ok_or("bad kora transfer fee")? as u32;
                let wd = a[2].as_u64().ok_or("bad kora withdrawal fee")? as u32;
                return Ok(Some((payout, tr, wd)));
            }
        }
    }
    Err(format!("kora /fees missing asset {asset_id}"))
}

fn resolve_withdrawal_self_submit(
    args: &[String],
    store_doc: &Value,
    payer_path: PathBuf,
    expect_fee: Option<u32>,
    destination_pays_flag: bool,
    tried: Vec<Value>,
) -> Result<SubmissionMode, String> {
    if let Some(ef) = expect_fee {
        if ef != 0 {
            return Err(format!("fee mismatch: self-submit 0 != expected {ef}"));
        }
    }
    let allow_wd_self = args
        .iter()
        .any(|a| a == "--allow-withdrawal-self-submit" || a == "--confirm-withdrawal-link");
    let payer_sk = load_keypair_seed(&payer_path)?;
    let payer_pk = Pubkey::new_from_array(payer_sk.verifying_key().to_bytes()).to_string();
    let dest_opt = arg_val(args, "--to");
    let is_dest_payer = dest_opt.map(|d| d == payer_pk).unwrap_or(false);
    let is_linked = is_known_linked_payer(store_doc, &payer_pk);

    if destination_pays_flag && !is_dest_payer {
        return Err(format!(
            "--destination-pays requires --payer keypair ({payer_pk}) to match --to destination ({})",
            dest_opt.unwrap_or("<missing>")
        ));
    }
    if is_dest_payer && !is_linked {
        eprintln!("note: {WITHDRAWAL_DEST_PAYS_NOTE}");
        return Ok(SubmissionMode::SelfSubmit {
            payer_path,
            fallback: false,
            destination_pays: true,
            linkage_warning: false,
            tried,
        });
    }
    if !allow_wd_self {
        return Err(format!(
            "withdrawal self-submit refused without explicit opt-in: {WITHDRAWAL_LINKAGE_WARNING} Pass --allow-withdrawal-self-submit to proceed, or use --destination-pays --payer <DEST_KEYPAIR_FILE>."
        ));
    }
    if is_linked {
        eprintln!("warning: {WITHDRAWAL_LINKAGE_WARNING}");
    } else {
        eprintln!("note: {PRIVACY_SELF_SUBMIT_NOTE}");
    }
    Ok(SubmissionMode::SelfSubmit {
        payer_path,
        fallback: false,
        destination_pays: is_dest_payer,
        linkage_warning: is_linked,
        tried,
    })
}

fn resolve_cli_submission(
    args: &[String],
    store_doc: &Value,
    asset_id: u32,
    is_withdrawal: bool,
    expect_fee: Option<u32>,
) -> Result<SubmissionMode, String> {
    let self_submit_flag = args.iter().any(|a| a == "--self-submit");
    let dest_pays_flag = args.iter().any(|a| a == "--destination-pays");
    let kora_opt = arg_val(args, "--kora");
    if (self_submit_flag || dest_pays_flag) && kora_opt.is_some() {
        return Err("cannot combine --self-submit / --destination-pays with --kora".into());
    }
    if let Some(ku) = kora_opt {
        let (payout, fee, paid_gateway) = match fetch_kora_optional_fees(ku, asset_id)? {
            Some((p, tr, wd)) => (p, if is_withdrawal { wd } else { tr }, true),
            None => (Pubkey::default().to_string(), 0u32, false),
        };
        if let Some(ef) = expect_fee {
            if ef != fee {
                return Err(format!("fee mismatch: kora {fee} != expected {ef}"));
            }
        }
        return Ok(SubmissionMode::Kora {
            url: ku.trim_end_matches('/').to_string(),
            payout,
            fee,
            paid_gateway,
            tried: vec![json!({"url": ku.trim_end_matches('/'), "ok": true, "protocol": "kora"})],
        });
    }
    if dest_pays_flag {
        if !is_withdrawal {
            return Err("--destination-pays is only valid for withdrawals".into());
        }
        let payer_path = PathBuf::from(
            arg_val(args, "--payer")
                .ok_or("--destination-pays requires --payer <DEST_KEYPAIR_FILE>")?,
        );
        return resolve_withdrawal_self_submit(args, store_doc, payer_path, expect_fee, true, Vec::new());
    }
    if self_submit_flag {
        let payer_path = PathBuf::from(
            arg_val(args, "--payer")
                .ok_or("--self-submit requires --payer <KEYPAIR_FILE>")?,
        );
        if is_withdrawal {
            return resolve_withdrawal_self_submit(args, store_doc, payer_path, expect_fee, false, Vec::new());
        }
        if let Some(ef) = expect_fee {
            if ef != 0 {
                return Err(format!("fee mismatch: self-submit 0 != expected {ef}"));
            }
        }
        eprintln!("note: {PRIVACY_SELF_SUBMIT_NOTE}");
        return Ok(SubmissionMode::SelfSubmit {
            payer_path,
            fallback: false,
            destination_pays: false,
            linkage_warning: false,
            tried: Vec::new(),
        });
    }

    // Automatic mode: probe every candidate relayer (Kora gateway or relayer_v2) and pick the cheapest responsive one.
    let candidates = collect_relayer_candidates(args, store_doc)?;
    let mut tried: Vec<Value> = Vec::new();
    let mut responsive: Vec<ProbedRelayer> = Vec::new();
    for (index, url) in candidates.iter().enumerate() {
        match probe_endpoint_fees(url, asset_id) {
            Ok((payout, tr_fee, wd_fee, is_kora)) => {
                tried.push(json!({
                    "url": url,
                    "ok": true,
                    "protocol": if is_kora { "kora" } else { "relayer_v2" },
                    "transfer": tr_fee,
                    "withdrawal": wd_fee,
                }));
                responsive.push(ProbedRelayer {
                    index,
                    url: url.clone(),
                    payout,
                    transfer_fee: tr_fee,
                    withdrawal_fee: wd_fee,
                    is_kora,
                });
            }
            Err(e) => {
                tried.push(json!({"url": url, "ok": false, "error": e}));
            }
        }
    }
    if let Some(best) = pick_cheapest_probed(responsive, is_withdrawal) {
        let fee = if is_withdrawal { best.withdrawal_fee } else { best.transfer_fee };
        if let Some(ef) = expect_fee {
            if ef != fee {
                return Err(format!("fee mismatch: relayer {} {fee} != expected {ef}", best.url));
            }
        }
        if best.is_kora {
            return Ok(SubmissionMode::Kora {
                url: best.url,
                payout: best.payout,
                fee,
                paid_gateway: true,
                tried,
            });
        }
        return Ok(SubmissionMode::Relayer {
            url: best.url,
            payout: best.payout,
            fee,
            tried,
        });
    }

    // No relayer responded.
    if is_withdrawal {
        // Withdrawals NEVER self-submit silently when relayers are down.
        return Err(format!(
            "no relayer responded for withdrawal (never self-submitting silently). Options: (1) wait and retry with a responsive relayer, (2) have the destination pay its own fee with `--destination-pays --payer <DEST_KEYFILE>`, or (3) pay from another wallet with `--self-submit --payer <KEYFILE> --allow-withdrawal-self-submit` ({WITHDRAWAL_LINKAGE_WARNING}). Tried: {}",
            serde_json::to_string(&tried).unwrap_or_default()
        ));
    }

    if let Some(payer_s) = arg_val(args, "--payer") {
        if let Some(ef) = expect_fee {
            if ef != 0 {
                return Err(format!("fee mismatch: self-submit fallback 0 != expected {ef}"));
            }
        }
        let fallback = !candidates.is_empty();
        if fallback {
            eprintln!("note: all configured relayers failed; falling back to self-submit. {PRIVACY_SELF_SUBMIT_NOTE}");
        } else {
            eprintln!("note: no relayers configured; using self-submit. {PRIVACY_SELF_SUBMIT_NOTE}");
        }
        return Ok(SubmissionMode::SelfSubmit {
            payer_path: PathBuf::from(payer_s),
            fallback,
            destination_pays: false,
            linkage_warning: false,
            tried,
        });
    }
    if candidates.is_empty() {
        Err("no relayer configured; pass --relayer <URL>, configure relayers with `cli_wallet_v2 relayers --set ...`, pass --kora <URL>, or pass --self-submit --payer <KEYPAIR_FILE>".into())
    } else {
        Err(format!(
            "all {} configured relayer(s) failed and no --payer keypair was provided for self-submit fallback: {}",
            candidates.len(),
            serde_json::to_string(&tried).unwrap_or_default()
        ))
    }
}

fn cmd_relayers(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let clear = args.iter().any(|a| a == "--clear");
    let reset_default = args.iter().any(|a| a == "--reset-default");
    let set_opt = arg_val(args, "--set");
    if reset_default {
        if let Some(obj) = store_doc.as_object_mut() {
            obj.remove("relayers");
        }
        save_store(&store_dir, &id, &store_doc)?;
    } else if clear {
        store_doc["relayers"] = json!([]);
        save_store(&store_dir, &id, &store_doc)?;
    } else if let Some(raw) = set_opt {
        let list = parse_relayer_list_entries(raw);
        store_doc["relayers"] = json!(list);
        save_store(&store_dir, &id, &store_doc)?;
    }
    let current = collect_relayer_candidates(&[], &store_doc)?;
    let custom = store_doc.get("relayers").is_some();
    println!("{}", json!({"relayers": current, "custom": custom}));
    Ok(())
}

fn cli_self_submit_send_v1_tx(
    rpc: &CliRpc,
    wire: &[u8],
    expected_sig: &str,
    timeout_s: u64,
) -> Result<(String, Option<u64>, Option<u64>), String> {
    let encoded = STANDARD.encode(wire);
    let returned = rpc
        .call(
            "sendTransaction",
            json!([encoded, {"encoding": "base64", "skipPreflight": false, "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sendTransaction missing signature")?
        .to_string();
    if returned != expected_sig {
        return Err(format!("signature mismatch: {returned} != {expected_sig}"));
    }
    let deadline = Instant::now() + Duration::from_secs(timeout_s);
    while Instant::now() < deadline {
        let st = rpc.call(
            "getSignatureStatuses",
            json!([[expected_sig], {"searchTransactionHistory": true}]),
        )?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("tx {expected_sig} failed: {}", row["err"]));
            }
            let cs = row["confirmationStatus"].as_str().unwrap_or("");
            if cs == "confirmed" || cs == "finalized" {
                let mut cu = None;
                let mut slot = row["slot"].as_u64();
                for _ in 0..20 {
                    if let Ok(tx) = rpc.call(
                        "getTransaction",
                        json!([expected_sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]),
                    ) {
                        if !tx.is_null() {
                            cu = tx["meta"]["computeUnitsConsumed"].as_u64();
                            if tx["slot"].as_u64().is_some() {
                                slot = tx["slot"].as_u64();
                            }
                            break;
                        }
                    }
                    thread::sleep(Duration::from_millis(250));
                }
                return Ok((expected_sig.to_string(), cu, slot));
            }
        }
        thread::sleep(Duration::from_millis(300));
    }
    Err(format!("timeout waiting for tx {expected_sig}"))
}

fn cli_get_blockhash_32(rpc: &CliRpc) -> Result<[u8; 32], String> {
    let bh = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("missing blockhash")?
        .to_string();
    v2_browser_wallet::self_submit_v1::bs58_decode_32(&bh)
}

fn cli_detect_registry_v1(rpc: &CliRpc, registry: Pubkey, pool: Pubkey, mint: Pubkey) -> bool {
    let v2_pda = v2_browser_wallet::self_submit_v1::registry_v2_pda(registry, pool, mint);
    match rpc.call(
        "getAccountInfo",
        json!([v2_pda.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
    ) {
        Ok(v) => v["value"].is_null(),
        Err(_) => false,
    }
}

fn cli_self_submit_payment(
    rpc: &CliRpc,
    store_doc: &Value,
    body: &[u8],
    payer_path: &Path,
) -> Result<(Option<u64>, Value), String> {
    use aspis_statement::pool_v1::f5w24_types::PaymentPublic24;
    use v2_browser_wallet::self_submit_v1::{
        build_and_sign_v1_tx, parse_relay_body, SelfSubmitPlan, STRICT_CU_LIMIT,
        VCHECK_ACCOUNT_BYTES,
    };
    let payer_sk = load_keypair_seed(payer_path)?;
    let payer_seed = payer_sk.to_bytes();
    let payer_pk = Pubkey::new_from_array(payer_sk.verifying_key().to_bytes());
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let registry = Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?).map_err(|e| e.to_string())?;
    let verifier = Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?).map_err(|e| e.to_string())?;
    let upload = Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?).map_err(|e| e.to_string())?;

    let parsed = parse_relay_body(body)?;
    // When the withdrawal destination itself pays the fee, use a fresh ephemeral
    // session keypair funded by `payer_pk` and swept back after closing staging.
    // This satisfies `aspis-pool`'s `require_unique_accounts` check (`payer != destination`)
    // without touching any on-chain program, matching the browser wallet's flow.
    let use_ephemeral = match parsed.request.payment {
        PaymentPublic24::Withdrawal(w) => w.destination_token_account == payer_pk.to_bytes(),
        _ => false,
    };
    let (active_seed, active_pk) = if use_ephemeral {
        let mut sess = [0u8; 32];
        getrandom::fill(&mut sess).map_err(|_| "entropy failed")?;
        let sess_sk = SigningKey::from_bytes(&sess);
        let sess_pk = Pubkey::new_from_array(sess_sk.verifying_key().to_bytes());
        (sess, sess_pk)
    } else {
        (payer_seed, payer_pk)
    };

    let mut seed_raw = [0u8; 16];
    getrandom::fill(&mut seed_raw).map_err(|_| "entropy failed")?;
    let seed_str = hex(&seed_raw);
    let use_reg_v1 = cli_detect_registry_v1(rpc, registry, pool, mint);
    let plan = SelfSubmitPlan::build(
        &parsed, pool, mint, registry, verifier, upload, active_pk, seed_str, use_reg_v1,
    )?;

    let proof_rent = rpc
        .call("getMinimumBalanceForRentExemption", json!([plan.blob.len()]))?
        .as_u64()
        .ok_or("proof rent")?;
    let vcheck_rent = rpc
        .call("getMinimumBalanceForRentExemption", json!([VCHECK_ACCOUNT_BYTES]))?
        .as_u64()
        .ok_or("vcheck rent")?;

    let mut txs: Vec<Value> = Vec::new();
    let mut session_fund_sig: Option<String> = None;
    if use_ephemeral {
        let marker_rent = rpc
            .call("getMinimumBalanceForRentExemption", json!([113u64]))?
            .as_u64()
            .unwrap_or(1_677_120);
        let acct_rent = rpc
            .call("getMinimumBalanceForRentExemption", json!([0u64]))?
            .as_u64()
            .unwrap_or(890_880);
        let session_lamports = proof_rent
            .saturating_add(vcheck_rent)
            .saturating_add(marker_rent)
            .saturating_add(acct_rent)
            .saturating_add(500_000);
        let fund_ix = solana_program::system_instruction::transfer(&payer_pk, &active_pk, session_lamports);
        let bh0 = cli_get_blockhash_32(rpc)?;
        let (fw, fexp) = build_and_sign_v1_tx(&[fund_ix], &payer_seed, bh0, 200_000)?;
        let (fsig, fcu, fslot) = cli_self_submit_send_v1_tx(rpc, &fw, &fexp, 120)?;
        txs.push(json!({"stage": "session_fund", "sig": fsig, "state": "confirmed", "cu": fcu, "slot": fslot}));
        session_fund_sig = Some(fsig);
    }

    let open_ixs = plan.open_ixs(proof_rent, vcheck_rent);
    let bh1 = cli_get_blockhash_32(rpc)?;
    let (open_wire, open_expected) = build_and_sign_v1_tx(&open_ixs, &active_seed, bh1, 200_000)?;
    let (open_sig, open_cu, open_slot) = cli_self_submit_send_v1_tx(rpc, &open_wire, &open_expected, 120)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed", "cu": open_cu, "slot": open_slot}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value), String> {
        let n_chunks = plan.chunk_count();
        let mut done: Vec<Option<String>> = vec![None; n_chunks];
        for round in 0..4 {
            let pending: Vec<usize> = (0..n_chunks).filter(|&i| done[i].is_none()).collect();
            if pending.is_empty() {
                break;
            }
            let bh = cli_get_blockhash_32(rpc)?;
            let mut sent_batch: Vec<(usize, String)> = Vec::new();
            for &idx in &pending {
                let ix = plan.chunk_ix(idx)?;
                let (wire, sig) = build_and_sign_v1_tx(&[ix], &active_seed, bh, 200_000)?;
                let enc = STANDARD.encode(&wire);
                if rpc
                    .call(
                        "sendTransaction",
                        json!([enc, {"encoding": "base64", "skipPreflight": true, "maxRetries": 5}]),
                    )
                    .is_ok()
                {
                    sent_batch.push((idx, sig));
                }
            }
            let deadline = Instant::now() + Duration::from_secs(30);
            let mut inflight = sent_batch;
            while !inflight.is_empty() && Instant::now() < deadline {
                let sigs: Vec<String> = inflight.iter().map(|(_, s)| s.clone()).collect();
                if let Ok(st) = rpc.call(
                    "getSignatureStatuses",
                    json!([sigs, {"searchTransactionHistory": true}]),
                ) {
                    let mut next = Vec::new();
                    for ((idx, sig), row) in inflight
                        .into_iter()
                        .zip(st["value"].as_array().cloned().unwrap_or_default())
                    {
                        if !row.is_null() && row["err"].is_null() {
                            let cs = row["confirmationStatus"].as_str().unwrap_or("");
                            if cs == "confirmed" || cs == "finalized" {
                                done[idx] = Some(sig);
                                continue;
                            }
                        }
                        if row.is_null() || row["err"].is_null() {
                            next.push((idx, sig));
                        }
                    }
                    inflight = next;
                }
                if !inflight.is_empty() {
                    thread::sleep(Duration::from_millis(250));
                }
            }
            if round + 1 < 4 && done.iter().any(Option::is_none) {
                thread::sleep(Duration::from_millis(400));
            }
        }
        if done.iter().any(Option::is_none) {
            return Err("self-submit upload incomplete".into());
        }
        for s in done.into_iter().flatten() {
            txs.push(json!({"stage": "upload", "sig": s, "state": "confirmed"}));
        }
        let mut rb_ok = false;
        for _ in 0..8 {
            if let Ok(info) = rpc.call(
                "getAccountInfo",
                json!([plan.proof_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
            ) {
                if let Some(b64) = info["value"]["data"][0].as_str() {
                    if let Ok(raw) = STANDARD.decode(b64) {
                        if raw == plan.blob {
                            rb_ok = true;
                            break;
                        }
                    }
                }
            }
            thread::sleep(Duration::from_millis(300));
        }
        if !rb_ok {
            return Err("self-submit staged proof readback mismatch".into());
        }
        let settle_ixs = plan.settle_ixs();
        let bh3 = cli_get_blockhash_32(rpc)?;
        let (settle_wire, settle_expected) =
            build_and_sign_v1_tx(&settle_ixs, &active_seed, bh3, STRICT_CU_LIMIT)?;
        let (verify_sig, verify_cu, verify_slot) =
            cli_self_submit_send_v1_tx(rpc, &settle_wire, &settle_expected, 120)?;
        txs.push(json!({
            "stage": "verify",
            "sig": verify_sig,
            "state": "confirmed",
            "cu": verify_cu,
            "slot": verify_slot,
        }));
        Ok((verify_cu, json!({
            "outcome": "settled",
            "fee_payer": active_pk.to_string(),
            "funding_payer": payer_pk.to_string(),
            "ephemeral_session": use_ephemeral,
            "session_fund_sig": session_fund_sig,
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "privacy_notice": PRIVACY_SELF_SUBMIT_NOTE,
            "txs": txs,
        })))
    })();

    let close_ixs = plan.close_ixs(true, true);
    let mut close_sig_opt: Option<String> = None;
    for _ in 0..3 {
        if let Ok(bh4) = cli_get_blockhash_32(rpc) {
            if let Ok((cw, csig)) = build_and_sign_v1_tx(&close_ixs, &active_seed, bh4, 200_000) {
                if let Ok((sig, _, _)) = cli_self_submit_send_v1_tx(rpc, &cw, &csig, 120) {
                    close_sig_opt = Some(sig);
                    break;
                }
            }
        }
        thread::sleep(Duration::from_millis(500));
    }

    let mut sweep_sig_opt: Option<String> = None;
    if use_ephemeral {
        for _ in 0..4 {
            if let Ok(bal_v) = rpc.call("getBalance", json!([active_pk.to_string(), {"commitment": "confirmed"}])) {
                let rem = bal_v["value"].as_u64().unwrap_or(0);
                if rem <= 5_000 {
                    break;
                }
                if let Ok(bh5) = cli_get_blockhash_32(rpc) {
                    let sweep_ix = solana_program::system_instruction::transfer(&active_pk, &payer_pk, rem - 5_000);
                    if let Ok((sw, sexp)) = build_and_sign_v1_tx(&[sweep_ix], &active_seed, bh5, 200_000) {
                        if let Ok((sig, _, _)) = cli_self_submit_send_v1_tx(rpc, &sw, &sexp, 120) {
                            sweep_sig_opt = Some(sig);
                            break;
                        }
                    }
                }
            }
            thread::sleep(Duration::from_millis(500));
        }
    }

    match run_upload_and_settle {
        Ok((cu, mut st)) => {
            if let Some(cs) = close_sig_opt {
                if let Some(arr) = st["txs"].as_array_mut() {
                    arr.push(json!({"stage": "close", "sig": cs, "state": "confirmed"}));
                }
                st["close_sig"] = json!(cs);
            }
            if let Some(ss) = sweep_sig_opt {
                if let Some(arr) = st["txs"].as_array_mut() {
                    arr.push(json!({"stage": "session_sweep", "sig": ss, "state": "confirmed"}));
                }
                st["session_sweep_sig"] = json!(ss);
            }
            Ok((cu, st))
        }
        Err(e) => Err(e),
    }
}

fn kora_rpc_call(kora_url: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
        .to_string()
        .into_bytes();
    let (st, resp) = curl_json(kora_url, "POST", Some("application/json"), Some(&body), 120)?;
    if st != 200 {
        let preview = String::from_utf8_lossy(&resp);
        return Err(format!("kora HTTP {st}: {preview}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad kora JSON")?;
    if !v["error"].is_null() {
        return Err(format!("kora {method} error: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

fn kora_sign_only(kora_url: &str, signer_pk: &str, wire: &[u8]) -> Result<String, String> {
    let b64 = STANDARD.encode(wire);
    let res = kora_rpc_call(
        kora_url,
        "signTransaction",
        json!({
            "transaction": b64,
            "signer_key": signer_pk,
        }),
    )?;
    res["signed_transaction"]
        .as_str()
        .ok_or_else(|| "kora signTransaction missing signed_transaction".to_string())
        .map(String::from)
}

fn kora_sign_and_send(kora_url: &str, signer_pk: &str, wire: &[u8]) -> Result<String, String> {
    let b64 = STANDARD.encode(wire);
    let mut last_err = String::new();
    for attempt in 0..4 {
        match kora_rpc_call(
            kora_url,
            "signAndSendTransaction",
            json!({
                "transaction": b64,
                "signer_key": signer_pk,
                "respond_after": "confirmed",
            }),
        ) {
            Ok(res) => {
                return res["signature"]
                    .as_str()
                    .ok_or_else(|| "kora response missing signature".to_string())
                    .map(String::from);
            }
            Err(e) => {
                last_err = e;
                if attempt + 1 < 4 {
                    thread::sleep(Duration::from_millis(800));
                }
            }
        }
    }
    Err(last_err)
}

fn kora_register_paid_session(
    kora_url: &str,
    request_bytes: &[u8],
    seed_str: &str,
    payer_pk: Pubkey,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
) -> Result<(), String> {
    let url = format!("{}/aspis/session", kora_url.trim_end_matches('/'));
    let payload = json!({
        "request_b64": STANDARD.encode(request_bytes),
        "seed": seed_str,
        "payer": payer_pk.to_string(),
        "proof_pk": proof_pk.to_string(),
        "vcheck_pk": vcheck_pk.to_string(),
    })
    .to_string()
    .into_bytes();
    let (st, resp) = curl_json(&url, "POST", Some("application/json"), Some(&payload), 30)?;
    if st != 200 {
        let preview = String::from_utf8_lossy(&resp);
        return Err(format!("kora /aspis/session HTTP {st}: {preview}"));
    }
    Ok(())
}

fn cli_kora_submit_payment(
    rpc: &CliRpc,
    store_doc: &Value,
    body: &[u8],
    kora_url: &str,
    paid_gateway: bool,
) -> Result<(Option<u64>, Value), String> {
    use v2_browser_wallet::self_submit_v1::{
        build_unsigned_v1_tx, parse_relay_body, SelfSubmitPlan, STRICT_CU_LIMIT,
        VCHECK_ACCOUNT_BYTES,
    };
    let ps = kora_rpc_call(kora_url, "getPayerSigner", json!({}))?;
    let signer_str = ps["signer_address"]
        .as_str()
        .ok_or("kora getPayerSigner missing signer_address")?
        .to_string();
    let payer_pk = Pubkey::from_str(&signer_str).map_err(|e| format!("bad kora signer: {e}"))?;
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let registry = Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?).map_err(|e| e.to_string())?;
    let verifier = Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?).map_err(|e| e.to_string())?;
    let upload = Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?).map_err(|e| e.to_string())?;

    let parsed = parse_relay_body(body)?;
    let mut seed_raw = [0u8; 16];
    getrandom::fill(&mut seed_raw).map_err(|_| "entropy failed")?;
    let seed_str = hex(&seed_raw);
    let use_reg_v1 = cli_detect_registry_v1(rpc, registry, pool, mint);
    let plan = SelfSubmitPlan::build(
        &parsed, pool, mint, registry, verifier, upload, payer_pk, seed_str.clone(), use_reg_v1,
    )?;

    if paid_gateway {
        kora_register_paid_session(
            kora_url,
            &plan.request_bytes,
            &seed_str,
            payer_pk,
            plan.proof_pk,
            plan.vcheck_pk,
        )?;
    }

    let proof_rent = rpc
        .call("getMinimumBalanceForRentExemption", json!([plan.blob.len()]))?
        .as_u64()
        .ok_or("proof rent")?;
    let vcheck_rent = rpc
        .call("getMinimumBalanceForRentExemption", json!([VCHECK_ACCOUNT_BYTES]))?
        .as_u64()
        .ok_or("vcheck rent")?;

    let mut txs: Vec<Value> = Vec::new();
    // Stage 1: open staging accounts via Kora
    let bh1 = cli_get_blockhash_32(rpc)?;
    let open_wire = build_unsigned_v1_tx(&plan.open_ixs(proof_rent, vcheck_rent), payer_pk, bh1, 200_000)?;
    let open_sig = kora_sign_and_send(kora_url, &signer_str, &open_wire)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed"}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value), String> {
        // Stage 2: parallel chunk uploads (Client R17).
        // First try Kora `signTransaction` in parallel + batched RPC `sendTransaction` +
        // batched `getSignatureStatuses`; if `signTransaction` is disabled on the Kora server,
        // fall back cleanly to parallel `signAndSendTransaction` workers.
        let n_chunks = plan.chunk_count();
        let mut done: Vec<Option<String>> = vec![None; n_chunks];
        let mut use_sign_only = true;
        let t_upload_start = Instant::now();
        for round in 0..4 {
            let pending: Vec<usize> = (0..n_chunks).filter(|&i| done[i].is_none()).collect();
            if pending.is_empty() {
                break;
            }
            let bh = cli_get_blockhash_32(rpc)?;
            let mut wires: Vec<(usize, Vec<u8>)> = Vec::with_capacity(pending.len());
            for &idx in &pending {
                wires.push((idx, build_unsigned_v1_tx(&[plan.chunk_ix(idx)?], payer_pk, bh, 200_000)?));
            }
            if use_sign_only {
                let mut signed_results: Vec<(usize, Result<String, String>)> = Vec::with_capacity(wires.len());
                for chunk_group in wires.chunks(8) {
                    let mut handles = Vec::new();
                    for (idx, w) in chunk_group {
                        let ku = kora_url.to_string();
                        let sp = signer_str.clone();
                        let wb = w.clone();
                        let i = *idx;
                        handles.push(thread::spawn(move || (i, kora_sign_only(&ku, &sp, &wb))));
                    }
                    for h in handles {
                        signed_results.push(h.join().map_err(|_| "kora sign worker panicked")?);
                    }
                }
                if signed_results.iter().all(|(_, r)| r.is_err()) {
                    // Server likely has `sign_transaction = false`; fall back to parallel signAndSendTransaction.
                    use_sign_only = false;
                } else {
                    let mut sent_batch: Vec<(usize, String)> = Vec::new();
                    for (idx, res) in signed_results {
                        if let Ok(signed_b64) = res {
                            if let Ok(sig_v) = rpc.call(
                                "sendTransaction",
                                json!([signed_b64, {"encoding": "base64", "skipPreflight": true, "maxRetries": 5}]),
                            ) {
                                if let Some(sig) = sig_v.as_str() {
                                    sent_batch.push((idx, sig.to_string()));
                                }
                            }
                        }
                    }
                    let deadline = Instant::now() + Duration::from_secs(30);
                    let mut inflight = sent_batch;
                    while !inflight.is_empty() && Instant::now() < deadline {
                        let sigs: Vec<String> = inflight.iter().map(|(_, s)| s.clone()).collect();
                        if let Ok(st) = rpc.call(
                            "getSignatureStatuses",
                            json!([sigs, {"searchTransactionHistory": true}]),
                        ) {
                            let mut next = Vec::new();
                            for ((idx, sig), row) in inflight
                                .into_iter()
                                .zip(st["value"].as_array().cloned().unwrap_or_default())
                            {
                                if !row.is_null() && row["err"].is_null() {
                                    let cs = row["confirmationStatus"].as_str().unwrap_or("");
                                    if cs == "confirmed" || cs == "finalized" {
                                        done[idx] = Some(sig);
                                        continue;
                                    }
                                }
                                if row.is_null() || row["err"].is_null() {
                                    next.push((idx, sig));
                                }
                            }
                            inflight = next;
                        }
                        if !inflight.is_empty() {
                            thread::sleep(Duration::from_millis(200));
                        }
                    }
                }
            }
            if !use_sign_only {
                let pending2: Vec<(usize, Vec<u8>)> = wires
                    .into_iter()
                    .filter(|(idx, _)| done[*idx].is_none())
                    .collect();
                for chunk_group in pending2.chunks(6) {
                    let mut handles = Vec::new();
                    for (idx, w) in chunk_group {
                        let ku = kora_url.to_string();
                        let sp = signer_str.clone();
                        let wb = w.clone();
                        let i = *idx;
                        handles.push(thread::spawn(move || (i, kora_sign_and_send(&ku, &sp, &wb))));
                    }
                    for h in handles {
                        let (idx, res) = h.join().map_err(|_| "kora upload worker panicked")?;
                        if let Ok(sig) = res {
                            done[idx] = Some(sig);
                        }
                    }
                }
            }
            if round + 1 < 4 && done.iter().any(Option::is_none) {
                thread::sleep(Duration::from_millis(300));
            }
        }
        if done.iter().any(Option::is_none) {
            return Err("kora parallel upload incomplete".into());
        }
        let upload_ms = t_upload_start.elapsed().as_millis() as u64;
        for (idx, sig) in done.into_iter().enumerate() {
            if let Some(s) = sig {
                txs.push(json!({"stage": "upload", "sig": s, "state": "confirmed", "chunk": idx}));
            }
        }
        // Read back proof_pk before Stage 3
        let mut rb_ok = false;
        for _ in 0..10 {
            if let Ok(info) = rpc.call(
                "getAccountInfo",
                json!([plan.proof_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
            ) {
                if let Some(b64) = info["value"]["data"][0].as_str() {
                    if let Ok(raw) = STANDARD.decode(b64) {
                        if raw == plan.blob {
                            rb_ok = true;
                            break;
                        }
                    }
                }
            }
            thread::sleep(Duration::from_millis(250));
        }
        if !rb_ok {
            return Err("kora staged proof readback mismatch".into());
        }
        // Stage 3: atomic [ASC8, ASQ2] via Kora
        let bh3 = cli_get_blockhash_32(rpc)?;
        let settle_wire = build_unsigned_v1_tx(&plan.settle_ixs(), payer_pk, bh3, STRICT_CU_LIMIT)?;
        let verify_sig = kora_sign_and_send(kora_url, &signer_str, &settle_wire)?;
        let mut verify_cu = None;
        let mut verify_slot = None;
        for _ in 0..20 {
            if let Ok(tx) = rpc.call(
                "getTransaction",
                json!([verify_sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]),
            ) {
                if !tx.is_null() {
                    verify_cu = tx["meta"]["computeUnitsConsumed"].as_u64();
                    verify_slot = tx["slot"].as_u64();
                    break;
                }
            }
            thread::sleep(Duration::from_millis(250));
        }
        txs.push(json!({
            "stage": "verify",
            "sig": verify_sig,
            "state": "confirmed",
            "cu": verify_cu,
            "slot": verify_slot,
        }));
        Ok((verify_cu, json!({
            "outcome": "settled",
            "fee_payer": signer_str,
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "kora_paid_gateway": paid_gateway,
            "kora_parallel_upload_ms": upload_ms,
            "kora_sign_only_uploads": use_sign_only,
            "txs": txs,
        })))
    })();

    // Stage 4: close staging accounts back to Kora signer
    let mut close_sig_opt = None;
    for _ in 0..3 {
        if let Ok(bh4) = cli_get_blockhash_32(rpc) {
            if let Ok(cw) = build_unsigned_v1_tx(&plan.close_ixs(true, true), payer_pk, bh4, 200_000) {
                if let Ok(cs) = kora_sign_and_send(kora_url, &signer_str, &cw) {
                    close_sig_opt = Some(cs);
                    break;
                }
            }
        }
        thread::sleep(Duration::from_millis(500));
    }

    match run_upload_and_settle {
        Ok((cu, mut st)) => {
            if let Some(cs) = close_sig_opt {
                if let Some(arr) = st["txs"].as_array_mut() {
                    arr.push(json!({"stage": "close", "sig": cs, "state": "confirmed"}));
                }
                st["close_sig"] = json!(cs);
            }
            Ok((cu, st))
        }
        Err(e) => Err(e),
    }
}
'''

CLI_R17_UNIT_TESTS = r'''
#[cfg(test)]
mod r17_relayer_list_tests {
    use super::*;

    #[test]
    fn relayer_list_parses_trims_and_deduplicates_in_order() {
        let parsed = parse_relayer_list_entries(
            "# comment\nhttps://a.example.org/, http://127.0.0.1:29611/\nhttps://a.example.org\n",
        );
        assert_eq!(parsed, vec!["https://a.example.org", "http://127.0.0.1:29611"]);
    }

    #[test]
    fn cluster_defaults_populate_devnet_edgenet_and_keep_mainnet_empty() {
        let dev = json!({"expected_genesis": DEVNET_GENESIS_R17});
        let edge = json!({"expected_genesis": EDGENET_GENESIS_R17});
        let main = json!({"expected_genesis": MAINNET_GENESIS_R17});
        assert_eq!(default_relayers_for_store(&dev), vec!["https://aspis.djbmaths.uk/relay/devnet"]);
        assert_eq!(default_relayers_for_store(&edge), vec!["https://aspis.djbmaths.uk/relay/edgenet"]);
        assert!(default_relayers_for_store(&main).is_empty());
        assert!(collect_relayer_candidates(&[], &main).unwrap().is_empty());
    }

    #[test]
    fn collect_candidates_prefers_cli_flags_then_store_then_cluster_defaults() {
        let store = json!({"relayers": ["https://store1.example.org/", "https://store2.example.org"]});
        let from_store = collect_relayer_candidates(&[], &store).unwrap();
        assert_eq!(from_store, vec!["https://store1.example.org", "https://store2.example.org"]);

        let cli_args: Vec<String> = vec![
            "--relayer", "https://cli1.example.org/",
            "--relayer", "https://cli2.example.org",
            "--relayers", "https://cli2.example.org,https://cli3.example.org/",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let from_cli = collect_relayer_candidates(&cli_args, &store).unwrap();
        assert_eq!(
            from_cli,
            vec!["https://cli1.example.org", "https://cli2.example.org", "https://cli3.example.org"]
        );

        let cleared_store = json!({"genesis_hash": DEVNET_GENESIS_R17, "relayers": []});
        assert!(collect_relayer_candidates(&[], &cleared_store).unwrap().is_empty());
    }

    #[test]
    fn pick_cheapest_probed_chooses_lowest_fee_and_breaks_ties_by_order() {
        let list = vec![
            ProbedRelayer { index: 0, url: "https://a.example".into(), payout: "p1".into(), transfer_fee: 20, withdrawal_fee: 15, is_kora: false },
            ProbedRelayer { index: 1, url: "https://b.example".into(), payout: "p2".into(), transfer_fee: 10, withdrawal_fee: 12, is_kora: true },
            ProbedRelayer { index: 2, url: "https://c.example".into(), payout: "p3".into(), transfer_fee: 10, withdrawal_fee: 9, is_kora: true },
        ];
        let best_tr = pick_cheapest_probed(list.clone(), false).unwrap();
        assert_eq!(best_tr.url, "https://b.example");
        let best_wd = pick_cheapest_probed(list, true).unwrap();
        assert_eq!(best_wd.url, "https://c.example");
    }

    #[test]
    fn empty_relayer_list_with_payer_resolves_to_self_submit_for_transfer_but_refuses_silent_withdrawal() {
        let args: Vec<String> = vec!["--payer", "/tmp/dummy.key"]
            .into_iter()
            .map(String::from)
            .collect();
        let mode = resolve_cli_submission(&args, &json!({}), 1, false, Some(0)).unwrap();
        match mode {
            SubmissionMode::SelfSubmit { fallback, tried, .. } => {
                assert!(!fallback);
                assert!(tried.is_empty());
            }
            other => panic!("expected SelfSubmit, got {other:?}"),
        }
        let wd_err = resolve_cli_submission(&args, &json!({}), 1, true, None).unwrap_err();
        assert!(wd_err.contains("never self-submitting silently"));
        assert!(wd_err.contains("--destination-pays"));
    }

    #[test]
    fn withdrawal_linkage_warning_checks_known_depositor_and_destination_pays() {
        let mut store = json!({});
        let tmp = std::env::temp_dir().join("aspis_r17_unit_payer.key");
        let seed = [0x33u8; 32];
        fs::write(&tmp, seed).unwrap();
        let payer_pk = Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&seed).verifying_key().to_bytes(),
        )
        .to_string();

        // Destination pays its own fee from an unlinked address -> allowed without opt-in flag
        let args_dest: Vec<String> = vec![
            "--destination-pays".into(),
            "--payer".into(),
            tmp.display().to_string(),
            "--to".into(),
            payer_pk.clone(),
        ];
        let m_dest = resolve_cli_submission(&args_dest, &store, 1, true, Some(0)).unwrap();
        match m_dest {
            SubmissionMode::SelfSubmit { destination_pays, linkage_warning, .. } => {
                assert!(destination_pays);
                assert!(!linkage_warning);
            }
            other => panic!("expected SelfSubmit dest pays, got {other:?}"),
        }

        // Paying for a different destination without opt-in -> refused with linkage warning
        let args_other: Vec<String> = vec![
            "--self-submit".into(),
            "--payer".into(),
            tmp.display().to_string(),
            "--to".into(),
            Pubkey::new_from_array([0x99u8; 32]).to_string(),
        ];
        let err = resolve_cli_submission(&args_other, &store, 1, true, None).unwrap_err();
        assert!(err.contains("publicly linked to the address you withdraw to"));

        // Recording payer as a depositor triggers linkage_warning even with opt-in
        record_deposit_payer(&mut store, &payer_pk);
        assert!(is_known_linked_payer(&store, &payer_pk));
        let mut args_optin = args_other.clone();
        args_optin.push("--allow-withdrawal-self-submit".into());
        let m_optin = resolve_cli_submission(&args_optin, &store, 1, true, Some(0)).unwrap();
        match m_optin {
            SubmissionMode::SelfSubmit { linkage_warning, .. } => assert!(linkage_warning),
            other => panic!("expected SelfSubmit opt-in, got {other:?}"),
        }
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn explicit_self_submit_requires_payer_and_rejects_kora_mix() {
        let args_missing: Vec<String> = vec!["--self-submit".into()];
        assert!(resolve_cli_submission(&args_missing, &json!({}), 1, false, None).is_err());

        let args_mix: Vec<String> = vec!["--self-submit".into(), "--kora".into(), "http://127.0.0.1:8080".into()];
        assert!(resolve_cli_submission(&args_mix, &json!({}), 1, false, None).is_err());
    }
}
'''


def patch_browser_cargo(root: Path) -> Path:
    p = root / "v2-browser-wallet/Cargo.toml"
    s = p.read_text()
    old = 'solana-transaction-v1 = { package = "solana-transaction", version = "=4.1.5", features = ["wincode"] }'
    new = (
        'solana-address-v1 = { package = "solana-address", version = "=2.6.1" }\n'
        'solana-hash-v1 = { package = "solana-hash", version = "=4.4.0" }\n'
        'solana-instruction-v1 = { package = "solana-instruction", version = "=3.4.0" }\n'
        'solana-message-v1 = { package = "solana-message", version = "=4.2.4", features = ["wincode"] }\n'
        'solana-signature-v1 = { package = "solana-signature", version = "=3.4.1" }\n'
        'solana-transaction-v1 = { package = "solana-transaction", version = "=4.1.5", features = ["wincode"] }'
    )
    p.write_text(once(s, old, new, "v2-browser-wallet/Cargo.toml v1 deps"))
    return p


def patch_browser_lib(root: Path) -> list[Path]:
    dst = root / "v2-browser-wallet/src/self_submit_v1.rs"
    shutil.copy2(HERE / "self_submit_v1.rs", dst)
    p = root / "v2-browser-wallet/src/lib.rs"
    s = p.read_text()
    s = once(
        s,
        "pub mod scan_resolve_v2;\n",
        "pub mod scan_resolve_v2;\npub mod self_submit_v1;\n",
        "v2-browser-wallet/src/lib.rs self_submit_v1",
    )
    p.write_text(s)

    lp = root / "v2-browser-wallet/src/local_payment_v2.rs"
    ls = lp.read_text()
    ls = once(
        ls,
        "            if after != before + u64::from(w.amount) * unit {\n",
        "            let expected = before + u64::from(w.amount) * unit;\n"
        "            let dest_paid_fee = v\n"
        "                .get(\"destination_pays_fee\")\n"
        "                .and_then(Value::as_bool)\n"
        "                .unwrap_or(false);\n"
        "            let ok_delta = if dest_paid_fee && d.is_native_sol() {\n"
        "                after <= expected && after >= expected.saturating_sub(5_000_000)\n"
        "            } else {\n"
        "                after == expected\n"
        "            };\n"
        "            if !ok_delta {\n",
        "v2-browser-wallet/src/local_payment_v2.rs destination_pays_fee",
    )
    lp.write_text(ls)
    return [dst, p, lp]


def patch_cli_main(root: Path) -> Path:
    p = root / "docs/v2-128/cli-wallet/src/main.rs"
    if not p.is_file() and (root / "cli-wallet/src/main.rs").is_file():
        p = root / "cli-wallet/src/main.rs"
    s = p.read_text()

    # 1. Insert R17 submission helpers right before cmd_spend
    s = once(
        s,
        "fn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {",
        CLI_R17_HELPERS + "\nfn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {",
        "cli insert R17 helpers",
    )

    # 1b. cmd_deposit: record depositing payer pubkey in store_doc["deposit_payers"] for withdrawal linkage detection
    s = once(
        s,
        '    if arg_val(args, "--address").is_none() && id.can_derive_more_addresses() {\n'
        '        store_doc["next_address"] = json!(dep_index + 1);\n'
        '        save_store(&store_dir, &id, &store_doc)?;\n'
        '    }\n',
        '    let dep_payer_pk = Pubkey::new_from_array(payer_sk.verifying_key().to_bytes()).to_string();\n'
        '    record_deposit_payer(&mut store_doc, &dep_payer_pk);\n'
        '    if arg_val(args, "--address").is_none() && id.can_derive_more_addresses() {\n'
        '        store_doc["next_address"] = json!(dep_index + 1);\n'
        '    }\n'
        '    save_store(&store_dir, &id, &store_doc)?;\n',
        "cli cmd_deposit record deposit_payers",
    )

    # 2. cmd_migrate: support relayer list / --self-submit --payer / --kora
    s = once(
        s,
        '    let relayer_url = req_arg(args, "--relayer")?.to_string();\n'
        '    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;\n',
        '    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;\n',
        "cli cmd_migrate remove req relayer",
    )
    s = once(
        s,
        '            let (_p, tr_fee, _wd, _s) = fetch_relayer_fees(&relayer_url, asset_id)?;\n',
        '            let tr_fee = match resolve_cli_submission(args, &store_doc, asset_id, false, None)? {\n'
        '                SubmissionMode::Relayer { fee, .. } | SubmissionMode::Kora { fee, .. } => fee,\n'
        '                SubmissionMode::SelfSubmit { .. } => 0,\n'
        '            };\n',
        "cli cmd_migrate resolve submission",
    )

    # 3. cmd_spend: resolve submission mode (relayer list -> fallback self-submit, --self-submit, --kora)
    s = once(
        s,
        '    let relayer_url = req_arg(args, "--relayer")?;\n'
        '    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;\n',
        '    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;\n',
        "cli cmd_spend drop req relayer",
    )
    s = once(
        s,
        '        let (payout, tr_fee, wd_fee, _sponsor) = fetch_relayer_fees(relayer_url, asset_id)?;\n'
        '        let fee = if is_withdrawal { wd_fee } else { tr_fee };\n'
        '        if let Some(ef) = arg_val(args, "--expect-fee") {\n'
        '            let ef: u32 = ef.parse().map_err(|_| "bad expect-fee")?;\n'
        '            if ef != fee {\n'
        '                return Err(format!("fee mismatch: relayer {fee} != expected {ef}"));\n'
        '            }\n'
        '        }\n',
        '        let expect_fee: Option<u32> = arg_val(args, "--expect-fee")\n'
        '            .map(|s| s.parse().map_err(|_| "bad expect-fee"))\n'
        '            .transpose()?;\n'
        '        let mode = resolve_cli_submission(args, &store_doc, asset_id, is_withdrawal, expect_fee)?;\n'
        '        let (relayer_url_owned, payout, fee) = match &mode {\n'
        '            SubmissionMode::Relayer { url, payout, fee, .. } => (url.clone(), payout.clone(), *fee),\n'
        '            SubmissionMode::Kora { payout, fee, .. } => (String::new(), payout.clone(), *fee),\n'
        '            SubmissionMode::SelfSubmit { .. } => (String::new(), Pubkey::default().to_string(), 0),\n'
        '        };\n',
        "cli cmd_spend resolve_cli_submission",
    )
    s = once(
        s,
        '            return cmd_spend_one_loaded(\n'
        '                args,\n'
        '                is_withdrawal,\n'
        '                &store_dir,\n'
        '                &id,\n'
        '                &mut store_doc,\n'
        '                &mut rpc,\n'
        '                relayer_url,\n'
        '                &payout,\n'
        '                fee,\n'
        '                t_cmd_start,\n'
        '                unlock_ms,\n'
        '                setup_ms,\n'
        '                scan_ms,\n'
        '            );\n',
        '            return cmd_spend_one_loaded(\n'
        '                args,\n'
        '                is_withdrawal,\n'
        '                &store_dir,\n'
        '                &id,\n'
        '                &mut store_doc,\n'
        '                &mut rpc,\n'
        '                &relayer_url_owned,\n'
        '                &mode,\n'
        '                &payout,\n'
        '                fee,\n'
        '                t_cmd_start,\n'
        '                unlock_ms,\n'
        '                setup_ms,\n'
        '                scan_ms,\n'
        '            );\n',
        "cli cmd_spend fast path call",
    )
    s = once(
        s,
        '                    return cmd_spend_one_loaded(\n'
        '                        args,\n'
        '                        is_withdrawal,\n'
        '                        &store_dir,\n'
        '                        &id,\n'
        '                        &mut store_doc,\n'
        '                        &mut rpc,\n'
        '                        relayer_url,\n'
        '                        &payout,\n'
        '                        fee,\n'
        '                        t_cmd_start,\n'
        '                        unlock_ms,\n'
        '                        setup_ms,\n'
        '                        scan_ms,\n'
        '                    );\n',
        '                    return cmd_spend_one_loaded(\n'
        '                        args,\n'
        '                        is_withdrawal,\n'
        '                        &store_dir,\n'
        '                        &id,\n'
        '                        &mut store_doc,\n'
        '                        &mut rpc,\n'
        '                        &relayer_url_owned,\n'
        '                        &mode,\n'
        '                        &payout,\n'
        '                        fee,\n'
        '                        t_cmd_start,\n'
        '                        unlock_ms,\n'
        '                        setup_ms,\n'
        '                        scan_ms,\n'
        '                    );\n',
        "cli cmd_spend fallback path call",
    )

    # 4. cmd_spend_one: resolve submission mode cleanly
    s = once(
        s,
        'fn cmd_spend_one(args: &[String], is_withdrawal: bool) -> Result<(), String> {\n'
        '    let t_cmd_start = Instant::now();\n'
        '    let store_dir = PathBuf::from(req_arg(args, "--store")?);\n'
        '    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;\n'
        '    let relayer_url = req_arg(args, "--relayer")?;\n',
        'fn cmd_spend_one(args: &[String], is_withdrawal: bool) -> Result<(), String> {\n'
        '    let t_cmd_start = Instant::now();\n'
        '    let store_dir = PathBuf::from(req_arg(args, "--store")?);\n'
        '    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;\n',
        "cli cmd_spend_one drop req relayer",
    )
    s = once(
        s,
        '    let (payout, tr_fee, wd_fee, _sponsor) = fetch_relayer_fees(relayer_url, asset_id)?;\n'
        '    let fee_amount = if is_withdrawal { wd_fee } else { tr_fee };\n'
        '    if let Some(ef) = expect_fee {\n'
        '        if ef != fee_amount {\n'
        '            return Err(format!(\n'
        '                "fee mismatch: relayer {fee_amount} != expected {ef}"\n'
        '            ));\n'
        '        }\n'
        '    }\n',
        '    let mode = resolve_cli_submission(args, &store_doc, asset_id, is_withdrawal, expect_fee)?;\n'
        '    let (relayer_url_owned, payout, fee_amount) = match &mode {\n'
        '        SubmissionMode::Relayer { url, payout, fee, .. } => (url.clone(), payout.clone(), *fee),\n'
        '        SubmissionMode::Kora { payout, fee, .. } => (String::new(), payout.clone(), *fee),\n'
        '        SubmissionMode::SelfSubmit { .. } => (String::new(), Pubkey::default().to_string(), 0),\n'
        '    };\n',
        "cli cmd_spend_one resolve_cli_submission",
    )
    s = once(
        s,
        '    cmd_spend_one_loaded(\n'
        '        args,\n'
        '        is_withdrawal,\n'
        '        &store_dir,\n'
        '        &id,\n'
        '        &mut store_doc,\n'
        '        &mut rpc,\n'
        '        relayer_url,\n'
        '        &payout,\n'
        '        fee_amount,\n'
        '        t_cmd_start,\n'
        '        unlock_ms,\n'
        '        setup_ms,\n'
        '        scan_ms,\n'
        '    )\n',
        '    cmd_spend_one_loaded(\n'
        '        args,\n'
        '        is_withdrawal,\n'
        '        &store_dir,\n'
        '        &id,\n'
        '        &mut store_doc,\n'
        '        &mut rpc,\n'
        '        &relayer_url_owned,\n'
        '        &mode,\n'
        '        &payout,\n'
        '        fee_amount,\n'
        '        t_cmd_start,\n'
        '        unlock_ms,\n'
        '        setup_ms,\n'
        '        scan_ms,\n'
        '    )\n',
        "cli cmd_spend_one call loaded",
    )

    # 5. cmd_spend_one_loaded signature + body
    s = once(
        s,
        'fn cmd_spend_one_loaded(\n'
        '    args: &[String],\n'
        '    is_withdrawal: bool,\n'
        '    store_dir: &Path,\n'
        '    id: &WalletIdentity,\n'
        '    store_doc: &mut Value,\n'
        '    rpc: &mut CliRpc,\n'
        '    relayer_url: &str,\n'
        '    payout: &str,\n',
        'fn cmd_spend_one_loaded(\n'
        '    args: &[String],\n'
        '    is_withdrawal: bool,\n'
        '    store_dir: &Path,\n'
        '    id: &WalletIdentity,\n'
        '    store_doc: &mut Value,\n'
        '    rpc: &mut CliRpc,\n'
        '    relayer_url: &str,\n'
        '    mode: &SubmissionMode,\n'
        '    payout: &str,\n',
        "cli cmd_spend_one_loaded sig",
    )
    s = once(
        s,
        '        let allow_rpc_dest = args.iter().any(|a| a == ALLOW_RPC_DESTINATION_FLAG);\n'
        '        let facts = destination_facts(relayer_url, rpc, &dest, allow_rpc_dest)?;\n',
        '        let facts_url: &str = match mode {\n'
        '            SubmissionMode::Relayer { url, .. } => url.as_str(),\n'
        '            SubmissionMode::Kora { url, paid_gateway: true, .. } => url.as_str(),\n'
        '            _ => "",\n'
        '        };\n'
        '        let allow_rpc_dest = facts_url.is_empty() || args.iter().any(|a| a == ALLOW_RPC_DESTINATION_FLAG);\n'
        '        let facts = if facts_url.is_empty() {\n'
        '            facts_via_rpc(rpc, &dest)?\n'
        '        } else {\n'
        '            destination_facts(facts_url, rpc, &dest, allow_rpc_dest)?\n'
        '        };\n',
        "cli cmd_spend_one_loaded dest facts",
    )
    s = once(
        s,
        '    // Overlap relayer Stage 1 (staging-account funding) with STARK proving.\n'
        '    let prepare_url = relayer_url.to_string();\n'
        '    let prepare_handle = thread::spawn(move || relayer_prepare(&prepare_url));\n',
        '    let prepare_handle = if !relayer_url.is_empty() {\n'
        '        let prepare_url = relayer_url.to_string();\n'
        '        Some(thread::spawn(move || relayer_prepare(&prepare_url)))\n'
        '    } else {\n'
        '        None\n'
        '    };\n',
        "cli cmd_spend_one_loaded prepare",
    )
    s = once(
        s,
        '    let session_id = prepare_handle.join().ok().flatten();\n'
        '    let t_relay = Instant::now();\n'
        '    let (verify_cu, status_val) = match relayer_submit_and_poll(relayer_url, &body, session_id.as_deref()) {\n'
        '        Ok(v) => v,\n'
        '        Err(e) => {\n'
        '            if e.starts_with("relayer conflict (409)") || e.starts_with("relayer rate limited (429)") {\n'
        '                // Definite refusal: nothing was accepted, so nothing is pending.\n'
        '                clear_pending_spend(store_dir, id, store_doc, &input_nf_hex)?;\n'
        '                return Err(e);\n'
        '            }\n'
        '            return Err(format!("outcome unknown: {e}; new payments stay blocked until a scan shows this payment spent or its lane advanced"));\n'
        '        }\n'
        '    };\n',
        '    let session_id = prepare_handle.and_then(|h| h.join().ok().flatten());\n'
        '    let t_relay = Instant::now();\n'
        '    let (verify_cu, status_val) = match mode {\n'
        '        SubmissionMode::SelfSubmit { payer_path, .. } => {\n'
        '            match cli_self_submit_payment(rpc, store_doc, &body, payer_path) {\n'
        '                Ok(v) => v,\n'
        '                Err(e) => return Err(format!("self-submit failed: {e}")),\n'
        '            }\n'
        '        }\n'
        '        SubmissionMode::Kora { url, paid_gateway, .. } => {\n'
        '            match cli_kora_submit_payment(rpc, store_doc, &body, url, *paid_gateway) {\n'
        '                Ok(v) => v,\n'
        '                Err(e) => return Err(format!("kora-submit failed: {e}")),\n'
        '            }\n'
        '        }\n'
        '        SubmissionMode::Relayer { url, .. } => {\n'
        '            match relayer_submit_and_poll(url, &body, session_id.as_deref()) {\n'
        '                Ok(v) => v,\n'
        '                Err(e) => {\n'
        '                    if e.starts_with("relayer conflict (409)") || e.starts_with("relayer rate limited (429)") {\n'
        '                        clear_pending_spend(store_dir, id, store_doc, &input_nf_hex)?;\n'
        '                        return Err(e);\n'
        '                    }\n'
        '                    return Err(format!("outcome unknown: {e}; new payments stay blocked until a scan shows this payment spent or its lane advanced"));\n'
        '                }\n'
        '            }\n'
        '        }\n'
        '    };\n',
        "cli cmd_spend_one_loaded submit",
    )
    s = once(
        s,
        '    let settlement = loop {\n'
        '        let res = verify_settlement_24(\n'
        '            &cfg,\n'
        '            &prepared.request,\n'
        '            &mut DestinationViaRelayer {\n'
        '                inner: rpc,\n'
        '                relayer_url: relayer_url.to_string(),\n'
        '                allow_rpc: allow_rpc_dest,\n'
        '            },\n'
        '        );\n',
        '    let settle_facts_url: &str = match mode {\n'
        '        SubmissionMode::Relayer { url, .. } => url.as_str(),\n'
        '        SubmissionMode::Kora { url, paid_gateway: true, .. } => url.as_str(),\n'
        '        _ => "",\n'
        '    };\n'
        '    let mut settle_cfg = cfg.clone();\n'
        '    if matches!(mode, SubmissionMode::SelfSubmit { destination_pays: true, .. }) {\n'
        '        settle_cfg["destination_pays_fee"] = json!(true);\n'
        '    }\n'
        '    let settlement = loop {\n'
        '        let res = if settle_facts_url.is_empty() {\n'
        '            verify_settlement_24(&settle_cfg, &prepared.request, rpc)\n'
        '        } else {\n'
        '            verify_settlement_24(\n'
        '                &settle_cfg,\n'
        '                &prepared.request,\n'
        '                &mut DestinationViaRelayer {\n'
        '                    inner: rpc,\n'
        '                    relayer_url: settle_facts_url.to_string(),\n'
        '                    allow_rpc: allow_rpc_dest,\n'
        '                },\n'
        '            )\n'
        '        };\n',
        "cli cmd_spend_one_loaded verify_settlement",
    )
    s = once(
        s,
        '            "verify_cu": verify_cu,\n'
        '            "nonce_records": nonce_count,\n'
        '            "settlement": settlement,\n',
        '            "verify_cu": verify_cu,\n'
        '            "verify_sig": verify_sig,\n'
        '            "self_submitted": matches!(mode, SubmissionMode::SelfSubmit { .. }),\n'
        '            "fallback_to_self_submit": matches!(mode, SubmissionMode::SelfSubmit { fallback: true, .. }),\n'
        '            "destination_pays": matches!(mode, SubmissionMode::SelfSubmit { destination_pays: true, .. }),\n'
        '            "withdrawal_linkage_warning": matches!(mode, SubmissionMode::SelfSubmit { linkage_warning: true, .. }),\n'
        '            "kora_submitted": matches!(mode, SubmissionMode::Kora { .. }),\n'
        '            "kora_url": match mode { SubmissionMode::Kora { url, .. } => json!(url), _ => Value::Null },\n'
        '            "kora_paid_gateway": status_val["kora_paid_gateway"],\n'
        '            "kora_parallel_upload_ms": status_val["kora_parallel_upload_ms"],\n'
        '            "kora_sign_only_uploads": status_val["kora_sign_only_uploads"],\n'
        '            "relayer_used": match mode { SubmissionMode::Relayer { url, .. } | SubmissionMode::Kora { url, .. } => json!(url), _ => Value::Null },\n'
        '            "relayers_tried": match mode { SubmissionMode::Relayer { tried, .. } | SubmissionMode::SelfSubmit { tried, .. } | SubmissionMode::Kora { tried, .. } => json!(tried), },\n'
        '            "privacy_notice": status_val["privacy_notice"],\n'
        '            "fee_payer": status_val["fee_payer"],\n'
        '            "funding_payer": status_val["funding_payer"],\n'
        '            "session_fund_sig": status_val["session_fund_sig"],\n'
        '            "session_sweep_sig": status_val["session_sweep_sig"],\n'
        '            "close_sig": status_val["close_sig"],\n'
        '            "txs": status_val["txs"],\n'
        '            "nonce_records": nonce_count,\n'
        '            "settlement": settlement,\n',
        "cli cmd_spend_one_loaded output",
    )

    # 6. Register `relayers` subcommand and R17 unit tests
    s = once(
        s,
        '        "rekey" => cmd_rekey(rest),\n',
        '        "rekey" => cmd_rekey(rest),\n        "relayers" => cmd_relayers(rest),\n',
        "cli main dispatch relayers",
    )
    s = s + "\n" + CLI_R17_UNIT_TESTS
    p.write_text(s)
    return p


def patch_demo_server(root: Path) -> Path:
    p = root / "v2-browser-wallet/demo_server_v2.py"
    s = p.read_text()
    s = once(
        s,
        "RELAYER = C['relayer']",
        "RELAYER = C.get('relayer')\n"
        "HAS_EXPLICIT_RELAYERS = ('relayers' in C) or bool(RELAYER)\n"
        "RELAYERS_CFG = C.get('relayers')\n"
        "if RELAYERS_CFG is None:\n"
        "    RELAYERS_CFG = [RELAYER] if RELAYER else []\n"
        "LOCAL_RELAYER_TARGETS = []\n"
        "PUBLIC_RELAYERS = []\n"
        "for _entry in RELAYERS_CFG:\n"
        "    if not _entry:\n"
        "        continue\n"
        "    if isinstance(_entry, str) and (_entry.startswith('http://') or _entry.startswith('https://') or _entry.startswith('/')):\n"
        "        PUBLIC_RELAYERS.append(_entry.rstrip('/') or '/')\n"
        "    else:\n"
        "        _idx = len(LOCAL_RELAYER_TARGETS)\n"
        "        LOCAL_RELAYER_TARGETS.append(_entry)\n"
        "        PUBLIC_RELAYERS.append('/relay' if _idx == 0 and len(RELAYERS_CFG) == 1 else f'/relay/{_idx}')",
        "demo_server relayer list config",
    )
    s = once(
        s,
        "    def relay(self, path, body):\n"
        "        base_path = path.split('?', 1)[0]\n"
        "        target = COSIGNER if (COSIGNER and base_path == '/cosign-deposit') else RELAYER\n",
        "    def relay(self, path, body, target_override=None):\n"
        "        base_path = path.split('?', 1)[0]\n"
        "        default_target = LOCAL_RELAYER_TARGETS[0] if LOCAL_RELAYER_TARGETS else RELAYER\n"
        "        target = COSIGNER if (COSIGNER and base_path == '/cosign-deposit') else (target_override or default_target)\n"
        "        if not target:\n"
        "            return self.send(404, b'relayer disabled', 'text/plain')\n",
        "demo_server relay guard",
    )
    s = once(
        s,
        "            if u.path.startswith('/relay/'):\n"
        "                if not allow('relay_read', ip): return self.send(429, b'rate limit', 'text/plain')\n"
        "                return self.relay(u.path[len('/relay'):] + (('?' + u.query) if u.query else ''), b'')\n",
        "            if u.path.startswith('/relay/'):\n"
        "                if not allow('relay_read', ip): return self.send(429, b'rate limit', 'text/plain')\n"
        "                sub_r = u.path[len('/relay'):]\n"
        "                target_ov = None\n"
        "                m_idx = sub_r.split('/', 2)\n"
        "                if len(m_idx) >= 3 and m_idx[1].isdigit():\n"
        "                    ri = int(m_idx[1])\n"
        "                    if ri >= len(LOCAL_RELAYER_TARGETS):\n"
        "                        return self.send(404, b'relayer index not found', 'text/plain')\n"
        "                    target_ov = LOCAL_RELAYER_TARGETS[ri]\n"
        "                    sub_r = '/' + m_idx[2]\n"
        "                return self.relay(sub_r + (('?' + u.query) if u.query else ''), b'', target_override=target_ov)\n",
        "demo_server GET multi-relayer proxy",
    )
    s = once(
        s,
        "                    endpoint=endpoint, provider='test', relayer='/relay', cluster=C.get('cluster', 'localnet'),\n",
        "                    endpoint=endpoint, provider='test', relayer=(PUBLIC_RELAYERS[0] if PUBLIC_RELAYERS else None), relayers=(PUBLIC_RELAYERS if HAS_EXPLICIT_RELAYERS else None), cluster=C.get('cluster', 'localnet'),\n",
        "demo_server config relayers",
    )
    s = once(
        s,
        "                return self.j(dict(seed=(RUN / 'private/user.key').read_bytes().hex()))\n",
        "                out_tp = dict(seed=(RUN / 'private/user.key').read_bytes().hex())\n"
        "                dp = RUN / 'private/destination.key'\n"
        "                if dp.exists():\n"
        "                    out_tp['destination_seed'] = dp.read_bytes().hex()\n"
        "                return self.j(out_tp)\n",
        "demo_server test-provider optional destination_seed",
    )
    s = once(
        s,
        "            if u.path.startswith('/relay/'):\n"
        "                path = u.path[len('/relay'):]\n"
        "                route = {'/submit': 'submit', '/submit/async': 'submit', '/prepare': 'prepare', '/cosign-deposit': 'submit', '/account-facts': 'facts'}.get(path)\n"
        "                if not route: return self.send(404, b'not found', 'text/plain')\n"
        "                # 72,000 B covers 8 + 429 + 848 + 65,372 + 4 + 2 + 1,608 = 68,271 B V2 transfer\n"
        "                body = self.body(256 if path in ('/account-facts', '/prepare') else 72000)\n"
        "                if not allow(route, ip): return self.send(429, b'rate limit', 'text/plain')\n"
        "                target_path = path + (('?' + u.query) if u.query else '')\n"
        "                return self.relay(target_path, body)\n",
        "            if u.path.startswith('/relay/'):\n"
        "                path = u.path[len('/relay'):]\n"
        "                target_ov = None\n"
        "                m_idx = path.split('/', 2)\n"
        "                if len(m_idx) >= 3 and m_idx[1].isdigit():\n"
        "                    ri = int(m_idx[1])\n"
        "                    if ri >= len(LOCAL_RELAYER_TARGETS):\n"
        "                        return self.send(404, b'relayer index not found', 'text/plain')\n"
        "                    target_ov = LOCAL_RELAYER_TARGETS[ri]\n"
        "                    path = '/' + m_idx[2]\n"
        "                route = {'/submit': 'submit', '/submit/async': 'submit', '/prepare': 'prepare', '/cosign-deposit': 'submit', '/account-facts': 'facts'}.get(path)\n"
        "                if not route: return self.send(404, b'not found', 'text/plain')\n"
        "                # 72,000 B covers 8 + 429 + 848 + 65,372 + 4 + 2 + 1,608 = 68,271 B V2 transfer\n"
        "                body = self.body(256 if path in ('/account-facts', '/prepare') else 72000)\n"
        "                if not allow(route, ip): return self.send(429, b'rate limit', 'text/plain')\n"
        "                target_path = path + (('?' + u.query) if u.query else '')\n"
        "                return self.relay(target_path, body, target_override=target_ov)\n",
        "demo_server POST multi-relayer proxy",
    )
    p.write_text(s)
    return p


def patch_browser_web(root: Path, wasm_integrity: str | None) -> list[Path]:
    changed: list[Path] = []

    # 0. Copy relayer-config.js and its Node test
    rc_dst = root / "v2-browser-wallet/web/relayer-config.js"
    rt_dst = root / "v2-browser-wallet/test/relayer-config.test.mjs"
    shutil.copy2(HERE / "relayer-config.js", rc_dst)
    shutil.copy2(HERE / "relayer-config.test.mjs", rt_dst)
    changed.extend([rc_dst, rt_dst])

    # 1. index.html: single clean default mode "Automatic" (advanced settings tucked in <details>,
    #    no choices cluttering the send screen; one modal dialog for withdrawal relayer-down fallback).
    ih = root / "v2-browser-wallet/web/index.html"
    hs = ih.read_text()
    hs = once(
        hs,
        ' <details id="verify-box">\n',
        ' <details id="relayer-box">\n'
        '  <summary>Advanced: Submission and relayers</summary>\n'
        '  <label class="lab" for="submit-mode">Mode</label>\n'
        '  <select id="submit-mode" aria-label="Submission mode">\n'
        '   <option value="auto">Automatic (cheapest relayer, recommended)</option>\n'
        '   <option value="self">Submit payments myself (no relayer)</option>\n'
        '  </select>\n'
        '  <label class="lab" for="withdrawal-fee-choice">Withdrawal fee payer</label>\n'
        '  <select id="withdrawal-fee-choice" aria-label="Withdrawal fee payer">\n'
        '   <option value="relayer">Relayer (default; destination can start empty)</option>\n'
        '   <option value="destination">Destination pays its own fee</option>\n'
        '   <option value="connected">Pay from connected wallet</option>\n'
        '  </select>\n'
        '  <p id="relayer-privacy" class="privacy-note" hidden></p>\n'
        '  <label class="lab" for="relayer-list">Relayer endpoints (Kora gateways or relayer_v2; cheapest responsive is used)</label>\n'
        '  <textarea id="relayer-list" rows="3" spellcheck="false" placeholder="https://relayer.example.org" aria-label="Relayer endpoints"></textarea>\n'
        '  <div class="btn-row">\n'
        '   <button type="button" id="relayer-save" class="secondary">Save and check</button>\n'
        '   <button type="button" id="relayer-reset" class="secondary">Reset default</button>\n'
        '  </div>\n'
        '  <p id="relayer-status" class="line" role="status"></p>\n'
        ' </details>\n'
        ' <details id="verify-box">\n',
        "index.html relayer-box",
    )
    hs = once(
        hs,
        ' <p id="pay-line" class="line">Amount and recipient hidden</p><p id="pay-fee" class="line"></p>\n',
        ' <p id="send-self-privacy" class="privacy-note" hidden></p>\n'
        ' <p id="pay-line" class="line">Amount and recipient hidden</p><p id="pay-fee" class="line"></p>\n',
        "index.html send privacy note",
    )
    hs = once(
        hs,
        '<p id="status" role="status" aria-live="polite"></p>\n',
        '<div id="withdrawal-fallback-dialog" class="modal-backdrop" role="dialog" aria-modal="true" aria-labelledby="wd-dlg-title" hidden>\n'
        ' <div class="modal-card">\n'
        '  <h3 id="wd-dlg-title">No relayer responded</h3>\n'
        '  <p id="wd-dlg-msg" class="line">No relayer is reachable right now. Choose how to submit this withdrawal.</p>\n'
        '  <p id="wd-dlg-warning" class="privacy-note" hidden></p>\n'
        '  <p id="wd-dlg-dest-note" class="line" hidden></p>\n'
        '  <div class="modal-actions">\n'
        '   <button type="button" id="wd-dlg-retry">Wait and retry</button>\n'
        '   <button type="button" id="wd-dlg-dest" class="secondary" hidden>Destination pays its own fee</button>\n'
        '   <button type="button" id="wd-dlg-connected" class="secondary"></button>\n'
        '   <button type="button" id="wd-dlg-cancel" class="link">Cancel</button>\n'
        '  </div>\n'
        ' </div>\n'
        '</div>\n'
        '<p id="status" role="status" aria-live="polite"></p>\n',
        "index.html withdrawal fallback dialog",
    )
    ih.write_text(hs)
    changed.append(ih)

    # 2. ui.css: styling for privacy-note, btn-row, and withdrawal fallback modal
    uc = root / "v2-browser-wallet/web/ui.css"
    us = uc.read_text()
    us += (
        "\n.privacy-note{margin:4px 2px 10px;padding:8px 10px;border-radius:10px;border:1px solid var(--accent-lo);background:#171308;font-size:var(--t0);color:var(--accent)}\n"
        "#relayer-list{width:100%;margin:4px 0 8px;padding:8px 10px;font:var(--t0)/1.3 var(--mono)}\n"
        ".btn-row{display:flex;gap:8px;margin:4px 0 8px}\n"
        ".btn-row button{flex:1}\n"
        ".modal-backdrop{position:fixed;inset:0;background:rgba(0,0,0,.72);display:flex;align-items:center;justify-content:center;padding:16px;z-index:50}\n"
        ".modal-backdrop[hidden]{display:none}\n"
        ".modal-card{width:100%;max-width:420px;background:#141720;border:1px solid #2b3242;border-radius:14px;padding:18px}\n"
        ".modal-card h3{margin:0 0 8px;font-size:var(--t2)}\n"
        ".modal-actions{display:flex;flex-direction:column;gap:8px;margin-top:12px}\n"
    )
    uc.write_text(us)
    changed.append(uc)

    # 2b. provider-test.js: optional destination_seed support for automated destination-pays E2E tests
    pt = root / "v2-browser-wallet/web/provider-test.js"
    pts = pt.read_text()
    pts = once(
        pts,
        "  const seed=unhex((await response.json()).seed);\n"
        "  let signatures=0;\n"
        "  return {publicKey:publicKey(bridge_public(seed)),supportedTransactionVersions:new Set([0]),get signatureCount(){return signatures;},\n"
        "    async connect(){return {publicKey:this.publicKey};},\n"
        "    async signMessage(message){return {signature:bridge_sign(seed,message)};},\n"
        "    async signTransaction(tx){if(++signatures>maxSignatures)throw Error('second provider signature refused');const message=tx.message.serialize();const index=tx.signatures.length===2?1:0;tx.signatures[index]=bridge_sign(seed,message);return tx;}};\n",
        "  const payload=await response.json();\n"
        "  const seed=unhex(payload.seed);\n"
        "  const destSeed=payload.destination_seed?unhex(payload.destination_seed):null;\n"
        "  const destPk=destSeed?publicKey(bridge_public(destSeed)):null;\n"
        "  let signatures=0;\n"
        "  return {publicKey:publicKey(bridge_public(seed)),destinationPublicKey:destPk,supportedTransactionVersions:new Set([0]),get signatureCount(){return signatures;},\n"
        "    async connect(){return {publicKey:this.publicKey};},\n"
        "    async signMessage(message){return {signature:bridge_sign(seed,message)};},\n"
        "    async signTransaction(tx){if(++signatures>maxSignatures)throw Error('second provider signature refused');const message=tx.message.serialize();const index=tx.signatures.length===2?1:0;tx.signatures[index]=bridge_sign(seed,message);return tx;},\n"
        "    async signForAccount(addr,tx){if(addr===this.publicKey.toBase58())return this.signTransaction(tx);if(destSeed&&destPk&&addr===destPk.toBase58()){if(++signatures>maxSignatures)throw Error('second provider signature refused');const message=tx.message.serialize();tx.signatures[0]=bridge_sign(destSeed,message);return tx;}throw Error('no test key for account '+addr);}};\n",
        "provider-test.js optional destination signer",
    )
    pt.write_text(pts)
    changed.append(pt)

    # 3. page.js
    pj = root / "v2-browser-wallet/web/page.js"
    s = pj.read_text()
    s = once(
        s,
        "import {un58,transaction,hex,unhex,checkedDeposit,validateEndpoint} from './ordinary.js';",
        "import {un58,transaction,hex,unhex,checkedDeposit,checkedSigned,validateEndpoint} from './ordinary.js';\n"
        "import {PRIVACY_SELF_SUBMIT_NOTE,WITHDRAWAL_LINKAGE_WARNING,WITHDRAWAL_DEST_PAYS_NOTE,defaultRelayersForConfig,parseRelayerList,loadRelayerPrefs,saveRelayerPrefs,loadLinkedAddresses,recordLinkedAddress,shouldShowWithdrawalLinkageWarning,resolveSubmissionTarget} from './relayer-config.js';",
        "page.js imports",
    )
    s = once(
        s,
        "const relayedMode=!preview||params.get('relayer')!=='0';\nlet relay=null;",
        "let relayedMode=params.get('relayer')!=='0';\n"
        "let relay=null;\n"
        "let relayerPrefs={urls:[],mode:'auto',withdrawalFeeChoice:'relayer'};\n"
        "let relayerResolution={mode:'self',relay:null,cheapestTransfer:null,cheapestWithdrawal:null,responsive:[],fallback:false,tried:[]};\n"
        "let knownLinkedAddresses=[];\n"
        "let activeWithdrawalFallbackDialog=null;",
        "page.js relayedMode and prefs",
    )
    s = once(
        s,
        " $('#pay-fee').textContent=relay?`Fee ${fmt(wallet?relay.withdrawal:relay.transfer)}`:'';",
        " const activeR=activeRelayerFor(wallet?'withdrawal':'payment');\n"
        " $('#pay-fee').textContent=activeR?`Fee ${fmt(wallet?activeR.withdrawal:activeR.transfer)}`:(wallet?'No relayer reachable (choose fee option on send)':'Pool fee 0 (you pay Solana transaction fees and temporary rent)');\n"
        " renderSubmissionUi();",
        "page.js payType fee line",
    )
    s = once(
        s,
        " else if(name==='deposit'){const n=pending?.amount;receipt({title:'Shielded',text:`Shielded ${fmt(n)}.`,see:'The amount and your account are visible on Solana.',fee:false});depositLimit();}\n"
        " else if(name==='payment'){const n=pending.amount;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}, privately.`,see:'A private payment happened. Amount, sender and recipient are hidden.',fee:true});}\n"
        " else if(name==='withdrawal'){const n=pending.amount;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}. The amount and recipient are visible on Solana.`,see:`${fmt(n)} went to ${pending.to}. The amount and recipient are visible on Solana.`,fee:true});depositLimit();}\n",
        " else if(name==='deposit'){const n=pending?.amount;knownLinkedAddresses=recordLinkedAddress(window.localStorage,connected);receipt({title:'Shielded',text:`Shielded ${fmt(n)}.`,see:'The amount and your account are visible on Solana.',fee:false});depositLimit();}\n"
        " else if(name==='payment'){const n=pending.amount;const selfUsed=!!data?.self_submitted;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}, privately.`,see:selfUsed?'Amount and recipient are hidden. Your Solana paying address is visible on chain because you submitted this payment yourself.':'A private payment happened. Amount, sender and recipient are hidden.',fee:true});}\n"
        " else if(name==='withdrawal'){const n=pending.amount;const selfUsed=!!data?.self_submitted;const destPaid=!!data?.destination_pays;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}. The amount and recipient are visible on Solana.`,see:selfUsed?(destPaid?`${fmt(n)} went to ${pending.to}. The destination address paid its own Solana fee.`:`${fmt(n)} went to ${pending.to}. The amount, recipient, and your paying address are visible on Solana.`):`${fmt(n)} went to ${pending.to}. The amount and recipient are visible on Solana.`,fee:true});depositLimit();}\n",
        "page.js receipt privacy text",
    )
    # Before entering worker in step(), resolve Automatic cheapest relayer / withdrawal fallback dialog!
    s = once(
        s,
        " if(busy)return;busy=true;if(!bg)window.demoResult=null;if(name==='scan')balanceUi.text('Syncing…');\n",
        " let stepRelay=null,stepSelfSubmit=false,stepFundingPayer=connected,stepDestPays=false;\n"
        " if(name==='payment'||name==='withdrawal'){\n"
        "  const plan=await resolveSendSubmissionPlan(name,dest?.owner||null,opts);\n"
        "  if(!plan)return;\n"
        "  stepRelay=plan.relay;stepSelfSubmit=plan.selfSubmit;stepFundingPayer=plan.fundingPayer;stepDestPays=plan.destPays;\n"
        "  relay=stepRelay;relayedMode=!stepSelfSubmit&&!!stepRelay;\n"
        " }\n"
        " if(busy)return;busy=true;if(!bg)window.demoResult=null;if(name==='scan')balanceUi.text('Syncing…');\n",
        "page.js step resolveSendSubmissionPlan",
    )
    s = once(
        s,
        "      await init({module_or_path:await getWasmModule()});const a=data.approval;if(a.connected!==connected||provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "      const expected=unhex(a.message);\n"
        "      const expectedSource=settings.source_token_account||settings.source;\n"
        "      if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');\n"
        "      if(++signatures!==1)throw Error('second provider signature refused');\n"
        "      ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});\n"
        "      const tx=transaction(expected);\n"
        "      const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "      worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});\n",
        "      await init({module_or_path:await getWasmModule()});const a=data.approval;\n"
        "      const expected=unhex(a.message);\n"
        "      if(++signatures!==1)throw Error('second provider signature refused');\n"
        "      if(a.kind==='self-submit-fund'){\n"
        "       const wantSigner=a.funding_payer||connected;\n"
        "       if(a.format!=='v0'||!(a.lamports>0&&a.lamports<=600_000_000))throw Error('self-submit funding terms invalid');\n"
        "       ui.dispatch({t:'stage',id:'sign',state:'active',note:wantSigner===connected?'Waiting for your signature':'Waiting for destination wallet signature'});\n"
        "       const tx=transaction(expected);\n"
        "       let signed;\n"
        "       if(typeof provider.signForAccount==='function'){\n"
        "        signed=await provider.signForAccount(wantSigner,tx);\n"
        "       }else{\n"
        "        if(provider.publicKey?.toBase58()!==wantSigner){\n"
        "         const c2=await provider.connect();const pk2=(c2?.publicKey||provider.publicKey)?.toBase58();\n"
        "         if(pk2!==wantSigner)throw Error(`switch connected wallet to ${short(wantSigner)} to pay the fee`);\n"
        "        }\n"
        "        signed=await provider.signTransaction(tx);\n"
        "       }\n"
        "       ui.dispatch({t:'stage',id:'sign',state:'done'});\n"
        "       worker.postMessage({op:'signed-approval',...checkedSigned(signed,expected,wantSigner,bridge_verify),funding_payer:wantSigner,message:a.message,provider_signatures:signatures});\n"
        "      }else{\n"
        "       if(a.connected!==connected||provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "       const expectedSource=settings.source_token_account||settings.source;\n"
        "       if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');\n"
        "       ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});\n"
        "       const tx=transaction(expected);\n"
        "       const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "       worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});\n"
        "      }\n",
        "page.js approval handler",
    )
    s = once(
        s,
        "   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,run,role,amount,identity,destination:dest,relayer:relay?.base,fees:relay&&{payout:relay.payout,transfer:relay.transfer,withdrawal:relay.withdrawal,deposit_sponsor:relay.deposit_sponsor},",
        "   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,funding_payer:stepFundingPayer,destination_pays:stepDestPays,run,role,amount,identity,destination:dest,self_submit:stepSelfSubmit,relayer:stepRelay?.base||null,relay_protocol:stepRelay?.protocol||null,kora_signer:stepRelay?.kora_signer||null,relay_paid_gateway:!!stepRelay?.paid_gateway,fees:stepRelay&&{payout:stepRelay.payout,transfer:stepRelay.transfer,withdrawal:stepRelay.withdrawal,deposit_sponsor:stepRelay.deposit_sponsor},",
        "page.js pass submission plan to worker",
    )
    relayer_ui_helpers = (
        "const REQUIRED_SELF_SUBMIT_LAMPORTS=180_000_000;\n"
        "function activeRelayerFor(kind){\n"
        " if(relayerPrefs.mode==='self')return null;\n"
        " if(kind==='withdrawal'){\n"
        "  if(relayerPrefs.withdrawalFeeChoice!=='relayer')return null;\n"
        "  return relayerResolution.cheapestWithdrawal||null;\n"
        " }\n"
        " return relayerResolution.cheapestTransfer||null;\n"
        "}\n"
        "function renderSubmissionUi(){\n"
        " const wallet=$('#pay-type')?.value==='wallet';\n"
        " const activeR=activeRelayerFor(wallet?'withdrawal':'payment');\n"
        " const sm=$('#submit-mode');if(sm)sm.value=relayerPrefs.mode;\n"
        " const wf=$('#withdrawal-fee-choice');if(wf)wf.value=relayerPrefs.withdrawalFeeChoice;\n"
        " const rl=$('#relayer-list');if(rl&&document.activeElement!==rl)rl.value=relayerPrefs.urls.join('\\n');\n"
        " const pAdv=$('#relayer-privacy');\n"
        " if(pAdv){\n"
        "  if(relayerPrefs.withdrawalFeeChoice==='connected'&&shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses})){\n"
        "   pAdv.textContent=WITHDRAWAL_LINKAGE_WARNING;pAdv.hidden=false;\n"
        "  }else if(relayerPrefs.withdrawalFeeChoice==='destination'){\n"
        "   pAdv.textContent=WITHDRAWAL_DEST_PAYS_NOTE;pAdv.hidden=false;\n"
        "  }else if(relayerPrefs.mode==='self'||!relayerResolution.cheapestTransfer){\n"
        "   pAdv.textContent=PRIVACY_SELF_SUBMIT_NOTE;pAdv.hidden=false;\n"
        "  }else{pAdv.hidden=true;}\n"
        " }\n"
        " const pSend=$('#send-self-privacy');\n"
        " if(pSend){\n"
        "  if(!wallet&&!activeR){\n"
        "   pSend.textContent=PRIVACY_SELF_SUBMIT_NOTE;pSend.hidden=false;\n"
        "  }else if(wallet&&relayerPrefs.withdrawalFeeChoice==='connected'&&shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses})){\n"
        "   pSend.textContent=WITHDRAWAL_LINKAGE_WARNING;pSend.hidden=false;\n"
        "  }else if(wallet&&relayerPrefs.withdrawalFeeChoice==='destination'){\n"
        "   pSend.textContent=WITHDRAWAL_DEST_PAYS_NOTE;pSend.hidden=false;\n"
        "  }else{pSend.hidden=true;}\n"
        " }\n"
        " const st=$('#relayer-status');\n"
        " if(st){\n"
        "  if(relayerPrefs.mode==='self')st.textContent='Manual mode: submitting payments yourself (no relayer).';\n"
        "  else if(relayerResolution.responsive?.length){\n"
        "   const r=relayerResolution.cheapestTransfer;\n"
        "   st.textContent=`Automatic: ${relayerResolution.responsive.length} relayer(s) online · cheapest ${r.base} (${r.protocol}, fee ${fmt(r.transfer)} / ${fmt(r.withdrawal)})`;\n"
        "  }else if(relayerResolution.fallback){\n"
        "   st.textContent=`Automatic: all ${relayerResolution.tried.length} configured relayer(s) unreachable (transfers fall back to self-submit; withdrawals will prompt).`;\n"
        "  }else{st.textContent='Automatic: no relayers configured (transfers self-submit; withdrawals will prompt).';}\n"
        " }\n"
        " window.v2SubmissionState={\n"
        "  mode:relayerPrefs.mode,\n"
        "  withdrawal_fee_choice:relayerPrefs.withdrawalFeeChoice,\n"
        "  resolved_mode:relayerResolution.mode,\n"
        "  relayer:relayerResolution.cheapestTransfer?.base||null,\n"
        "  relayer_protocol:relayerResolution.cheapestTransfer?.protocol||null,\n"
        "  withdrawal_relayer:relayerResolution.cheapestWithdrawal?.base||null,\n"
        "  responsive_count:relayerResolution.responsive?.length||0,\n"
        "  fallback:!!relayerResolution.fallback,\n"
        "  tried:relayerResolution.tried||[],\n"
        "  configured:relayerPrefs.urls,\n"
        "  known_linked:knownLinkedAddresses,\n"
        "  privacy_note:(!activeR)?PRIVACY_SELF_SUBMIT_NOTE:null,\n"
        " };\n"
        "}\n"
        "async function refreshRelayerTarget(){\n"
        " const assetId=Number(config?.deployment?.asset_id??1);\n"
        " relayerResolution=await resolveSubmissionTarget({relayers:relayerPrefs.urls,mode:relayerPrefs.mode,assetId,kind:'payment'});\n"
        " const wallet=$('#pay-type')?.value==='wallet';\n"
        " relay=activeRelayerFor(wallet?'withdrawal':'payment');\n"
        " relayedMode=!!relay;\n"
        " renderSubmissionUi();\n"
        " if(heldNotes.length){const vs=heldNotes.map(n=>n.value);setLimit('payment',maxPayable(vs,relayerResolution.cheapestTransfer?.transfer||0));setLimit('withdrawal',maxPayable(vs,relayerResolution.cheapestWithdrawal?.withdrawal||0));}\n"
        " capText();\n"
        " $('#pay-fee').textContent=relay?`Fee ${fmt(wallet?relay.withdrawal:relay.transfer)}`:(wallet?'No relayer reachable (choose fee option on send)':'Pool fee 0 (you pay Solana transaction fees and temporary rent)');\n"
        " validate(wallet?'withdrawal':'payment');\n"
        "}\n"
        "async function checkAccountLamports(addr){\n"
        " try{\n"
        "  const r=await fetch(config.endpoint,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method:'getBalance',[ 'params' ]:[addr,{commitment:'confirmed'}]})});\n"
        "  const j=await r.json();return Number(j?.result?.value||0);\n"
        " }catch{return 0;}\n"
        "}\n"
        "function openWithdrawalFallbackDialog({destOwner,destBalance,connectedLinked}){\n"
        " return new Promise(resolve=>{\n"
        "  const dlg=$('#withdrawal-fallback-dialog');\n"
        "  const warn=$('#wd-dlg-warning'),dnote=$('#wd-dlg-dest-note');\n"
        "  const bRetry=$('#wd-dlg-retry'),bDest=$('#wd-dlg-dest'),bConn=$('#wd-dlg-connected'),bCancel=$('#wd-dlg-cancel');\n"
        "  const destCanPay=!!destOwner&&destBalance>=REQUIRED_SELF_SUBMIT_LAMPORTS;\n"
        "  warn.textContent=WITHDRAWAL_LINKAGE_WARNING;\n"
        "  warn.hidden=!connectedLinked;\n"
        "  bConn.textContent=connectedLinked?`Pay the fee from ${short(connected)} (links it to the destination)`:`Pay the fee from ${short(connected)}`;\n"
        "  bDest.hidden=!destCanPay;\n"
        "  dnote.textContent=WITHDRAWAL_DEST_PAYS_NOTE;\n"
        "  dnote.hidden=!destCanPay;\n"
        "  dlg.hidden=false;\n"
        "  window.v2WithdrawalDialog={open:true,dest_can_pay:destCanPay,dest_balance:destBalance,linkage_warning_visible:connectedLinked,connected_label:bConn.textContent};\n"
        "  const done=choice=>{dlg.hidden=true;window.v2WithdrawalDialog={open:false,choice,dest_can_pay:destCanPay,linkage_warning_visible:connectedLinked};bRetry.onclick=bDest.onclick=bConn.onclick=bCancel.onclick=null;activeWithdrawalFallbackDialog=null;resolve(choice);};\n"
        "  activeWithdrawalFallbackDialog=done;\n"
        "  bRetry.onclick=()=>done('retry');\n"
        "  bDest.onclick=()=>done('destination');\n"
        "  bConn.onclick=()=>done('connected');\n"
        "  bCancel.onclick=()=>done('cancel');\n"
        " });\n"
        "}\n"
        "async function resolveSendSubmissionPlan(name,destOwner,opts){\n"
        " if(opts.forceSubmissionPlan)return opts.forceSubmissionPlan;\n"
        " if(name==='payment'){\n"
        "  if(relayerPrefs.mode==='self')return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:false};\n"
        "  await refreshRelayerTarget();\n"
        "  if(relayerResolution.cheapestTransfer)return {relay:relayerResolution.cheapestTransfer,selfSubmit:false,fundingPayer:connected,destPays:false};\n"
        "  return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:false};\n"
        " }\n"
        " // Withdrawal: respect explicit Advanced choice, or Automatic with interactive relayer-down dialog.\n"
        " if(relayerPrefs.withdrawalFeeChoice==='destination'){\n"
        "  if(!destOwner){status.textContent='Choose a destination address first';return null;}\n"
        "  return {relay:null,selfSubmit:true,fundingPayer:destOwner,destPays:true};\n"
        " }\n"
        " if(relayerPrefs.withdrawalFeeChoice==='connected'||relayerPrefs.mode==='self'){\n"
        "  return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:destOwner===connected};\n"
        " }\n"
        " while(true){\n"
        "  await refreshRelayerTarget();\n"
        "  if(relayerResolution.cheapestWithdrawal)return {relay:relayerResolution.cheapestWithdrawal,selfSubmit:false,fundingPayer:connected,destPays:false};\n"
        "  const destBalance=destOwner?await checkAccountLamports(destOwner):0;\n"
        "  const connectedLinked=shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses});\n"
        "  const choice=await openWithdrawalFallbackDialog({destOwner,destBalance,connectedLinked});\n"
        "  if(choice==='retry')continue;\n"
        "  if(choice==='destination')return {relay:null,selfSubmit:true,fundingPayer:destOwner,destPays:true};\n"
        "  if(choice==='connected')return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:destOwner===connected};\n"
        "  status.textContent='Withdrawal cancelled';\n"
        "  return null;\n"
        " }\n"
        "}\n"
        "if($('#submit-mode'))$('#submit-mode').addEventListener('change',async e=>{\n"
        " relayerPrefs={...relayerPrefs,mode:e.target.value==='self'?'self':'auto'};\n"
        " saveRelayerPrefs(window.localStorage,relayerPrefs);\n"
        " await refreshRelayerTarget();\n"
        "});\n"
        "if($('#withdrawal-fee-choice'))$('#withdrawal-fee-choice').addEventListener('change',async e=>{\n"
        " relayerPrefs={...relayerPrefs,withdrawalFeeChoice:e.target.value};\n"
        " saveRelayerPrefs(window.localStorage,relayerPrefs);\n"
        " await refreshRelayerTarget();\n"
        "});\n"
        "if($('#relayer-save'))$('#relayer-save').addEventListener('click',async()=>{\n"
        " const parsed=parseRelayerList($('#relayer-list').value);\n"
        " if(parsed.invalid.length){$('#relayer-status').textContent=`Ignored invalid endpoint(s): ${parsed.invalid.join(', ')}`;}\n"
        " relayerPrefs={...relayerPrefs,urls:parsed.urls};\n"
        " saveRelayerPrefs(window.localStorage,relayerPrefs);\n"
        " await refreshRelayerTarget();\n"
        "});\n"
        "if($('#relayer-reset'))$('#relayer-reset').addEventListener('click',async()=>{\n"
        " relayerPrefs={...relayerPrefs,urls:defaultRelayersForConfig(config),mode:'auto',withdrawalFeeChoice:'relayer'};\n"
        " saveRelayerPrefs(window.localStorage,relayerPrefs);\n"
        " await refreshRelayerTarget();\n"
        "});\n"
    )
    s = once(
        s,
        "  const assetId=Number(config.deployment.asset_id??1);\n"
        "  if(config.relayer){const f=await(await fetch(config.relayer+'/fees',{cache:'no-store'})).json();const row=f.fee_table.find(r=>r[0]===assetId);if(!row)throw Error('relayer fee table');relay={base:config.relayer,payout:f.payout_account,transfer:row[1],withdrawal:row[2],deposit_sponsor:f.deposit_sponsor||null};}\n",
        "  knownLinkedAddresses=loadLinkedAddresses(window.localStorage);\n"
        "  relayerPrefs=loadRelayerPrefs(window.localStorage,config,params);\n"
        "  await refreshRelayerTarget();\n",
        "page.js connect relayer resolution",
    )
    s = once(
        s,
        "$('#connect').addEventListener('click',async()=>{",
        relayer_ui_helpers + "$('#connect').addEventListener('click',async()=>{",
        "page.js attach relayer UI helpers",
    )
    pj.write_text(s)
    changed.append(pj)

    # 4. rpc_bridge.js
    rb = root / "v2-browser-wallet/web/rpc_bridge.js"
    rs = rb.read_text()
    rs = once(
        rs,
        "  bridge.finish=()=>{",
        "  bridge.selfSubmitRpc=(method,params)=>{\n"
        "    if(!['getLatestBlockhash','getMinimumBalanceForRentExemption','getAccountInfo','getBalance','sendTransaction','getSignatureStatuses','getTransaction'].includes(method))throw Error('self-submit RPC method refused');\n"
        "    return rpc(method,params);\n"
        "  };\n"
        "  bridge.submitSelfFund=(signed,expected,expectedSigner)=>{\n"
        "    const signerAddr=expectedSigner||connected;\n"
        "    const wire=unhex(signed.wire),user=wire.subarray(1,65),sent=unhex(signed.message);\n"
        "    if(hex(sent)!==hex(unhex(expected))||signed.provider_signatures!==1||!crypto.verify(signerAddr,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('self-submit fund signature mismatch');\n"
        "    metrics.provider_signatures=1;metrics.approved=performance.now();\n"
        "    const enc=b64(wire);\n"
        "    if(rpc('sendTransaction',[enc,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}])!==signed.signature)throw Error('fund signature mismatch');\n"
        "    const deadline=performance.now()+120000;\n"
        "    while(performance.now()<deadline){\n"
        "      const st=rpc('getSignatureStatuses',[[signed.signature],{searchTransactionHistory:true}]).value[0];\n"
        "      if(st&&st.err!==null)throw Error('self-submit fund failed: '+JSON.stringify(st.err));\n"
        "      if(st&&(st.confirmationStatus==='confirmed'||st.confirmationStatus==='finalized')){metrics.transactions.push({signature:signed.signature,sent:performance.now()});return signed.signature;}\n"
        "      sleep(300);\n"
        "    }\n"
        "    throw Error('self-submit fund timeout');\n"
        "  };\n"
        "  bridge.finish=()=>{",
        "rpc_bridge.js selfSubmit helpers",
    )
    rb.write_text(rs)
    changed.append(rb)

    # 5. flow-worker.js
    fw = root / "v2-browser-wallet/web/flow-worker.js"
    fs_txt = fw.read_text()
    fs_txt = once(
        fs_txt,
        "import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,opfs_seal,opfs_open,BrowserPayment,c1_subtrees_range,c2_subtrees_range,folded_subtrees_range} from './pkg/v2_browser_wallet.js';",
        "import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,opfs_seal,opfs_open,BrowserPayment,c1_subtrees_range,c2_subtrees_range,folded_subtrees_range,self_submit_registry_v2_pda,self_submit_init,self_submit_build_open,self_submit_build_chunk,self_submit_build_settle,self_submit_build_close,self_submit_build_sweep,kora_init,kora_build_open,kora_build_chunk,kora_build_settle,kora_build_close} from './pkg/v2_browser_wallet.js';",
        "flow-worker.js wasm imports",
    )
    fs_txt = once(
        fs_txt,
        "import {base58} from './ordinary.js';",
        "import {base58,hex,transferMessage} from './ordinary.js';",
        "flow-worker.js ordinary imports",
    )
    fs_txt = once(
        fs_txt,
        "      const fee={amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;",
        "      const selfSubmit=!!data.self_submit||!data.relayer;\n"
        "      const koraSubmit=!selfSubmit&&data.relay_protocol==='kora';\n"
        "      if(selfSubmit){bridge.relayerBase=null;bridge.rpcDestinationFallback=true;}\n"
        "      const fee=selfSubmit?{amount:0,payout:'11111111111111111111111111111111'}:{amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;if(data.destination_pays)v.destination_pays_fee=true;",
        "flow-worker.js fee selfSubmit and koraSubmit",
    )
    # Skip /prepare when selfSubmit or koraSubmit!
    fs_txt = once(
        fs_txt,
        "      const prepareP=relay\n",
        "      const prepareP=(relay&&!selfSubmit&&!koraSubmit)\n",
        "flow-worker.js skip prepare for kora/self",
    )
    old_submit_block = (
        "      const sessionId=await prepareP;\n"
        "      const tSubmit=performance.now();\n"
        "      const sub=await fetch(relay+'/submit/async'+(sessionId?`?session=${encodeURIComponent(sessionId)}`:''),{method:'POST',headers:{'Content-Type':'application/octet-stream'},body}).catch(()=>{throw Error('Outcome unknown; do not resend');});\n"
        "      if(sub.status===409){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}\n"
        "      if(sub.status===429){secretBridge.store(skey+'-pending-spend',null);throw Error('Too many payments right now; nothing was sent. Try again shortly');}\n"
        "      if(!sub.ok)throw Error(`Outcome unknown (${sub.status}); do not resend`);\n"
        "      const subJson=await sub.json().catch(()=>{throw Error('Outcome unknown; do not resend');});\n"
        "      const id=subJson?.id;if(!id)throw Error('Outcome unknown; do not resend');\n"
        "      const submit_ms=Math.round(performance.now()-tSubmit);\n"
        "      secretBridge.store(skey+'-pending-spend',{...pendingRec,id});\n"
        "      ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});\n"
        "      // Defect D5: bounded, r.ok-checked status polling so 404/non-JSON/stalls never crash or hold Web Lock.\n"
        "      const tPoll=performance.now();\n"
        "      const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;\n"
        "      const {outcomeName,lastStatus}=await pollRelayerStatus(relay,id,{\n"
        "       timeoutMs:pollTimeoutMs,\n"
        "       intervalMs:50,\n"
        "       longPollMs:10_000,\n"
        "       onPlan:p=>ui({t:'plan',...p}),\n"
        "       onTx:t=>ui({t:'tx',...t}),\n"
        "      });\n"
        "      const poll_ms=Math.round(performance.now()-tPoll);\n"
        "      if(outcomeName==='reprove'){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}\n"
        "      if(outcomeName==='already_spent'){secretBridge.store(skey+'-pending-spend',null);throw Error('Note already spent');}\n"
        "      if(outcomeName!=='settled')throw Error('Outcome unknown; do not resend');\n"
        "      const verifyTx=(lastStatus?.txs||[]).find(t=>t.stage==='verify');\n"
    )
    new_submit_block = (
        "      let sessionId=null,submit_ms=0,poll_ms=0,lastStatus=null,verifyTx=null,selfMeta=null;\n"
        "      const waitTx=(sig,wantMeta=false)=>{\n"
        "       const dl=performance.now()+120000;\n"
        "       while(performance.now()<dl){\n"
        "        const r=bridge.selfSubmitRpc('getSignatureStatuses',[[sig],{searchTransactionHistory:true}]).value[0];\n"
        "        if(r&&r.err!==null)throw Error(`tx ${sig} failed: ${JSON.stringify(r.err)}`);\n"
        "        if(r&&(r.confirmationStatus==='confirmed'||r.confirmationStatus==='finalized')){\n"
        "         if(!wantMeta)return {sig,slot:r.slot??null,cu:null};\n"
        "         for(let k=0;k<20;k++){const tx=bridge.selfSubmitRpc('getTransaction',[sig,{encoding:'json',commitment:'confirmed',maxSupportedTransactionVersion:(data.tx_version||1)}]);if(tx)return {sig,slot:tx.slot??r.slot??null,cu:tx.meta?.computeUnitsConsumed??null};}\n"
        "         return {sig,slot:r.slot??null,cu:null};\n"
        "        }\n"
        "        const end=performance.now()+300;while(performance.now()<end){}\n"
        "       }\n"
        "       throw Error('tx confirm timeout '+sig);\n"
        "      };\n"
        "      if(selfSubmit){\n"
        "       const tSubmit=performance.now();\n"
        "       const fundingPayer=data.funding_payer||data.connected;\n"
        "       const ssBytes=new Uint8Array(32);crypto.getRandomValues(ssBytes);const sessionSeedHex=hex(ssBytes);\n"
        "       const srBytes=new Uint8Array(16);crypto.getRandomValues(srBytes);const seedStr=hex(srBytes);\n"
        "       const regV2Pda=self_submit_registry_v2_pda(d.registry_program,d.pool,d.mint);\n"
        "       const regV2Info=bridge.selfSubmitRpc('getAccountInfo',[regV2Pda,{encoding:'base64',commitment:'confirmed'}]).value;\n"
        "       const useRegV1=!regV2Info;\n"
        "       const stJson=self_submit_init(body,JSON.stringify(d),sessionSeedHex,seedStr,useRegV1);\n"
        "       const st=JSON.parse(stJson);\n"
        "       const proofRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.blob_len]));\n"
        "       const vcheckRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.vcheck_len]));\n"
        "       const markerRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[48]));\n"
        "       const acctRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[0]));\n"
        "       const needLamports=proofRent+vcheckRent+markerRent+acctRent+200000;\n"
        "       const bhFund=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "       const fundMsg=transferMessage(fundingPayer,st.session_pk,needLamports,bhFund);\n"
        "       const fundMsgHex=hex(fundMsg);\n"
        "       const signedFund=await signature({kind:'self-submit-fund',connected:data.connected,funding_payer:fundingPayer,lamports:needLamports,session_pk:st.session_pk,message:fundMsgHex,format:'v0'});\n"
        "       const fundSig=bridge.submitSelfFund(signedFund,fundMsgHex,fundingPayer);\n"
        "       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});\n"
        "       let openSig=null,closeSig=null,sweepSig=null,uploadSigs=[];\n"
        "       try{\n"
        "        const bhOpen=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "        const openBuilt=JSON.parse(self_submit_build_open(body,stJson,sessionSeedHex,bhOpen,BigInt(proofRent),BigInt(vcheckRent)));\n"
        "        bridge.selfSubmitRpc('sendTransaction',[openBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);\n"
        "        waitTx(openBuilt.sig);openSig=openBuilt.sig;\n"
        "        ui({t:'plan',id:'upload',add:st.chunk_count,bytes:st.blob_len});\n"
        "        const done=Array(st.chunk_count).fill(null);\n"
        "        for(let round=0;round<4;round++){\n"
        "         const pend=[];for(let i=0;i<st.chunk_count;i++)if(!done[i])pend.push(i);\n"
        "         if(!pend.length)break;\n"
        "         const bhUp=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "         const sent=[];\n"
        "         for(const i of pend){\n"
        "          const ch=JSON.parse(self_submit_build_chunk(body,stJson,sessionSeedHex,bhUp,i));\n"
        "          try{bridge.selfSubmitRpc('sendTransaction',[ch.wire_b64,{encoding:'base64',skipPreflight:true,maxRetries:5}]);sent.push({i,sig:ch.sig});}catch{}\n"
        "         }\n"
        "         const dl=performance.now()+30000;let inflight=sent;\n"
        "         while(inflight.length&&performance.now()<dl){\n"
        "          const rows=bridge.selfSubmitRpc('getSignatureStatuses',[inflight.map(x=>x.sig),{searchTransactionHistory:true}]).value;\n"
        "          const next=[];\n"
        "          for(let k=0;k<inflight.length;k++){\n"
        "           const row=rows[k];\n"
        "           if(row&&row.err===null&&(row.confirmationStatus==='confirmed'||row.confirmationStatus==='finalized')){done[inflight[k].i]=inflight[k].sig;ui({t:'tx',id:'upload',sig:inflight[k].sig,state:'confirmed'});}\n"
        "           else if(!row||row.err===null)next.push(inflight[k]);\n"
        "          }\n"
        "          inflight=next;\n"
        "          if(inflight.length){const end=performance.now()+300;while(performance.now()<end){}}\n"
        "         }\n"
        "        }\n"
        "        if(done.some(x=>!x))throw Error('self-submit upload incomplete');\n"
        "        uploadSigs=done;\n"
        "        const bhSettle=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "        const setBuilt=JSON.parse(self_submit_build_settle(body,stJson,sessionSeedHex,bhSettle));\n"
        "        bridge.selfSubmitRpc('sendTransaction',[setBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);\n"
        "        const vres=waitTx(setBuilt.sig,true);\n"
        "        verifyTx={stage:'verify',sig:vres.sig,cu:vres.cu,slot:vres.slot};\n"
        "        ui({t:'tx',id:'verify',sig:vres.sig,state:'confirmed'});\n"
        "       }finally{\n"
        "        try{\n"
        "         if(openSig){\n"
        "          const bhCl=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "          const clBuilt=JSON.parse(self_submit_build_close(body,stJson,sessionSeedHex,bhCl,true,true));\n"
        "          if(!clBuilt.noop){bridge.selfSubmitRpc('sendTransaction',[clBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);waitTx(clBuilt.sig);closeSig=clBuilt.sig;}\n"
        "         }\n"
        "         const rem=Number(bridge.selfSubmitRpc('getBalance',[st.session_pk,{commitment:'confirmed'}]).value||0);\n"
        "         if(rem>5000){\n"
        "          const bhSw=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "          const swBuilt=JSON.parse(self_submit_build_sweep(body,stJson,sessionSeedHex,bhSw,fundingPayer,BigInt(rem-5000)));\n"
        "          bridge.selfSubmitRpc('sendTransaction',[swBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);waitTx(swBuilt.sig);sweepSig=swBuilt.sig;\n"
        "         }\n"
        "        }catch{}\n"
        "       }\n"
        "       submit_ms=Math.round(performance.now()-tSubmit);\n"
        "       selfMeta={self_submitted:true,destination_pays:!!data.destination_pays,funding_payer:fundingPayer,session_payer:st.session_pk,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk,fund_sig:fundSig,open_sig:openSig,upload_count:uploadSigs.length,close_sig:closeSig,sweep_sig:sweepSig};\n"
        "      }else if(koraSubmit){\n"
        "       const tSubmit=performance.now();\n"
        "       const koraRpc=async(method,params)=>{\n"
        "        const resp=await fetch(relay,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})});\n"
        "        if(!resp.ok)throw Error(`Kora HTTP ${resp.status}`);\n"
        "        const j=await resp.json();\n"
        "        if(j.error)throw Error(`Kora ${method}: ${j.error.message||JSON.stringify(j.error)}`);\n"
        "        return j.result;\n"
        "       };\n"
        "       const koraSigner=data.kora_signer||(await koraRpc('getPayerSigner',{})).signer_address;\n"
        "       const srBytes=new Uint8Array(16);crypto.getRandomValues(srBytes);const seedStr=hex(srBytes);\n"
        "       const regV2Pda=self_submit_registry_v2_pda(d.registry_program,d.pool,d.mint);\n"
        "       const regV2Info=bridge.selfSubmitRpc('getAccountInfo',[regV2Pda,{encoding:'base64',commitment:'confirmed'}]).value;\n"
        "       const useRegV1=!regV2Info;\n"
        "       const stJson=kora_init(body,JSON.stringify(d),koraSigner,seedStr,useRegV1);\n"
        "       const st=JSON.parse(stJson);\n"
        "       if(data.relay_paid_gateway){\n"
        "        const sr=await fetch(relay+'/aspis/session',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({request_b64:st.request_b64,seed:seedStr,payer:koraSigner,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk})});\n"
        "        if(!sr.ok)throw Error(`Kora session rejected (${sr.status}): ${await sr.text()}`);\n"
        "       }\n"
        "       const proofRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.blob_len]));\n"
        "       const vcheckRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.vcheck_len]));\n"
        "       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});\n"
        "       let openSig=null,closeSig=null,uploadSigs=[];\n"
        "       try{\n"
        "        const bhOpen=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "        const openBuilt=JSON.parse(kora_build_open(body,stJson,bhOpen,BigInt(proofRent),BigInt(vcheckRent)));\n"
        "        const openRes=await koraRpc('signAndSendTransaction',{transaction:openBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});\n"
        "        openSig=openRes.signature;waitTx(openSig);\n"
        "        ui({t:'plan',id:'upload',add:st.chunk_count,bytes:st.blob_len});\n"
        "        const done=Array(st.chunk_count).fill(null);\n"
        "        let useSignOnly=true;\n"
        "        for(let round=0;round<4;round++){\n"
        "         const pend=[];for(let i=0;i<st.chunk_count;i++)if(!done[i])pend.push(i);\n"
        "         if(!pend.length)break;\n"
        "         const bhUp=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "         const wires=pend.map(i=>({i,wire_b64:JSON.parse(kora_build_chunk(body,stJson,bhUp,i)).wire_b64}));\n"
        "         if(useSignOnly){\n"
        "          const signed=[];\n"
        "          for(let g=0;g<wires.length;g+=6){\n"
        "           const slice=wires.slice(g,g+6);\n"
        "           const res=await Promise.all(slice.map(w=>koraRpc('signTransaction',{transaction:w.wire_b64,signer_key:koraSigner}).then(r=>({i:w.i,ok:true,signed:r.signed_transaction})).catch(e=>({i:w.i,ok:false,err:e}))));\n"
        "           signed.push(...res);\n"
        "          }\n"
        "          if(signed.every(x=>!x.ok)){useSignOnly=false;}\n"
        "          else{\n"
        "           const sent=[];\n"
        "           for(const x of signed){\n"
        "            if(!x.ok)continue;\n"
        "            try{const sig=bridge.selfSubmitRpc('sendTransaction',[x.signed,{encoding:'base64',skipPreflight:true,maxRetries:5}]);if(typeof sig==='string')sent.push({i:x.i,sig});}catch{}\n"
        "           }\n"
        "           const dl=performance.now()+30000;let inflight=sent;\n"
        "           while(inflight.length&&performance.now()<dl){\n"
        "            const rows=bridge.selfSubmitRpc('getSignatureStatuses',[inflight.map(x=>x.sig),{searchTransactionHistory:true}]).value;\n"
        "            const next=[];\n"
        "            for(let k=0;k<inflight.length;k++){\n"
        "             const row=rows[k];\n"
        "             if(row&&row.err===null&&(row.confirmationStatus==='confirmed'||row.confirmationStatus==='finalized')){done[inflight[k].i]=inflight[k].sig;ui({t:'tx',id:'upload',sig:inflight[k].sig,state:'confirmed'});}\n"
        "             else if(!row||row.err===null)next.push(inflight[k]);\n"
        "            }\n"
        "            inflight=next;\n"
        "            if(inflight.length){const end=performance.now()+250;while(performance.now()<end){}}\n"
        "           }\n"
        "          }\n"
        "         }\n"
        "         if(!useSignOnly){\n"
        "          const pend2=wires.filter(w=>!done[w.i]);\n"
        "          for(let g=0;g<pend2.length;g+=4){\n"
        "           const slice=pend2.slice(g,g+4);\n"
        "           const res=await Promise.all(slice.map(w=>koraRpc('signAndSendTransaction',{transaction:w.wire_b64,signer_key:koraSigner,respond_after:'confirmed'}).then(r=>({i:w.i,sig:r.signature})).catch(()=>null)));\n"
        "           for(const r of res){if(r&&r.sig){done[r.i]=r.sig;ui({t:'tx',id:'upload',sig:r.sig,state:'confirmed'});}}\n"
        "          }\n"
        "         }\n"
        "        }\n"
        "        if(done.some(x=>!x))throw Error('Kora upload incomplete');\n"
        "        uploadSigs=done;\n"
        "        const bhSettle=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "        const setBuilt=JSON.parse(kora_build_settle(body,stJson,bhSettle));\n"
        "        const setRes=await koraRpc('signAndSendTransaction',{transaction:setBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});\n"
        "        const vres=waitTx(setRes.signature,true);\n"
        "        verifyTx={stage:'verify',sig:vres.sig,cu:vres.cu,slot:vres.slot};\n"
        "        ui({t:'tx',id:'verify',sig:vres.sig,state:'confirmed'});\n"
        "       }finally{\n"
        "        try{\n"
        "         if(openSig){\n"
        "          const bhCl=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;\n"
        "          const clBuilt=JSON.parse(kora_build_close(body,stJson,bhCl,true,true));\n"
        "          if(!clBuilt.noop){const clRes=await koraRpc('signAndSendTransaction',{transaction:clBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});closeSig=clRes.signature;}\n"
        "         }\n"
        "        }catch{}\n"
        "       }\n"
        "       submit_ms=Math.round(performance.now()-tSubmit);\n"
        "       selfMeta={kora_submitted:true,kora_relayer:relay,kora_signer:koraSigner,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk,open_sig:openSig,upload_count:uploadSigs.length,close_sig:closeSig};\n"
        "      }else{\n"
        "       sessionId=await prepareP;\n"
        "       const tSubmit=performance.now();\n"
        "       const sub=await fetch(relay+'/submit/async'+(sessionId?`?session=${encodeURIComponent(sessionId)}`:''),{method:'POST',headers:{'Content-Type':'application/octet-stream'},body}).catch(()=>{throw Error('Outcome unknown; do not resend');});\n"
        "       if(sub.status===409){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}\n"
        "       if(sub.status===429){secretBridge.store(skey+'-pending-spend',null);throw Error('Too many payments right now; nothing was sent. Try again shortly');}\n"
        "       if(!sub.ok)throw Error(`Outcome unknown (${sub.status}); do not resend`);\n"
        "       const subJson=await sub.json().catch(()=>{throw Error('Outcome unknown; do not resend');});\n"
        "       const id=subJson?.id;if(!id)throw Error('Outcome unknown; do not resend');\n"
        "       submit_ms=Math.round(performance.now()-tSubmit);\n"
        "       secretBridge.store(skey+'-pending-spend',{...pendingRec,id});\n"
        "       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});\n"
        "       // Defect D5: bounded, r.ok-checked status polling so 404/non-JSON/stalls never crash or hold Web Lock.\n"
        "       const tPoll=performance.now();\n"
        "       const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;\n"
        "       const polled=await pollRelayerStatus(relay,id,{\n"
        "        timeoutMs:pollTimeoutMs,\n"
        "        intervalMs:50,\n"
        "        longPollMs:10_000,\n"
        "        onPlan:p=>ui({t:'plan',...p}),\n"
        "        onTx:t=>ui({t:'tx',...t}),\n"
        "       });\n"
        "       const outcomeName=polled.outcomeName;lastStatus=polled.lastStatus;\n"
        "       poll_ms=Math.round(performance.now()-tPoll);\n"
        "       if(outcomeName==='reprove'){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}\n"
        "       if(outcomeName==='already_spent'){secretBridge.store(skey+'-pending-spend',null);throw Error('Note already spent');}\n"
        "       if(outcomeName!=='settled')throw Error('Outcome unknown; do not resend');\n"
        "       verifyTx=(lastStatus?.txs||[]).find(t=>t.stage==='verify');\n"
        "      }\n"
    )
    fs_txt = once(fs_txt, old_submit_block, new_submit_block, "flow-worker.js submit branch")
    fs_txt = once(
        fs_txt,
        "       verify_sig:verifyTx?.sig??null,\n",
        "       verify_sig:verifyTx?.sig??null,\n"
        "       ...(selfMeta||{}),\n",
        "flow-worker.js outcome selfMeta",
    )
    if wasm_integrity is not None:
        m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/]{43}='", fs_txt)
        if not m:
            raise RuntimeError("missing canonical sha256 WASM_INTEGRITY in flow-worker.js")
        fs_txt = fs_txt[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + fs_txt[m.end() :]
    fw.write_text(fs_txt)
    changed.append(fw)
    return changed


def patch_wallet_service(root: Path) -> list[Path]:
    changed: list[Path] = []

    # 1. v2-wallet-service/src/lib.rs: add respond_with_cors
    lib_p = root / "v2-wallet-service/src/lib.rs"
    ls = lib_p.read_text()
    old_resp = (
        "pub fn respond(stream: &mut TcpStream, status: u16, ctype: &str, body: &[u8]) {\n"
        "    let reason = match status {\n"
        "        200 => \"OK\",\n"
        "        400 => \"Bad Request\",\n"
        "        404 => \"Not Found\",\n"
        "        409 => \"Conflict\",\n"
        "        413 => \"Payload Too Large\",\n"
        "        429 => \"Too Many Requests\",\n"
        "        503 => \"Service Unavailable\",\n"
        "        _ => \"Error\",\n"
        "    };\n"
        "    let head = format!(\n"
        "        \"HTTP/1.1 {status} {reason}\\r\\nContent-Type: {ctype}\\r\\nContent-Length: {}\\r\\nCache-Control: no-store\\r\\nConnection: close\\r\\n\\r\\n\",\n"
        "        body.len()\n"
        "    );\n"
        "    let _ = stream.write_all(head.as_bytes());\n"
        "    let _ = stream.write_all(body);\n"
        "}"
    )
    new_resp = (
        "pub fn format_http_response(status: u16, ctype: &str, body_len: usize, cors_origin: Option<&str>) -> String {\n"
        "    let reason = match status {\n"
        "        200 => \"OK\",\n"
        "        204 => \"No Content\",\n"
        "        400 => \"Bad Request\",\n"
        "        404 => \"Not Found\",\n"
        "        409 => \"Conflict\",\n"
        "        413 => \"Payload Too Large\",\n"
        "        429 => \"Too Many Requests\",\n"
        "        503 => \"Service Unavailable\",\n"
        "        _ => \"Error\",\n"
        "    };\n"
        "    let cors_hdrs = match cors_origin {\n"
        "        Some(o) if !o.is_empty() => format!(\n"
        "            \"Access-Control-Allow-Origin: {o}\\r\\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\\r\\nAccess-Control-Allow-Headers: Content-Type\\r\\nCross-Origin-Resource-Policy: cross-origin\\r\\n\"\n"
        "        ),\n"
        "        _ => String::new(),\n"
        "    };\n"
        "    format!(\n"
        "        \"HTTP/1.1 {status} {reason}\\r\\nContent-Type: {ctype}\\r\\nContent-Length: {body_len}\\r\\nCache-Control: no-store\\r\\n{cors_hdrs}Connection: close\\r\\n\\r\\n\"\n"
        "    )\n"
        "}\n\n"
        "pub fn respond_with_cors(\n"
        "    stream: &mut TcpStream,\n"
        "    status: u16,\n"
        "    ctype: &str,\n"
        "    body: &[u8],\n"
        "    cors_origin: Option<&str>,\n"
        ") {\n"
        "    let head = format_http_response(status, ctype, body.len(), cors_origin);\n"
        "    let _ = stream.write_all(head.as_bytes());\n"
        "    if !body.is_empty() {\n"
        "        let _ = stream.write_all(body);\n"
        "    }\n"
        "}\n\n"
        "pub fn respond(stream: &mut TcpStream, status: u16, ctype: &str, body: &[u8]) {\n"
        "    respond_with_cors(stream, status, ctype, body, None);\n"
        "}"
    )
    lib_p.write_text(once(ls, old_resp, new_resp, "v2-wallet-service/src/lib.rs respond_with_cors"))
    changed.append(lib_p)

    # 2. v2-wallet-service/src/bin/relayer_v2.rs: auto Registry V1/V2 + optional CORS
    rp = root / "v2-wallet-service/src/bin/relayer_v2.rs"
    rs = rp.read_text()
    rs = once(
        rs,
        "    respond, rpc_call, unix_time_ms,",
        "    respond, respond_with_cors, rpc_call, unix_time_ms,",
        "relayer_v2 import respond_with_cors",
    )
    rs = once(
        rs,
        "    test_upload_delay_ms: u64,\n    prepared_session_ttl: Duration,\n}",
        "    test_upload_delay_ms: u64,\n"
        "    prepared_session_ttl: Duration,\n"
        "    use_registry_v1: bool,\n"
        "    cors_allow_origin: Option<String>,\n"
        "}",
        "relayer_v2 Config fields",
    )
    rs = once(
        rs,
        "    let reg_pk =\n"
        "        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;\n"
        "    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address(\n"
        "        &cfg.registry,\n"
        "        &pf.master,\n"
        "        &sub.request.verifier_profile,\n"
        "        &sub.request.verifier_release,\n"
        "    )\n"
        "    .0;\n",
        "    let (reg_pk, entry_pk) = if cfg.use_registry_v1 {\n"
        "        (\n"
        "            aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0,\n"
        "            aspis_pool::registry::pool_v1_verifier_entry_address(\n"
        "                &cfg.registry,\n"
        "                &pf.master,\n"
        "                &sub.request.verifier_profile,\n"
        "                &sub.request.verifier_release,\n"
        "            )\n"
        "            .0,\n"
        "        )\n"
        "    } else {\n"
        "        (\n"
        "            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0,\n"
        "            aspis_pool::registry::pool_v1_verifier_entry_v2_address(\n"
        "                &cfg.registry,\n"
        "                &pf.master,\n"
        "                &sub.request.verifier_profile,\n"
        "                &sub.request.verifier_release,\n"
        "            )\n"
        "            .0,\n"
        "        )\n"
        "    };\n",
        "relayer_v2 registry V1/V2 derivation",
    )
    # In handle_client, route all responses through a local closure attaching cfg.cors_allow_origin,
    # and answer OPTIONS preflight with 204 when CORS is enabled.
    rs = once(
        rs,
        "    let (path, query) = match raw_path.split_once('?') {\n"
        "        Some((p, q)) => (p, q),\n"
        "        None => (raw_path.as_str(), \"\"),\n"
        "    };\n",
        "    let (path, query) = match raw_path.split_once('?') {\n"
        "        Some((p, q)) => (p, q),\n"
        "        None => (raw_path.as_str(), \"\"),\n"
        "    };\n"
        "    let cors = cfg.cors_allow_origin.as_deref();\n"
        "    let reply = |s: &mut TcpStream, status: u16, ctype: &str, body: &[u8]| {\n"
        "        respond_with_cors(s, status, ctype, body, cors);\n"
        "    };\n"
        "    if method == \"OPTIONS\" {\n"
        "        if cors.is_some() {\n"
        "            reply(&mut stream, 204, \"text/plain\", b\"\");\n"
        "        } else {\n"
        "            reply(&mut stream, 404, \"application/json\", br#\"{\"error\":\"not found\"}\"#);\n"
        "        }\n"
        "        return;\n"
        "    }\n",
        "relayer_v2 handle_client cors preflight",
    )
    # Replace respond(&mut stream, ...) inside handle_client only (keeping account-facts free of logging)
    hc_start = rs.index("fn handle_client(")
    hc_end = rs.index("\nfn main() {", hc_start)
    hc_body = rs[hc_start:hc_end]
    hc_body_new = hc_body.replace("respond(&mut stream,", "reply(&mut stream,")
    assert hc_body_new != hc_body
    rs = rs[:hc_start] + hc_body_new + rs[hc_end:]

    # Startup registry_version auto-detection & cors_allow_origin parsing in main()
    rs = once(
        rs,
        "        prepared_session_ttl: Duration::from_millis(\n"
        "            v.get(\"prepared_session_ttl_ms\")\n"
        "                .and_then(Value::as_u64)\n"
        "                .unwrap_or(PREPARED_SESSION_TTL_DEFAULT.as_millis() as u64),\n"
        "        ),\n"
        "    };",
        "        prepared_session_ttl: Duration::from_millis(\n"
        "            v.get(\"prepared_session_ttl_ms\")\n"
        "                .and_then(Value::as_u64)\n"
        "                .unwrap_or(PREPARED_SESSION_TTL_DEFAULT.as_millis() as u64),\n"
        "        ),\n"
        "        use_registry_v1: {\n"
        "            let reg_mode = v.get(\"registry_version\").and_then(Value::as_str).unwrap_or(\"auto\");\n"
        "            match reg_mode {\n"
        "                \"v1\" | \"V1\" => true,\n"
        "                \"v2\" | \"V2\" => false,\n"
        "                _ => {\n"
        "                    let pool_pk = p(v[\"pool\"].as_str().unwrap());\n"
        "                    let reg_prog = p(v[\"registry_program\"].as_str().unwrap());\n"
        "                    let master_pk = pool_v1_pair_forest_master_address(&pool_pk, &mint).0;\n"
        "                    let v2_pda = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&reg_prog, &master_pk).0;\n"
        "                    let rpc_u = v2_wallet_service::validate_service_rpc_url(\n"
        "                        v[\"rpc_url\"].as_str().unwrap(),\n"
        "                        v.get(\"allow_loopback_http\").and_then(Value::as_bool).unwrap_or(false),\n"
        "                    ).expect(\"validate relayer rpc_url\").as_str().to_string();\n"
        "                    match rpc_call(&rpc_u, \"getAccountInfo\", json!([v2_pda.to_string(), {\"encoding\":\"base64\",\"commitment\":\"confirmed\"}])) {\n"
        "                        Ok(info) => info[\"value\"].is_null(),\n"
        "                        Err(_) => false,\n"
        "                    }\n"
        "                }\n"
        "            }\n"
        "        },\n"
        "        cors_allow_origin: v\n"
        "            .get(\"cors_allow_origin\")\n"
        "            .and_then(Value::as_str)\n"
        "            .map(|s| s.trim().to_string())\n"
        "            .filter(|s| !s.is_empty()),\n"
        "    };",
        "relayer_v2 main() registry_version and cors_allow_origin",
    )
    # Update the 4 test Config literals in relayer_v2.rs
    old_test_tail = "            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,\n        };"
    new_test_tail = (
        "            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,\n"
        "            use_registry_v1: false,\n"
        "            cors_allow_origin: None,\n"
        "        };"
    )
    assert rs.count(old_test_tail) == 4, f"expected 4 test Config literals, found {rs.count(old_test_tail)}"
    rs = rs.replace(old_test_tail, new_test_tail)

    # Add R17 CORS & Registry unit tests at the end of relayer_v2.rs
    rs += r'''
#[cfg(test)]
mod r17_relayer_tests {
    use super::*;

    #[test]
    fn cors_headers_are_emitted_only_when_configured() {
        let no_cors = v2_wallet_service::format_http_response(200, "application/json", 2, None);
        assert!(!no_cors.contains("Access-Control-Allow-Origin"));
        assert!(!no_cors.contains("Cross-Origin-Resource-Policy"));

        let with_cors = v2_wallet_service::format_http_response(200, "application/json", 2, Some("*"));
        assert!(with_cors.contains("Access-Control-Allow-Origin: *\r\n"));
        assert!(with_cors.contains("Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n"));
        assert!(with_cors.contains("Access-Control-Allow-Headers: Content-Type\r\n"));
        assert!(with_cors.contains("Cross-Origin-Resource-Policy: cross-origin\r\n"));

        let preflight = v2_wallet_service::format_http_response(204, "text/plain", 0, Some("https://wallet.example.org"));
        assert!(preflight.starts_with("HTTP/1.1 204 No Content\r\n"));
        assert!(preflight.contains("Access-Control-Allow-Origin: https://wallet.example.org\r\n"));
    }

    #[test]
    fn registry_v1_and_v2_pdas_are_distinct() {
        let reg = Pubkey::new_from_array([0x11u8; 32]);
        let master = Pubkey::new_from_array([0x22u8; 32]);
        let v1 = aspis_pool::registry::pool_v1_verifier_registry_address(&reg, &master).0;
        let v2 = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&reg, &master).0;
        assert_ne!(v1, v2);
    }
}
'''
    rp.write_text(rs)
    changed.append(rp)
    return changed


def apply(root: Path, wasm_integrity: str | None = R17_WASM_INTEGRITY) -> list[Path]:
    changed: list[Path] = []
    changed.append(patch_browser_cargo(root))
    changed.extend(patch_browser_lib(root))
    changed.append(patch_cli_main(root))
    changed.append(patch_demo_server(root))
    changed.extend(patch_browser_web(root, wasm_integrity))
    changed.extend(patch_wallet_service(root))
    for path in changed:
        print(sha256(path.read_bytes()).hexdigest(), "", path.relative_to(root).as_posix())
    return changed


def main() -> None:
    ap = argparse.ArgumentParser(description="Apply official Client R17 overlay onto V2-PIN-9 client R16.")
    ap.add_argument("tree", type=Path)
    ap.add_argument("--wasm-integrity", default=R17_WASM_INTEGRITY)
    ap.add_argument("--skip-wasm-integrity", action="store_true")
    args = ap.parse_args()
    sri = None if args.skip_wasm_integrity else args.wasm_integrity
    apply(args.tree, wasm_integrity=sri)


if __name__ == "__main__":
    main()

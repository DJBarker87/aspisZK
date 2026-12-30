#!/usr/bin/env python3
"""Client-side self-submission (and optional Kora paymaster) overlay on top of V2-PIN-9 client R16.

Adds zero-relayer self-submission to both the native CLI wallet (`cli_wallet_v2 --self-submit
--payer <key>`) and the browser wallet (`?relayer=0` or `relayer: null`), plus `--kora <url>`
support in `cli_wallet_v2` for empirical testing against Solana Foundation's Kora paymaster.

No on-chain program (Pool, Verifier, Registry, Upload) or pinned PIN-9 receipt is modified.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise RuntimeError(f"anchor {label!r}: expected 1 occurrence, found {n}")
    return text.replace(old, new, 1)


CLI_SELF_SUBMIT_HELPERS = r'''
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
    let mut seed_raw = [0u8; 16];
    getrandom::fill(&mut seed_raw).map_err(|_| "entropy failed")?;
    let seed_str = hex(&seed_raw);
    let use_reg_v1 = cli_detect_registry_v1(rpc, registry, pool, mint);
    let plan = SelfSubmitPlan::build(
        &parsed, pool, mint, registry, verifier, upload, payer_pk, seed_str, use_reg_v1,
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
    // Stage 1: open proof_pk and vcheck_pk directly from user's payer_pk
    let open_ixs = plan.open_ixs(proof_rent, vcheck_rent);
    let bh1 = cli_get_blockhash_32(rpc)?;
    let (open_wire, open_expected) = build_and_sign_v1_tx(&open_ixs, &payer_seed, bh1, 200_000)?;
    let (open_sig, open_cu, open_slot) = cli_self_submit_send_v1_tx(rpc, &open_wire, &open_expected, 120)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed", "cu": open_cu, "slot": open_slot}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value), String> {
        // Stage 2: upload 19 chunks of 3,600 B directly as user's payer_pk (batches of 6 with retry)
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
                let (wire, sig) = build_and_sign_v1_tx(&[ix], &payer_seed, bh, 200_000)?;
                let enc = STANDARD.encode(&wire);
                match rpc.call(
                    "sendTransaction",
                    json!([enc, {"encoding": "base64", "skipPreflight": true, "maxRetries": 5}]),
                ) {
                    Ok(_) => sent_batch.push((idx, sig)),
                    Err(_) => {}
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
                    for ((idx, sig), row) in inflight.into_iter().zip(st["value"].as_array().cloned().unwrap_or_default()) {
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
        // Read back proof_pk to verify exact byte equality before Stage 3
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
        // Stage 3: ONE atomic [ASC8, ASQ2] verification + settlement TxV1 under 1,299,999 CU
        let settle_ixs = plan.settle_ixs();
        let bh3 = cli_get_blockhash_32(rpc)?;
        let (settle_wire, settle_expected) =
            build_and_sign_v1_tx(&settle_ixs, &payer_seed, bh3, STRICT_CU_LIMIT)?;
        let (verify_sig, verify_cu, verify_slot) =
            cli_self_submit_send_v1_tx(rpc, &settle_wire, &settle_expected, 120)?;
        txs.push(json!({
            "stage": "verify",
            "sig": verify_sig,
            "state": "confirmed",
            "cu": verify_cu,
            "slot": verify_slot,
        }));
        Ok((verify_cu, json!({"outcome": "settled", "fee_payer": payer_pk.to_string(), "proof_pk": plan.proof_pk.to_string(), "vcheck_pk": plan.vcheck_pk.to_string(), "txs": txs})))
    })();

    // Stage 4: ALWAYS close staging accounts back to payer_pk
    let close_ixs = plan.close_ixs(true, true);
    let mut close_sig_opt: Option<String> = None;
    for _ in 0..3 {
        if let Ok(bh4) = cli_get_blockhash_32(rpc) {
            if let Ok((cw, csig)) = build_and_sign_v1_tx(&close_ixs, &payer_seed, bh4, 200_000) {
                if let Ok((sig, _, _)) = cli_self_submit_send_v1_tx(rpc, &cw, &csig, 120) {
                    close_sig_opt = Some(sig);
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

fn cli_kora_submit_payment(
    rpc: &CliRpc,
    store_doc: &Value,
    body: &[u8],
    kora_url: &str,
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
        &parsed, pool, mint, registry, verifier, upload, payer_pk, seed_str, use_reg_v1,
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
    // Stage 1: open staging accounts via Kora
    let bh1 = cli_get_blockhash_32(rpc)?;
    let open_wire = build_unsigned_v1_tx(&plan.open_ixs(proof_rent, vcheck_rent), payer_pk, bh1, 200_000)?;
    let open_sig = kora_sign_and_send(kora_url, &signer_str, &open_wire)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed"}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value), String> {
        let n_chunks = plan.chunk_count();
        for idx in 0..n_chunks {
            let bh = cli_get_blockhash_32(rpc)?;
            let wire = build_unsigned_v1_tx(&[plan.chunk_ix(idx)?], payer_pk, bh, 200_000)?;
            let sig = kora_sign_and_send(kora_url, &signer_str, &wire)?;
            txs.push(json!({"stage": "upload", "sig": sig, "state": "confirmed", "chunk": idx}));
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
            thread::sleep(Duration::from_millis(300));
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
        Ok((verify_cu, json!({"outcome": "settled", "fee_payer": signer_str, "proof_pk": plan.proof_pk.to_string(), "vcheck_pk": plan.vcheck_pk.to_string(), "txs": txs})))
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


def patch_browser_cargo(root: Path) -> None:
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


def patch_browser_lib(root: Path) -> None:
    shutil.copy2(HERE / "self_submit_v1.rs", root / "v2-browser-wallet/src/self_submit_v1.rs")
    p = root / "v2-browser-wallet/src/lib.rs"
    s = p.read_text()
    s = once(
        s,
        "pub mod scan_resolve_v2;\n",
        "pub mod scan_resolve_v2;\npub mod self_submit_v1;\n",
        "v2-browser-wallet/src/lib.rs self_submit_v1",
    )
    p.write_text(s)


def patch_cli_main(root: Path) -> None:
    p = root / "docs/v2-128/cli-wallet/src/main.rs"
    s = p.read_text()

    # 1. Insert CLI self-submit & Kora helpers right before cmd_spend
    s = once(
        s,
        "fn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {",
        CLI_SELF_SUBMIT_HELPERS + "\nfn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {",
        "cli insert helpers",
    )

    # 2. cmd_spend: allow --self-submit --payer <key> or --kora <url> instead of --relayer
    s = once(
        s,
        '    let relayer_url = req_arg(args, "--relayer")?;\n'
        '    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;\n',
        '    let self_submit = args.iter().any(|a| a == "--self-submit");\n'
        '    let kora_url = arg_val(args, "--kora");\n'
        '    let relayer_opt = arg_val(args, "--relayer");\n'
        '    let mode_count = usize::from(self_submit) + usize::from(kora_url.is_some()) + usize::from(relayer_opt.is_some());\n'
        '    if mode_count != 1 {\n'
        '        return Err("specify exactly one of --relayer <URL>, --self-submit --payer <KEY>, or --kora <URL>".into());\n'
        '    }\n'
        '    if self_submit && arg_val(args, "--payer").is_none() {\n'
        '        return Err("--self-submit requires --payer <KEYPAIR_FILE>".into());\n'
        '    }\n'
        '    let relayer_url = relayer_opt.unwrap_or("");\n'
        '    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;\n',
        "cli cmd_spend relayer mode",
    )

    s = once(
        s,
        '        let (payout, tr_fee, wd_fee, _sponsor) = fetch_relayer_fees(relayer_url, asset_id)?;\n',
        '        let (payout, tr_fee, wd_fee, _sponsor) = if !relayer_url.is_empty() {\n'
        '            fetch_relayer_fees(relayer_url, asset_id)?\n'
        '        } else {\n'
        '            (Pubkey::default().to_string(), 0u32, 0u32, None)\n'
        '        };\n',
        "cli cmd_spend fees",
    )

    # 3. cmd_spend_one: same relayer / self-submit / kora mode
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
        '    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;\n'
        '    let self_submit = args.iter().any(|a| a == "--self-submit");\n'
        '    let kora_url = arg_val(args, "--kora");\n'
        '    let relayer_opt = arg_val(args, "--relayer");\n'
        '    let mode_count = usize::from(self_submit) + usize::from(kora_url.is_some()) + usize::from(relayer_opt.is_some());\n'
        '    if mode_count != 1 {\n'
        '        return Err("specify exactly one of --relayer <URL>, --self-submit --payer <KEY>, or --kora <URL>".into());\n'
        '    }\n'
        '    if self_submit && arg_val(args, "--payer").is_none() {\n'
        '        return Err("--self-submit requires --payer <KEYPAIR_FILE>".into());\n'
        '    }\n'
        '    let relayer_url = relayer_opt.unwrap_or("");\n',
        "cli cmd_spend_one relayer mode",
    )

    s = once(
        s,
        '    let (payout, tr_fee, wd_fee, _sponsor) = fetch_relayer_fees(relayer_url, asset_id)?;\n',
        '    let (payout, tr_fee, wd_fee, _sponsor) = if !relayer_url.is_empty() {\n'
        '        fetch_relayer_fees(relayer_url, asset_id)?\n'
        '    } else {\n'
        '        (Pubkey::default().to_string(), 0u32, 0u32, None)\n'
        '    };\n',
        "cli cmd_spend_one fees",
    )

    # 4. cmd_spend_one_loaded: destination_facts, prepare_handle, submit, verify_settlement, json output
    s = once(
        s,
        '        let allow_rpc_dest = args.iter().any(|a| a == ALLOW_RPC_DESTINATION_FLAG);\n'
        '        let facts = destination_facts(relayer_url, rpc, &dest, allow_rpc_dest)?;\n',
        '        let allow_rpc_dest = relayer_url.is_empty() || args.iter().any(|a| a == ALLOW_RPC_DESTINATION_FLAG);\n'
        '        let facts = if relayer_url.is_empty() {\n'
        '            facts_via_rpc(rpc, &dest)?\n'
        '        } else {\n'
        '            destination_facts(relayer_url, rpc, &dest, allow_rpc_dest)?\n'
        '        };\n',
        "cli cmd_spend_one_loaded dest facts",
    )

    s = once(
        s,
        '    // Overlap relayer Stage 1 (staging-account funding) with STARK proving.\n'
        '    let prepare_url = relayer_url.to_string();\n'
        '    let prepare_handle = thread::spawn(move || relayer_prepare(&prepare_url));\n',
        '    // Overlap relayer Stage 1 (staging-account funding) with STARK proving (relayed mode only).\n'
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
        '    let self_submit = args.iter().any(|a| a == "--self-submit");\n'
        '    let kora_url = arg_val(args, "--kora");\n'
        '    let (verify_cu, status_val) = if self_submit {\n'
        '        let payer_path = Path::new(req_arg(args, "--payer")?);\n'
        '        match cli_self_submit_payment(rpc, store_doc, &body, payer_path) {\n'
        '            Ok(v) => v,\n'
        '            Err(e) => return Err(format!("self-submit failed: {e}")),\n'
        '        }\n'
        '    } else if let Some(ku) = kora_url {\n'
        '        match cli_kora_submit_payment(rpc, store_doc, &body, ku) {\n'
        '            Ok(v) => v,\n'
        '            Err(e) => return Err(format!("kora-submit failed: {e}")),\n'
        '        }\n'
        '    } else {\n'
        '        match relayer_submit_and_poll(relayer_url, &body, session_id.as_deref()) {\n'
        '            Ok(v) => v,\n'
        '            Err(e) => {\n'
        '                if e.starts_with("relayer conflict (409)") || e.starts_with("relayer rate limited (429)") {\n'
        '                    // Definite refusal: nothing was accepted, so nothing is pending.\n'
        '                    clear_pending_spend(store_dir, id, store_doc, &input_nf_hex)?;\n'
        '                    return Err(e);\n'
        '                }\n'
        '                return Err(format!("outcome unknown: {e}; new payments stay blocked until a scan shows this payment spent or its lane advanced"));\n'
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
        '    let settlement = loop {\n'
        '        let res = if relayer_url.is_empty() {\n'
        '            verify_settlement_24(&cfg, &prepared.request, rpc)\n'
        '        } else {\n'
        '            verify_settlement_24(\n'
        '                &cfg,\n'
        '                &prepared.request,\n'
        '                &mut DestinationViaRelayer {\n'
        '                    inner: rpc,\n'
        '                    relayer_url: relayer_url.to_string(),\n'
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
        '            "self_submitted": self_submit,\n'
        '            "kora_submitted": kora_url.is_some(),\n'
        '            "fee_payer": status_val["fee_payer"],\n'
        '            "close_sig": status_val["close_sig"],\n'
        '            "txs": status_val["txs"],\n'
        '            "nonce_records": nonce_count,\n'
        '            "settlement": settlement,\n',
        "cli cmd_spend_one_loaded output",
    )

    p.write_text(s)


def patch_demo_server(root: Path) -> None:
    p = root / "v2-browser-wallet/demo_server_v2.py"
    s = p.read_text()
    s = once(s, "RELAYER = C['relayer']", "RELAYER = C.get('relayer')", "demo_server optional relayer")
    s = once(
        s,
        "    def relay(self, path, body):\n"
        "        base_path = path.split('?', 1)[0]\n"
        "        target = COSIGNER if (COSIGNER and base_path == '/cosign-deposit') else RELAYER\n",
        "    def relay(self, path, body):\n"
        "        base_path = path.split('?', 1)[0]\n"
        "        target = COSIGNER if (COSIGNER and base_path == '/cosign-deposit') else RELAYER\n"
        "        if not target:\n"
        "            return self.send(404, b'relayer disabled', 'text/plain')\n",
        "demo_server relay guard",
    )
    s = once(
        s,
        "                    endpoint=endpoint, provider='test', relayer='/relay', cluster=C.get('cluster', 'localnet'),\n",
        "                    endpoint=endpoint, provider='test', relayer=('/relay' if RELAYER else None), cluster=C.get('cluster', 'localnet'),\n",
        "demo_server config relayer",
    )
    p.write_text(s)


def patch_browser_web(root: Path, wasm_integrity: str | None) -> None:
    # 1. page.js
    pj = root / "v2-browser-wallet/web/page.js"
    s = pj.read_text()
    s = once(
        s,
        "import {un58,transaction,hex,unhex,checkedDeposit,validateEndpoint} from './ordinary.js';",
        "import {un58,transaction,hex,unhex,checkedDeposit,checkedSigned,validateEndpoint} from './ordinary.js';",
        "page.js import checkedSigned",
    )
    s = once(
        s,
        "const relayedMode=!preview||params.get('relayer')!=='0';",
        "let relayedMode=params.get('relayer')!=='0';",
        "page.js relayedMode",
    )
    s = once(
        s,
        "      const expected=unhex(a.message);\n"
        "      const expectedSource=settings.source_token_account||settings.source;\n"
        "      if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');\n"
        "      if(++signatures!==1)throw Error('second provider signature refused');\n"
        "      ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});\n"
        "      const tx=transaction(expected);\n"
        "      const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "      worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});\n",
        "      const expected=unhex(a.message);\n"
        "      if(++signatures!==1)throw Error('second provider signature refused');\n"
        "      if(a.kind==='self-submit-fund'){\n"
        "       if(a.format!=='v0'||!(a.lamports>0&&a.lamports<=600_000_000))throw Error('self-submit funding terms invalid');\n"
        "       ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});\n"
        "       const tx=transaction(expected);\n"
        "       const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');\n"
        "       worker.postMessage({op:'signed-approval',...checkedSigned(signed,expected,connected,bridge_verify),message:a.message,provider_signatures:signatures});\n"
        "      }else{\n"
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
        "   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,run,role,amount,identity,destination:dest,relayer:relay?.base,",
        "   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,run,role,amount,identity,destination:dest,self_submit:!relay,relayer:relay?.base,",
        "page.js pass self_submit",
    )
    s = once(
        s,
        "  if(config.relayer){const f=await(await fetch(config.relayer+'/fees',{cache:'no-store'})).json();const row=f.fee_table.find(r=>r[0]===assetId);if(!row)throw Error('relayer fee table');relay={base:config.relayer,payout:f.payout_account,transfer:row[1],withdrawal:row[2],deposit_sponsor:f.deposit_sponsor||null};}\n",
        "  const wantSelf=params.get('relayer')==='0'||!config.relayer;\n"
        "  relayedMode=!wantSelf;\n"
        "  if(!wantSelf){const f=await(await fetch(config.relayer+'/fees',{cache:'no-store'})).json();const row=f.fee_table.find(r=>r[0]===assetId);if(!row)throw Error('relayer fee table');relay={base:config.relayer,payout:f.payout_account,transfer:row[1],withdrawal:row[2],deposit_sponsor:f.deposit_sponsor||null};}else{relay=null;}\n",
        "page.js connect self_submit",
    )
    pj.write_text(s)

    # 2. rpc_bridge.js
    rb = root / "v2-browser-wallet/web/rpc_bridge.js"
    rs = rb.read_text()
    rs = once(
        rs,
        "  bridge.finish=()=>{",
        "  bridge.selfSubmitRpc=(method,params)=>{\n"
        "    if(!['getLatestBlockhash','getMinimumBalanceForRentExemption','getAccountInfo','getBalance','sendTransaction','getSignatureStatuses','getTransaction'].includes(method))throw Error('self-submit RPC method refused');\n"
        "    return rpc(method,params);\n"
        "  };\n"
        "  bridge.submitSelfFund=(signed,expected)=>{\n"
        "    const wire=unhex(signed.wire),user=wire.subarray(1,65),sent=unhex(signed.message);\n"
        "    if(hex(sent)!==hex(unhex(expected))||signed.provider_signatures!==1||!crypto.verify(connected,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('self-submit fund signature mismatch');\n"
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

    # 3. flow-worker.js
    fw = root / "v2-browser-wallet/web/flow-worker.js"
    fs = fw.read_text()
    fs = once(
        fs,
        "import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,opfs_seal,opfs_open,BrowserPayment,c1_subtrees_range,c2_subtrees_range,folded_subtrees_range} from './pkg/v2_browser_wallet.js';",
        "import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,opfs_seal,opfs_open,BrowserPayment,c1_subtrees_range,c2_subtrees_range,folded_subtrees_range,self_submit_registry_v2_pda,self_submit_init,self_submit_build_open,self_submit_build_chunk,self_submit_build_settle,self_submit_build_close,self_submit_build_sweep} from './pkg/v2_browser_wallet.js';",
        "flow-worker.js wasm imports",
    )
    fs = once(
        fs,
        "import {base58} from './ordinary.js';",
        "import {base58,hex,transferMessage} from './ordinary.js';",
        "flow-worker.js ordinary imports",
    )
    fs = once(
        fs,
        "      const fee={amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;",
        "      const selfSubmit=!!data.self_submit||!data.relayer;\n"
        "      if(selfSubmit){bridge.relayerBase=null;bridge.rpcDestinationFallback=true;}\n"
        "      const fee=selfSubmit?{amount:0,payout:'11111111111111111111111111111111'}:{amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;",
        "flow-worker.js fee selfSubmit",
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
        "      if(selfSubmit){\n"
        "       const tSubmit=performance.now();\n"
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
        "       const fundMsg=transferMessage(data.connected,st.session_pk,needLamports,bhFund);\n"
        "       const fundMsgHex=hex(fundMsg);\n"
        "       const signedFund=await signature({kind:'self-submit-fund',connected:data.connected,lamports:needLamports,session_pk:st.session_pk,message:fundMsgHex,format:'v0'});\n"
        "       const fundSig=bridge.submitSelfFund(signedFund,fundMsgHex);\n"
        "       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});\n"
        "       const waitTx=(sig,wantMeta=false)=>{\n"
        "        const dl=performance.now()+120000;\n"
        "        while(performance.now()<dl){\n"
        "         const r=bridge.selfSubmitRpc('getSignatureStatuses',[[sig],{searchTransactionHistory:true}]).value[0];\n"
        "         if(r&&r.err!==null)throw Error(`tx ${sig} failed: ${JSON.stringify(r.err)}`);\n"
        "         if(r&&(r.confirmationStatus==='confirmed'||r.confirmationStatus==='finalized')){\n"
        "          if(!wantMeta)return {sig,slot:r.slot??null,cu:null};\n"
        "          for(let k=0;k<20;k++){const tx=bridge.selfSubmitRpc('getTransaction',[sig,{encoding:'json',commitment:'confirmed',maxSupportedTransactionVersion:1}]);if(tx)return {sig,slot:tx.slot??r.slot??null,cu:tx.meta?.computeUnitsConsumed??null};}\n"
        "          return {sig,slot:r.slot??null,cu:null};\n"
        "         }\n"
        "         const end=performance.now()+300;while(performance.now()<end){}\n"
        "        }\n"
        "        throw Error('tx confirm timeout '+sig);\n"
        "       };\n"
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
        "          const swBuilt=JSON.parse(self_submit_build_sweep(body,stJson,sessionSeedHex,bhSw,data.connected,BigInt(rem-5000)));\n"
        "          bridge.selfSubmitRpc('sendTransaction',[swBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);waitTx(swBuilt.sig);sweepSig=swBuilt.sig;\n"
        "         }\n"
        "        }catch{}\n"
        "       }\n"
        "       submit_ms=Math.round(performance.now()-tSubmit);\n"
        "       selfMeta={self_submitted:true,funding_payer:data.connected,session_payer:st.session_pk,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk,fund_sig:fundSig,open_sig:openSig,upload_count:uploadSigs.length,close_sig:closeSig,sweep_sig:sweepSig};\n"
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
    fs = once(fs, old_submit_block, new_submit_block, "flow-worker.js submit branch")
    fs = once(
        fs,
        "       verify_sig:verifyTx?.sig??null,\n",
        "       verify_sig:verifyTx?.sig??null,\n"
        "       ...(selfMeta||{}),\n",
        "flow-worker.js outcome selfMeta",
    )
    if wasm_integrity is not None:
        m = re.search(r"WASM_INTEGRITY=['\"](?:sha256|sha384)-[A-Za-z0-9+/=_]+['\"]", fs)
        if not m:
            raise RuntimeError("missing WASM_INTEGRITY in flow-worker.js")
        fs = fs[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + fs[m.end() :]
    fw.write_text(fs)


def main() -> None:
    ap = argparse.ArgumentParser(description="Apply self-submission overlay on top of V2-PIN-9 client tree.")
    ap.add_argument("tree", type=Path)
    ap.add_argument("--wasm-integrity", default=None)
    args = ap.parse_args()
    patch_browser_cargo(args.tree)
    patch_browser_lib(args.tree)
    patch_cli_main(args.tree)
    patch_demo_server(args.tree)
    patch_browser_web(args.tree, args.wasm_integrity)
    print("overlay_self_submit.py applied cleanly")


if __name__ == "__main__":
    main()

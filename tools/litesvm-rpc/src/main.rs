//! Local Solana JSON-RPC server backed by LiteSVM 0.16.0 (Agave 4.2.1 runtime).
//!
//! Executes the pinned Aspis V2-PIN-4 sBPF v3 ELFs (`aspis_pool.so`,
//! `aspis_r1_cost_probe_program.so`), sBPF v0 support ELFs (`aspis_registry.so`,
//! `aspis_upload.so`, `spl_noop.so`), and LiteSVM's built-in SPL Token / ATA
//! programs with real Ed25519 signature verification (`with_sigverify(true)`),
//! strict compute-unit cap (`1,299,999` CU), `256 KiB` heap, and full legacy +
//! SIMD-0385 v1 transaction support.
//!
//! No network access, no validator cluster, throwaway test keys only.

use anyhow::{anyhow, Result};
use base64::{engine::general_purpose::STANDARD, Engine};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_address::Address;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_transaction::versioned::{TransactionVersion, VersionedTransaction};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    path::Path,
    str::FromStr,
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

struct RecordedTx {
    slot: u64,
    tx_json: Value,
}

struct State {
    svm: LiteSVM,
    slot: u64,
    genesis_hash: String,
    txs: BTreeMap<String, RecordedTx>,
    /// Chronological (oldest -> newest) list of (signature, slot) per touched address.
    sigs_by_addr: BTreeMap<String, Vec<(String, u64)>>,
}

impl State {
    fn new(programs: &[(Address, Vec<u8>, String)], cu_limit: u64, heap_size: u32) -> Result<Self> {
        let mut svm = LiteSVM::new()
            .with_sigverify(true)
            .with_transaction_history(20_000);
        let mut cb = ComputeBudget::new_with_defaults(false);
        cb.compute_unit_limit = cu_limit;
        cb.heap_size = heap_size;
        svm = svm.with_compute_budget(cb);
        let start_slot = 150u64;
        svm.warp_to_slot(start_slot);

        let mut gh = Sha256::new();
        gh.update(b"aspis-v2-litesvm-rpc-genesis");
        for (prog_id, elf, label) in programs {
            let digest: [u8; 32] = Sha256::digest(elf).into();
            gh.update(prog_id.as_ref());
            gh.update(digest);
            svm.add_program(*prog_id, elf)
                .map_err(|e| anyhow!("add_program {label} ({prog_id}): {e:?}"))?;
            let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
            eprintln!("litesvm_rpc_v2: loaded {label} at {prog_id} ({} B, sha256={hex})", elf.len());
        }
        let genesis_bytes: [u8; 32] = gh.finalize().into();
        let genesis_hash = bs58::encode(genesis_bytes).into_string();

        Ok(Self {
            svm,
            slot: start_slot,
            genesis_hash,
            txs: BTreeMap::new(),
            sigs_by_addr: BTreeMap::new(),
        })
    }

    fn bump_slot(&mut self) {
        self.slot += 1;
        self.svm.warp_to_slot(self.slot);
    }

    fn account_to_json(acct: &solana_account::Account) -> Value {
        json!({
            "lamports": acct.lamports,
            "owner": acct.owner.to_string(),
            "data": [STANDARD.encode(&acct.data), "base64"],
            "executable": acct.executable,
            "rentEpoch": acct.rent_epoch,
            "space": acct.data.len(),
        })
    }

    fn record_tx(
        &mut self,
        sig: String,
        slot: u64,
        touched: &BTreeSet<String>,
        tx_json: Value,
    ) {
        self.txs.insert(sig.clone(), RecordedTx { slot, tx_json });
        for addr in touched {
            self.sigs_by_addr
                .entry(addr.clone())
                .or_default()
                .push((sig.clone(), slot));
        }
    }
}

fn parse_addr(s: &str) -> Result<Address, String> {
    Address::from_str(s).map_err(|e| format!("bad pubkey {s}: {e}"))
}

fn handle_rpc(state: &Arc<Mutex<State>>, req: &Value) -> Value {
    let id = req.get("id").cloned().unwrap_or(json!(1));
    let method = match req.get("method").and_then(Value::as_str) {
        Some(m) => m,
        None => return json!({"jsonrpc":"2.0","id":id,"error":{"code":-32600,"message":"missing method"}}),
    };
    let params = req.get("params").and_then(Value::as_array).cloned().unwrap_or_default();

    let res: Result<Value, (i64, String, Option<Value>)> = (|| {
        let mut st = state.lock().unwrap();
        match method {
            "getHealth" => Ok(json!("ok")),
            "getGenesisHash" => Ok(json!(st.genesis_hash)),
            "getSlot" | "getBlockHeight" => Ok(json!(st.slot)),
            // Test control (V2-PIN-6 expiry tests): move the clock forward by params[0] slots without a transaction.
            "aspisWarpSlot" => {
                let n = params.first().and_then(Value::as_u64).ok_or((-32602, "slots must be a number".to_string(), None))?;
                st.slot += n;
                let slot = st.slot;
                st.svm.warp_to_slot(slot);
                Ok(json!(slot))
            }
            // Test control (Client R19 deposit-limits tests): set UpgradeableLoader ProgramData upgrade authority.
            "aspisSetProgramAuthority" => {
                let prog_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing programId".to_string(), None))?;
                let prog = parse_addr(prog_s).map_err(|e| (-32602, e, None))?;
                let loader = parse_addr("BPFLoaderUpgradeab1e11111111111111111111111").unwrap();
                let (pd, _) = Address::find_program_address(&[prog.as_ref()], &loader);
                let mut acct = st.svm.get_account(&pd).ok_or((-32602, "ProgramData not found".to_string(), None))?;
                if acct.data.len() < 45 {
                    return Err((-32602, "ProgramData too short".to_string(), None));
                }
                match params.get(1).and_then(Value::as_str) {
                    Some(auth_s) => {
                        let auth = parse_addr(auth_s).map_err(|e| (-32602, e, None))?;
                        acct.data[12] = 1;
                        acct.data[13..45].copy_from_slice(auth.as_ref());
                    }
                    None => {
                        acct.data[12] = 0;
                        acct.data[13..45].fill(0);
                    }
                }
                st.svm.set_account(pd, acct).map_err(|e| (-32000, format!("set_account: {e:?}"), None))?;
                Ok(json!({"programdata": pd.to_string(), "slot": st.slot}))
            }
            // Test control (Client R19 mid-session upgrade test): replace program ELF in place,
            // advance ProgramData deploy_slot, and preserve/set upgrade authority.
            "aspisUpgradeProgram" => {
                let prog_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing programId".to_string(), None))?;
                let elf_path = params.get(1).and_then(Value::as_str).ok_or((-32602, "missing elf path".to_string(), None))?;
                let prog = parse_addr(prog_s).map_err(|e| (-32602, e, None))?;
                let elf = fs::read(Path::new(elf_path)).map_err(|e| (-32602, format!("read elf: {e}"), None))?;
                let loader = parse_addr("BPFLoaderUpgradeab1e11111111111111111111111").unwrap();
                let (pd, _) = Address::find_program_address(&[prog.as_ref()], &loader);
                let prev_auth: Option<[u8; 32]> = st.svm.get_account(&pd).and_then(|a| {
                    if a.data.len() >= 45 && a.data[12] == 1 {
                        Some(a.data[13..45].try_into().unwrap())
                    } else {
                        None
                    }
                });
                st.bump_slot();
                let new_slot = st.slot;
                st.svm.add_program(prog, &elf).map_err(|e| (-32000, format!("add_program: {e:?}"), None))?;
                if let Some(mut pd_acct) = st.svm.get_account(&pd) {
                    if pd_acct.data.len() >= 45 {
                        pd_acct.data[4..12].copy_from_slice(&new_slot.to_le_bytes());
                        if let Some(auth_s) = params.get(2).and_then(Value::as_str) {
                            let auth = parse_addr(auth_s).map_err(|e| (-32602, e, None))?;
                            pd_acct.data[12] = 1;
                            pd_acct.data[13..45].copy_from_slice(auth.as_ref());
                        } else if let Some(prev) = prev_auth {
                            pd_acct.data[12] = 1;
                            pd_acct.data[13..45].copy_from_slice(&prev);
                        }
                        st.svm.set_account(pd, pd_acct).map_err(|e| (-32000, format!("set_account: {e:?}"), None))?;
                    }
                }
                let digest: [u8; 32] = Sha256::digest(&elf).into();
                let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
                Ok(json!({"program": prog.to_string(), "programdata": pd.to_string(), "slot": new_slot, "bytes": elf.len(), "sha256": hex}))
            }
            "getLatestBlockhash" => {
                let bh = st.svm.latest_blockhash().to_string();
                Ok(json!({
                    "context": {"slot": st.slot},
                    "value": {
                        "blockhash": bh,
                        "lastValidBlockHeight": st.slot + 150,
                    }
                }))
            }
            "getFeeForMessage" => Ok(json!({"context": {"slot": st.slot}, "value": 5000})),
            "getMinimumBalanceForRentExemption" => {
                let len = params.first().and_then(Value::as_u64).unwrap_or(0) as usize;
                let rent = st.svm.minimum_balance_for_rent_exemption(len);
                Ok(json!(rent))
            }
            "getBalance" => {
                let addr_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing address".into(), None))?;
                let addr = parse_addr(addr_s).map_err(|e| (-32602, e, None))?;
                let bal = st.svm.get_balance(&addr).unwrap_or(0);
                Ok(json!({"context": {"slot": st.slot}, "value": bal}))
            }
            "getAccountInfo" => {
                let addr_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing address".into(), None))?;
                let addr = parse_addr(addr_s).map_err(|e| (-32602, e, None))?;
                let slice_opt = params.get(1).and_then(|o| o.get("dataSlice")).map(|ds| {
                    let off = ds.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;
                    let len = ds.get("length").and_then(Value::as_u64).unwrap_or(0) as usize;
                    (off, len)
                });
                let val = st.svm.get_account(&addr).map(|mut a| {
                    let orig_space = a.data.len();
                    if let Some((off, len)) = slice_opt {
                        let start = off.min(a.data.len());
                        let end = start.saturating_add(len).min(a.data.len());
                        a.data = a.data[start..end].to_vec();
                    }
                    let mut j = State::account_to_json(&a);
                    j["space"] = json!(orig_space);
                    j
                });
                Ok(json!({"context": {"slot": st.slot}, "value": val}))
            }
            "getMultipleAccounts" => {
                let arr = params.first().and_then(Value::as_array).ok_or((-32602, "missing addresses".into(), None))?;
                let mut vals = Vec::with_capacity(arr.len());
                for item in arr {
                    let s = item.as_str().ok_or((-32602, "address must be string".into(), None))?;
                    let addr = parse_addr(s).map_err(|e| (-32602, e, None))?;
                    vals.push(st.svm.get_account(&addr).map(|a| State::account_to_json(&a)).unwrap_or(Value::Null));
                }
                Ok(json!({"context": {"slot": st.slot}, "value": vals}))
            }
            "getTokenAccountBalance" => {
                let addr_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing token account".into(), None))?;
                let addr = parse_addr(addr_s).map_err(|e| (-32602, e, None))?;
                let acct = st.svm.get_account(&addr).ok_or((-32602, "could not find token account".into(), None))?;
                if acct.data.len() < 72 {
                    return Err((-32602, "not a token account".into(), None));
                }
                let mint_bytes: [u8; 32] = acct.data[0..32].try_into().unwrap();
                let amount = u64::from_le_bytes(acct.data[64..72].try_into().unwrap());
                let mint_addr = Address::new_from_array(mint_bytes);
                let decimals = st.svm.get_account(&mint_addr)
                    .and_then(|m| m.data.get(44).copied())
                    .unwrap_or(0);
                let divisor = 10f64.powi(decimals as i32);
                let ui_amount = (amount as f64) / divisor;
                let ui_string = if decimals == 0 {
                    amount.to_string()
                } else {
                    let scale = 10u64.pow(decimals as u32);
                    let whole = amount / scale;
                    let frac = amount % scale;
                    format!("{whole}.{frac:0width$}", width = decimals as usize)
                        .trim_end_matches('0')
                        .trim_end_matches('.')
                        .to_string()
                };
                Ok(json!({
                    "context": {"slot": st.slot},
                    "value": {
                        "amount": amount.to_string(),
                        "decimals": decimals,
                        "uiAmount": ui_amount,
                        "uiAmountString": ui_string,
                    }
                }))
            }
            "getProgramAccounts" => {
                let prog_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing programId".into(), None))?;
                let prog = parse_addr(prog_s).map_err(|e| (-32602, e, None))?;
                let opts = params.get(1).cloned().unwrap_or(json!({}));
                let with_ctx = opts.get("withContext").and_then(Value::as_bool).unwrap_or(false);
                let filters = opts.get("filters").and_then(Value::as_array).cloned().unwrap_or_default();

                let mut out = Vec::new();
                for (pubkey, acct) in st.svm.get_program_accounts(&prog) {
                    let mut keep = true;
                    for f in &filters {
                        if let Some(sz) = f.get("dataSize").and_then(Value::as_u64) {
                            if acct.data.len() as u64 != sz {
                                keep = false;
                                break;
                            }
                        }
                        if let Some(mc) = f.get("memcmp") {
                            let off = mc.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;
                            let bytes_s = mc.get("bytes").and_then(Value::as_str).unwrap_or("");
                            let enc = mc.get("encoding").and_then(Value::as_str).unwrap_or("base58");
                            let needle = if enc == "base64" {
                                STANDARD.decode(bytes_s).unwrap_or_default()
                            } else {
                                bs58::decode(bytes_s).into_vec().unwrap_or_default()
                            };
                            if off + needle.len() > acct.data.len() || acct.data[off..off + needle.len()] != needle[..] {
                                keep = false;
                                break;
                            }
                        }
                    }
                    if keep {
                        out.push(json!({
                            "pubkey": pubkey.to_string(),
                            "account": State::account_to_json(&acct),
                        }));
                    }
                }
                if with_ctx {
                    Ok(json!({"context": {"slot": st.slot}, "value": out}))
                } else {
                    Ok(json!(out))
                }
            }
            "requestAirdrop" => {
                let addr_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing address".into(), None))?;
                let lamports = params.get(1).and_then(Value::as_u64).ok_or((-32602, "missing lamports".into(), None))?;
                let addr = parse_addr(addr_s).map_err(|e| (-32602, e, None))?;
                let pre = st.svm.get_balance(&addr).unwrap_or(0);
                let meta = st.svm.airdrop(&addr, lamports)
                    .map_err(|e| (-32002, format!("airdrop failed: {e:?}"), None))?;
                let post = st.svm.get_balance(&addr).unwrap_or(0);
                let sig = meta.signature.to_string();
                let slot = st.slot;
                let mut touched = BTreeSet::new();
                touched.insert(addr.to_string());
                let tx_json = json!({
                    "slot": slot,
                    "blockTime": null,
                    "version": "legacy",
                    "meta": {
                        "err": null,
                        "fee": meta.fee,
                        "computeUnitsConsumed": meta.compute_units_consumed,
                        "logMessages": meta.logs,
                        "preBalances": [pre],
                        "postBalances": [post],
                        "innerInstructions": [],
                        "loadedAddresses": {"writable": [], "readonly": []},
                    },
                    "transaction": {
                        "signatures": [sig],
                        "message": {
                            "accountKeys": [addr.to_string()],
                            "header": {"numRequiredSignatures": 1, "numReadonlySignedAccounts": 0, "numReadonlyUnsignedAccounts": 0},
                            "instructions": [],
                            "recentBlockhash": st.svm.latest_blockhash().to_string(),
                        }
                    }
                });
                st.record_tx(sig.clone(), slot, &touched, tx_json);
                st.bump_slot();
                Ok(json!(sig))
            }
            "simulateTransaction" => {
                let b64 = params.first().and_then(Value::as_str).ok_or((-32602, "missing tx".into(), None))?;
                let raw = STANDARD.decode(b64).map_err(|e| (-32602, format!("base64: {e}"), None))?;
                let tx: VersionedTransaction = wincode::deserialize(&raw)
                    .map_err(|e| (-32602, format!("tx decode: {e}"), None))?;
                match st.svm.simulate_transaction(tx) {
                    Ok(sim) => {
                        let ret = if sim.meta.return_data.data.is_empty() {
                            Value::Null
                        } else {
                            json!({
                                "programId": sim.meta.return_data.program_id.to_string(),
                                "data": [STANDARD.encode(&sim.meta.return_data.data), "base64"],
                            })
                        };
                        Ok(json!({
                            "context": {"slot": st.slot},
                            "value": {
                                "err": null,
                                "logs": sim.meta.logs,
                                "unitsConsumed": sim.meta.compute_units_consumed,
                                "returnData": ret,
                            }
                        }))
                    }
                    Err(fail) => Ok(json!({
                        "context": {"slot": st.slot},
                        "value": {
                            "err": format!("{:?}", fail.err),
                            "logs": fail.meta.logs,
                            "unitsConsumed": fail.meta.compute_units_consumed,
                            "returnData": null,
                        }
                    })),
                }
            }
            "sendTransaction" => {
                let b64 = params.first().and_then(Value::as_str).ok_or((-32602, "missing tx".into(), None))?;
                let raw = STANDARD.decode(b64).map_err(|e| (-32602, format!("base64: {e}"), None))?;
                let tx: VersionedTransaction = wincode::deserialize(&raw)
                    .map_err(|e| (-32602, format!("tx decode: {e}"), None))?;

                let keys: Vec<Address> = tx.message.static_account_keys().to_vec();
                let key_strs: Vec<String> = keys.iter().map(|k| k.to_string()).collect();
                let pre_balances: Vec<u64> = keys.iter().map(|k| st.svm.get_balance(k).unwrap_or(0)).collect();
                let header = *tx.message.header();
                let recent_bh = tx.message.recent_blockhash().to_string();
                let sigs_strs: Vec<String> = tx.signatures.iter().map(|s| s.to_string()).collect();
                let version_val = match tx.version() {
                    TransactionVersion::LEGACY => json!("legacy"),
                    TransactionVersion::Number(n) => json!(n),
                };
                let ixs_json: Vec<Value> = tx.message.instructions().iter().map(|ix| {
                    json!({
                        "programIdIndex": ix.program_id_index,
                        "accounts": ix.accounts,
                        "data": bs58::encode(&ix.data).into_string(),
                        "stackHeight": null,
                    })
                }).collect();

                let meta = st.svm.send_transaction(tx).map_err(|fail| {
                    let msg = format!("Transaction simulation failed: {:?} | logs: {:?}", fail.err, fail.meta.logs);
                    (
                        -32002,
                        msg,
                        Some(json!({
                            "err": format!("{:?}", fail.err),
                            "logs": fail.meta.logs,
                            "unitsConsumed": fail.meta.compute_units_consumed,
                        })),
                    )
                })?;

                let post_balances: Vec<u64> = keys.iter().map(|k| st.svm.get_balance(k).unwrap_or(0)).collect();
                let sig = meta.signature.to_string();
                let slot = st.slot;
                let ret_json = if meta.return_data.data.is_empty() {
                    Value::Null
                } else {
                    json!({
                        "programId": meta.return_data.program_id.to_string(),
                        "data": [STANDARD.encode(&meta.return_data.data), "base64"],
                    })
                };
                let tx_json = json!({
                    "slot": slot,
                    "blockTime": null,
                    "version": version_val,
                    "meta": {
                        "err": null,
                        "fee": meta.fee,
                        "computeUnitsConsumed": meta.compute_units_consumed,
                        "logMessages": meta.logs,
                        "returnData": ret_json,
                        "preBalances": pre_balances,
                        "postBalances": post_balances,
                        "innerInstructions": [],
                        "loadedAddresses": {"writable": [], "readonly": []},
                    },
                    "transaction": {
                        "signatures": sigs_strs,
                        "message": {
                            "accountKeys": key_strs,
                            "header": {
                                "numRequiredSignatures": header.num_required_signatures,
                                "numReadonlySignedAccounts": header.num_readonly_signed_accounts,
                                "numReadonlyUnsignedAccounts": header.num_readonly_unsigned_accounts,
                            },
                            "instructions": ixs_json,
                            "recentBlockhash": recent_bh,
                        }
                    }
                });
                let touched: BTreeSet<String> = key_strs.into_iter().collect();
                st.record_tx(sig.clone(), slot, &touched, tx_json);
                st.bump_slot();
                Ok(json!(sig))
            }
            "getSignatureStatuses" => {
                let arr = params.first().and_then(Value::as_array).ok_or((-32602, "missing signatures".into(), None))?;
                let mut vals = Vec::with_capacity(arr.len());
                for item in arr {
                    let s = item.as_str().unwrap_or("");
                    if let Some(rec) = st.txs.get(s) {
                        vals.push(json!({
                            "slot": rec.slot,
                            "confirmations": null,
                            "err": null,
                            "confirmationStatus": "finalized",
                            "status": {"Ok": null},
                        }));
                    } else {
                        vals.push(Value::Null);
                    }
                }
                Ok(json!({"context": {"slot": st.slot}, "value": vals}))
            }
            "getSignaturesForAddress" => {
                let addr_s = params.first().and_then(Value::as_str).ok_or((-32602, "missing address".into(), None))?;
                let opts = params.get(1).cloned().unwrap_or(json!({}));
                let limit = opts.get("limit").and_then(Value::as_u64).unwrap_or(1000) as usize;
                let before = opts.get("before").and_then(Value::as_str);
                let until = opts.get("until").and_then(Value::as_str);

                let list = st.sigs_by_addr.get(addr_s).cloned().unwrap_or_default();
                let mut rows = Vec::new();
                let mut past_before = before.is_none();
                for (sig, slot) in list.into_iter().rev() {
                    if !past_before {
                        if Some(sig.as_str()) == before {
                            past_before = true;
                        }
                        continue;
                    }
                    if Some(sig.as_str()) == until {
                        break;
                    }
                    rows.push(json!({
                        "signature": sig,
                        "slot": slot,
                        "err": null,
                        "memo": null,
                        "blockTime": null,
                        "confirmationStatus": "finalized",
                    }));
                    if rows.len() >= limit {
                        break;
                    }
                }
                Ok(json!(rows))
            }
            "getTransaction" => {
                let sig = params.first().and_then(Value::as_str).ok_or((-32602, "missing signature".into(), None))?;
                Ok(st.txs.get(sig).map(|r| r.tx_json.clone()).unwrap_or(Value::Null))
            }
            other => Err((-32601, format!("method not supported: {other}"), None)),
        }
    })();

    match res {
        Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
        Err((code, message, data)) => {
            let mut err = json!({"code": code, "message": message});
            if let Some(d) = data {
                err["data"] = d;
            }
            json!({"jsonrpc": "2.0", "id": id, "error": err})
        }
    }
}

fn read_http_request(stream: &mut TcpStream) -> Option<(String, Vec<u8>)> {
    let mut buf = Vec::with_capacity(4096);
    let mut tmp = [0u8; 4096];
    let header_end;
    loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = pos + 4;
            break;
        }
        if buf.len() > 256 * 1024 {
            return None;
        }
    }
    let header_str = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut content_len = 0usize;
    for line in header_str.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    while buf.len() < header_end + content_len {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&tmp[..n]);
    }
    let first_line = header_str.lines().next().unwrap_or("").to_string();
    let body = buf[header_end..buf.len().min(header_end + content_len)].to_vec();
    Some((first_line, body))
}

fn write_http_response(stream: &mut TcpStream, status: &str, content_type: &str, body: &[u8]) {
    let hdr = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Headers: Content-Type\r\nAccess-Control-Allow-Methods: POST, GET, OPTIONS\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(hdr.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

fn handle_conn(mut stream: TcpStream, state: Arc<Mutex<State>>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(30)));
    let Some((first_line, body)) = read_http_request(&mut stream) else {
        return;
    };
    if first_line.starts_with("OPTIONS ") {
        write_http_response(&mut stream, "204 No Content", "text/plain", b"");
        return;
    }
    if first_line.starts_with("GET /health") {
        write_http_response(&mut stream, "200 OK", "text/plain", b"ok");
        return;
    }
    let parsed: Value = match serde_json::from_slice(&body) {
        Ok(v) => v,
        Err(e) => {
            let err = json!({"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":format!("parse error: {e}")}}).to_string();
            write_http_response(&mut stream, "400 Bad Request", "application/json", err.as_bytes());
            return;
        }
    };
    let reply = if let Some(batch) = parsed.as_array() {
        Value::Array(batch.iter().map(|req| handle_rpc(&state, req)).collect())
    } else {
        handle_rpc(&state, &parsed)
    };
    let out = serde_json::to_vec(&reply).unwrap();
    write_http_response(&mut stream, "200 OK", "application/json", &out);
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let mut listen = "127.0.0.1:8899".to_string();
    let mut cu_limit = 1_299_999u64;
    let mut heap_size = 256u32 * 1024;
    let mut programs: Vec<(Address, Vec<u8>, String)> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--listen" => {
                listen = args[i + 1].clone();
                i += 2;
            }
            "--cu-limit" => {
                cu_limit = args[i + 1].parse()?;
                i += 2;
            }
            "--heap-size" => {
                heap_size = args[i + 1].parse()?;
                i += 2;
            }
            "--program" => {
                let spec = &args[i + 1];
                let (pk_s, path_s) = spec
                    .split_once(':')
                    .ok_or_else(|| anyhow!("--program expects PUBKEY:PATH, got {spec}"))?;
                let addr = Address::from_str(pk_s)?;
                let elf = fs::read(Path::new(path_s))?;
                let label = Path::new(path_s)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(path_s)
                    .to_string();
                programs.push((addr, elf, label));
                i += 2;
            }
            other => return Err(anyhow!("unknown argument: {other}")),
        }
    }

    let state = Arc::new(Mutex::new(State::new(&programs, cu_limit, heap_size)?));

    // Advance slot every 150ms so time/slot-gated instructions (e.g., registry activation) progress.
    let ticker_state = Arc::clone(&state);
    thread::spawn(move || loop {
        thread::sleep(Duration::from_millis(150));
        if let Ok(mut st) = ticker_state.lock() {
            st.bump_slot();
        }
    });

    let listener = TcpListener::bind(&listen)?;
    eprintln!("litesvm_rpc_v2 listening on http://{listen} (cu_limit={cu_limit}, heap_size={heap_size}, sigverify=true)");
    for conn in listener.incoming() {
        if let Ok(stream) = conn {
            let st = Arc::clone(&state);
            thread::spawn(move || handle_conn(stream, st));
        }
    }
    Ok(())
}

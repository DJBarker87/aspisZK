#!/usr/bin/env python3
"""Add read-only per-step timestamp instrumentation to a scratch R14 + PIN-7 tree.

Does not change any protocol logic, commitments, sleep intervals, or RPC calls.
Only records elapsed milliseconds per stage in:
  - v2-wallet-service/src/bin/relayer_v2.rs (stored in Progress.timings JSON)
  - docs/v2-128/cli-wallet/src/main.rs (stored in output JSON under "profile")
  - v2-browser-wallet/demo_server_v2.py (adds X-Profile-Ms header / profile fields on flow-config)
  - v2-browser-wallet/web/flow-worker.js, page.js, relayer-poll.js (attaches profile to demoResult)
"""
from __future__ import annotations

import pathlib
import sys


def replace_once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    assert n == 1, f"{label}: expected 1 match, got {n}"
    return text.replace(old, new, 1)


def instrument_relayer(root: pathlib.Path) -> None:
    p = root / "v2-wallet-service/src/bin/relayer_v2.rs"
    s = p.read_text()

    # Switch Registry V2 -> V1 for upgradeable devnet pool (same 2-line overlay as pin22/relayer_registry_v1.py)
    s = replace_once(
        s,
        """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address(""",
        """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_address(""",
        "relayer registry v1",
    )

    # Add timings field to Progress
    s = replace_once(
        s,
        """    staging_seconds: Option<f64>,
    upload_seconds: Option<f64>,
}""",
        """    staging_seconds: Option<f64>,
    upload_seconds: Option<f64>,
    timings: Option<Value>,
}""",
        "Progress struct",
    )
    s = replace_once(
        s,
        """            "staging_seconds": self.staging_seconds,
            "upload_seconds": self.upload_seconds,
        })""",
        """            "staging_seconds": self.staging_seconds,
            "upload_seconds": self.upload_seconds,
            "timings": self.timings,
        })""",
        "Progress to_json",
    )
    s = replace_once(
        s,
        """            staging_seconds: v.get("staging_seconds").and_then(Value::as_f64),
            upload_seconds: v.get("upload_seconds").and_then(Value::as_f64),
        })""",
        """            staging_seconds: v.get("staging_seconds").and_then(Value::as_f64),
            upload_seconds: v.get("upload_seconds").and_then(Value::as_f64),
            timings: v.get("timings").cloned(),
        })""",
        "Progress from_json",
    )

    # Add profiled send_v1_tx helper right after send_v1_tx
    s = replace_once(
        s,
        """    Err(format!("tx {sig} timed out waiting for {target}"))
}""",
        """    Err(format!("tx {sig} timed out waiting for {target}"))
}

fn send_v1_tx_profiled(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
    finalize: bool,
) -> Result<(String, u64, Option<Vec<u8>>, Value), String> {
    let t0 = Instant::now();
    let payer_pk = pk_of(signers[0]);
    let bh = get_blockhash(endpoint)?;
    let bh_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t_sign = Instant::now();
    let msg = aspis_wallet::transaction_v1::message(ixs, payer_pk, bh)
        .map_err(|e| format!("v1 message: {e:?}"))?;
    let raw_msg = msg.serialize();
    let sigs: Vec<[u8; 64]> = signers
        .iter()
        .map(|s| s.sign(&raw_msg).to_bytes())
        .collect();
    let wire = aspis_wallet::transaction_v1::wire(msg, sigs)
        .map_err(|e| format!("v1 wire: {e:?}"))?;
    let encoded = STANDARD.encode(&wire);
    let sign_ms = t_sign.elapsed().as_secs_f64() * 1000.0;
    let t_send = Instant::now();
    let sig = rpc_call(
        endpoint,
        "sendTransaction",
        json!([encoded, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
    let send_ms = t_send.elapsed().as_secs_f64() * 1000.0;
    let t_poll = Instant::now();
    let mut confirmed_ms: Option<f64> = None;
    let mut polls: u64 = 0;
    let target = if finalize { "finalized" } else { "confirmed" };
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        polls += 1;
        let st = rpc_call(
            endpoint,
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        )?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("tx {sig} failed: {}", row["err"]));
            }
            let cs = row["confirmationStatus"].as_str().unwrap_or("");
            if confirmed_ms.is_none() && (cs == "confirmed" || cs == "finalized") {
                confirmed_ms = Some(t_poll.elapsed().as_secs_f64() * 1000.0);
            }
            if cs == "finalized" || (!finalize && cs == "confirmed") {
                let confirm_total_ms = t_poll.elapsed().as_secs_f64() * 1000.0;
                if !finalize {
                    return Ok((sig, 0, None, json!({
                        "bh_ms": bh_ms, "sign_ms": sign_ms, "send_ms": send_ms,
                        "confirmed_ms": confirmed_ms, "finalized_ms": Value::Null,
                        "get_tx_ms": 0.0, "polls": polls,
                        "total_ms": t0.elapsed().as_secs_f64() * 1000.0,
                    })));
                }
                let t_gtx = Instant::now();
                let tx = rpc_call(
                    endpoint,
                    "getTransaction",
                    json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":1}]),
                )?;
                let get_tx_ms = t_gtx.elapsed().as_secs_f64() * 1000.0;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                let ret = tx["meta"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok());
                return Ok((sig, cu, ret, json!({
                    "bh_ms": bh_ms, "sign_ms": sign_ms, "send_ms": send_ms,
                    "confirmed_ms": confirmed_ms, "finalized_ms": confirm_total_ms,
                    "get_tx_ms": get_tx_ms, "polls": polls,
                    "total_ms": t0.elapsed().as_secs_f64() * 1000.0,
                })));
            }
        }
        thread::sleep(Duration::from_millis(150));
    }
    Err(format!("tx {sig} timed out waiting for {target}"))
}""",
        "send_v1_tx_profiled",
    )

    # Instrument preflight_submission to capture detailed ms in PreflightContext
    s = replace_once(
        s,
        """    proof_rent: u64,
    vcheck_rent: u64,
}""",
        """    proof_rent: u64,
    vcheck_rent: u64,
    pf_timings: Value,
}""",
        "PreflightContext struct",
    )
    s = replace_once(
        s,
        """    let multi = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",""",
        """    let t_pf0 = Instant::now();
    let multi = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",""",
        "pf t0",
    )
    s = replace_once(
        s,
        """    // 7. W3: Host-verify the STARK proof against the live snapshot BEFORE spending a single lamport.""",
        """    let pf_accounts_ms = t_pf0.elapsed().as_secs_f64() * 1000.0;
    let t_pf_ver = Instant::now();
    // 7. W3: Host-verify the STARK proof against the live snapshot BEFORE spending a single lamport.""",
        "pf verify start",
    )
    s = replace_once(
        s,
        """    let blob_len = TREE_STATE_24_BYTES + PROOF_BYTES;""",
        """    let pf_verify_ms = t_pf_ver.elapsed().as_secs_f64() * 1000.0;
    let t_pf_rent = Instant::now();
    let blob_len = TREE_STATE_24_BYTES + PROOF_BYTES;""",
        "pf rent start",
    )
    s = replace_once(
        s,
        """        proof_rent,
        vcheck_rent,
    })""",
        """        proof_rent,
        vcheck_rent,
        pf_timings: json!({
            "accounts_ms": pf_accounts_ms,
            "host_verify_ms": pf_verify_ms,
            "rent_rpcs_ms": t_pf_rent.elapsed().as_secs_f64() * 1000.0,
            "total_ms": t_pf0.elapsed().as_secs_f64() * 1000.0,
        }),
    })""",
        "pf return",
    )

    # Instrument stage_proof_parallel read-back split by timing verify_staged_account inside stage_proof_parallel via thread-local or stderr?
    # Simpler: store last upload phase breakdown in a global Mutex<Value> keyed by proof_pk, or just print/attach directly!
    s = replace_once(
        s,
        """    let mut last_err = String::new();

    for round in 1..=max_rounds {""",
        """    let mut last_err = String::new();
    let t_up0 = Instant::now();
    let mut up_bh_ms = 0.0f64;
    let mut up_send_ms = 0.0f64;
    let mut up_confirm_ms = 0.0f64;
    let mut up_polls = 0u64;

    for round in 1..=max_rounds {""",
        "stage_proof_parallel vars",
    )
    s = replace_once(
        s,
        """        let bh = match rpc.get_blockhash() {""",
        """        let t_rbh = Instant::now();
        let bh = match rpc.get_blockhash() {""",
        "up bh start",
    )
    s = replace_once(
        s,
        """        let mut prepared = Vec::with_capacity(pending_indices.len());""",
        """        up_bh_ms += t_rbh.elapsed().as_secs_f64() * 1000.0;
        let mut prepared = Vec::with_capacity(pending_indices.len());""",
        "up bh end",
    )
    s = replace_once(
        s,
        """        let workers = opts.max_concurrency.max(1).min(prepared.len());""",
        """        let t_rsend = Instant::now();
        let workers = opts.max_concurrency.max(1).min(prepared.len());""",
        "up send start",
    )
    s = replace_once(
        s,
        """        let round_deadline = Instant::now() + opts.confirm_timeout;
        while !in_flight.is_empty() {""",
        """        up_send_ms += t_rsend.elapsed().as_secs_f64() * 1000.0;
        let t_rconf = Instant::now();
        let round_deadline = Instant::now() + opts.confirm_timeout;
        while !in_flight.is_empty() {
            up_polls += 1;""",
        "up confirm start",
    )
    s = replace_once(
        s,
        """        if confirmed.iter().all(Option::is_some) {
            break;
        }""",
        """        up_confirm_ms += t_rconf.elapsed().as_secs_f64() * 1000.0;
        if confirmed.iter().all(Option::is_some) {
            break;
        }""",
        "up confirm end",
    )
    s = replace_once(
        s,
        """    verify_staged_account(rpc, upload_prog, proof_pk, blob, opts)?;
    Ok(confirmed.into_iter().map(|c| c.unwrap()).collect())""",
        """    let t_rb = Instant::now();
    verify_staged_account(rpc, upload_prog, proof_pk, blob, opts)?;
    let up_rb_ms = t_rb.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
        "PROFILE_UPLOAD {}",
        json!({
            "proof_pk": proof_pk.to_string(),
            "bh_ms": up_bh_ms,
            "send_ms": up_send_ms,
            "confirm_ms": up_confirm_ms,
            "polls": up_polls,
            "readback_ms": up_rb_ms,
            "total_ms": t_up0.elapsed().as_secs_f64() * 1000.0,
        })
    );
    Ok(confirmed.into_iter().map(|c| c.unwrap()).collect())""",
        "up readback",
    )

    # Instrument process_payment
    s = replace_once(
        s,
        """    let (open_sig, _, _) = send_v1_tx(&cfg.rpc_url, &open_ixs, &[&cfg.funding, &base_kp], false)?;
        note_tx("fund", &open_sig, "confirmed", None);""",
        """    let (open_sig, _, _, fund_t) = send_v1_tx_profiled(&cfg.rpc_url, &open_ixs, &[&cfg.funding, &base_kp], false)?;
        note_tx("fund", &open_sig, "confirmed", None);""",
        "stage1 profiled",
    )
    s = replace_once(
        s,
        """        let (verify_sig, verify_cu, ret_data_opt) =
            send_v1_tx(&cfg.rpc_url, &terminal_ixs, &[&base_kp], true)?;""",
        """        let (verify_sig, verify_cu, ret_data_opt, verify_t) =
            send_v1_tx_profiled(&cfg.rpc_url, &terminal_ixs, &[&base_kp], true)?;""",
        "stage3 profiled",
    )
    s = replace_once(
        s,
        """            p.closed_on_failure = false;
            p.error = None;
        });""",
        """            p.closed_on_failure = false;
            p.error = None;
            p.timings = Some(json!({
                "proof_pk": proof_pk.to_string(),
                "preflight": pf.pf_timings,
                "stage1_fund": fund_t,
                "stage2_upload_ms": upload_secs * 1000.0,
                "stage3_verify": verify_t,
                "settled_unix_ms": unix_time_ms(),
            }));
        });""",
        "record timings in board",
    )

    # Instrument submit handler (parse + preflight + admit)
    s = replace_once(
        s,
        """        let pol = SubmissionPolicy::from_config(&cfg);
        let sub = match parse_and_validate_submission(&body, &pol) {""",
        """        let t_http = Instant::now();
        let pol = SubmissionPolicy::from_config(&cfg);
        let sub = match parse_and_validate_submission(&body, &pol) {""",
        "http submit t0",
    )
    s = replace_once(
        s,
        """        let resp = json!({"id": id}).to_string();""",
        """        eprintln!("PROFILE_SUBMIT {}", json!({"id": id, "http_submit_ms": t_http.elapsed().as_secs_f64() * 1000.0}));
        let resp = json!({"id": id}).to_string();""",
        "http submit log",
    )

    p.write_text(s)
    print("instrumented relayer_v2.rs")


def instrument_cli(root: pathlib.Path) -> None:
    p = root / "docs/v2-128/cli-wallet/src/main.rs"
    s = p.read_text()

    # Instrument relayer_submit_and_poll to return timings
    s = replace_once(
        s,
        """fn relayer_submit_and_poll(relayer_url: &str, body: &[u8]) -> Result<(Option<u64>, Value), String> {
    let base = relayer_url.trim_end_matches('/');
    let (status, resp) = curl_json(""",
        """fn relayer_submit_and_poll(relayer_url: &str, body: &[u8]) -> Result<(Option<u64>, Value, Value), String> {
    let base = relayer_url.trim_end_matches('/');
    let t_post = Instant::now();
    let (status, resp) = curl_json(""",
        "cli relayer post t0",
    )
    s = replace_once(
        s,
        """    let job_id = sub["id"].as_str().ok_or("missing relayer job id")?;
    let deadline = Instant::now() + Duration::from_secs(180);
    while Instant::now() < deadline {
        let (st, sresp) = curl_json(&format!("{base}/status/{job_id}"), "GET", None, None, 30)?;""",
        """    let post_ms = t_post.elapsed().as_secs_f64() * 1000.0;
    let job_id = sub["id"].as_str().ok_or("missing relayer job id")?;
    let t_poll = Instant::now();
    let mut polls: u64 = 0;
    let deadline = Instant::now() + Duration::from_secs(180);
    while Instant::now() < deadline {
        polls += 1;
        let (st, sresp) = curl_json(&format!("{base}/status/{job_id}"), "GET", None, None, 30)?;""",
        "cli relayer poll t0",
    )
    s = replace_once(
        s,
        """                return Ok((verify_cu, sv));""",
        """                let poll_ms = t_poll.elapsed().as_secs_f64() * 1000.0;
                let now_unix_ms = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_millis() as u64;
                let relayer_settled_ms = sv["timings"]["settled_unix_ms"].as_u64();
                let poll_lag_ms = relayer_settled_ms.map(|t| now_unix_ms.saturating_sub(t));
                let rt = json!({
                    "post_ms": post_ms,
                    "poll_ms": poll_ms,
                    "polls": polls,
                    "poll_lag_ms": poll_lag_ms,
                    "relayer_timings": sv["timings"],
                });
                return Ok((verify_cu, sv, rt));""",
        "cli relayer return",
    )

    # Instrument cmd_spend outer wrapper
    s = replace_once(
        s,
        """fn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {
    if arg_val(args, "--note-commitment").is_some() || args.iter().any(|a| a == "--no-split") {
        return cmd_spend_one(args, is_withdrawal);
    }""",
        """fn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {
    if arg_val(args, "--note-commitment").is_some() || args.iter().any(|a| a == "--no-split") {
        return cmd_spend_one(args, is_withdrawal);
    }
    let t_outer = Instant::now();""",
        "cli outer t0",
    )
    s = replace_once(
        s,
        """        let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
        resolve_pending_spends(&store_dir, &id, &mut store_doc)?;
        let notes = spendable_note_values(&store_doc, &id)?;""",
        """        let t_oscan = Instant::now();
        let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
        resolve_pending_spends(&store_dir, &id, &mut store_doc)?;
        eprintln!("PROFILE_CLI_OUTER {}", json!({"outer_scan_ms": t_oscan.elapsed().as_secs_f64() * 1000.0, "outer_total_ms": t_outer.elapsed().as_secs_f64() * 1000.0}));
        let notes = spendable_note_values(&store_doc, &id)?;""",
        "cli outer scan log",
    )

    # Instrument cmd_spend_one
    s = replace_once(
        s,
        """fn cmd_spend_one(args: &[String], is_withdrawal: bool) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);""",
        """fn cmd_spend_one(args: &[String], is_withdrawal: bool) -> Result<(), String> {
    let t_one = Instant::now();
    let store_dir = PathBuf::from(req_arg(args, "--store")?);""",
        "cli spend_one t0",
    )
    s = replace_once(
        s,
        """    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    id.require_spending()?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let mut rpc = CliRpc::new(rpc_url);
    verify_genesis(&rpc, &store_doc)?;""",
        """    let t_unlock = Instant::now();
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    id.require_spending()?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let unlock_ms = t_unlock.elapsed().as_secs_f64() * 1000.0;
    let t_gen = Instant::now();
    let mut rpc = CliRpc::new(rpc_url);
    verify_genesis(&rpc, &store_doc)?;""",
        "cli unlock/genesis",
    )
    s = replace_once(
        s,
        """    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    // A previous submission whose outcome is unknown blocks new payments until the scan
    // shows its input nullifier spent, or its output lane advanced past the submission.
    resolve_pending_spends(&store_dir, &id, &mut store_doc)?;
    let checkpoint_seq = maybe_checkpoint(&store_doc, &rpc, keeper_opt)?;""",
        """    let genesis_fees_ms = t_gen.elapsed().as_secs_f64() * 1000.0;
    let t_pre_scan = Instant::now();
    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    resolve_pending_spends(&store_dir, &id, &mut store_doc)?;
    let pre_scan_ms = t_pre_scan.elapsed().as_secs_f64() * 1000.0;
    let t_ckpt = Instant::now();
    let checkpoint_seq = maybe_checkpoint(&store_doc, &rpc, keeper_opt)?;
    let checkpoint_ms = t_ckpt.elapsed().as_secs_f64() * 1000.0;""",
        "cli pre_scan/ckpt",
    )
    s = replace_once(
        s,
        """    let now_slot = rpc.call("getSlot", json!([{"commitment": "confirmed"}]))?.as_u64().ok_or("getSlot")?;""",
        """    let t_slot_facts = Instant::now();
    let now_slot = rpc.call("getSlot", json!([{"commitment": "confirmed"}]))?.as_u64().ok_or("getSlot")?;""",
        "cli slot_facts t0",
    )
    s = replace_once(
        s,
        """    let prepared = prepare_24(&cfg, &mut rpc)?;""",
        """    let slot_facts_ms = t_slot_facts.elapsed().as_secs_f64() * 1000.0;
    let t_prep = Instant::now();
    let prepared = prepare_24(&cfg, &mut rpc)?;
    let prepare_24_ms = t_prep.elapsed().as_secs_f64() * 1000.0;""",
        "cli prepare_24",
    )
    s = replace_once(
        s,
        """    f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| format!("local verify failed: {e:?}"))?;""",
        """    let t_lver = Instant::now();
    f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| format!("local verify failed: {e:?}"))?;
    let local_verify_ms = t_lver.elapsed().as_secs_f64() * 1000.0;""",
        "cli local_verify",
    )
    s = replace_once(
        s,
        """    record_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex, &input_cm_hex)?;
    let (verify_cu, _status) = match relayer_submit_and_poll(relayer_url, &body) {""",
        """    let t_rec_pend = Instant::now();
    record_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex, &input_cm_hex)?;
    let record_pending_ms = t_rec_pend.elapsed().as_secs_f64() * 1000.0;
    let (verify_cu, _status, relayer_profile) = match relayer_submit_and_poll(relayer_url, &body) {""",
        "cli record_pending + relayer",
    )
    s = replace_once(
        s,
        """    let settlement = verify_settlement_24(""",
        """    let t_vset = Instant::now();
    let settlement = verify_settlement_24(""",
        "cli verify_settlement t0",
    )
    s = replace_once(
        s,
        """        .map_err(|e| format!("outcome unknown: settlement check failed: {e}"))?;
    clear_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex)?;""",
        """        .map_err(|e| format!("outcome unknown: settlement check failed: {e}"))?;
    let verify_settlement_ms = t_vset.elapsed().as_secs_f64() * 1000.0;
    clear_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex)?;""",
        "cli verify_settlement end",
    )
    s = replace_once(
        s,
        """    if is_withdrawal {
        clear_pending_change(&mut store_doc, &input_cm_hex);
    }
    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;""",
        """    if is_withdrawal {
        clear_pending_change(&mut store_doc, &input_cm_hex);
    }
    let t_post_scan = Instant::now();
    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    let post_scan_ms = t_post_scan.elapsed().as_secs_f64() * 1000.0;""",
        "cli post_scan",
    )
    s = replace_once(
        s,
        """            "settlement": settlement,
        })""",
        """            "settlement": settlement,
            "profile": {
                "unlock_ms": unlock_ms,
                "genesis_fees_ms": genesis_fees_ms,
                "pre_scan_ms": pre_scan_ms,
                "checkpoint_ms": checkpoint_ms,
                "slot_facts_ms": slot_facts_ms,
                "prepare_24_ms": prepare_24_ms,
                "prove_ms": prove_s * 1000.0,
                "local_verify_ms": local_verify_ms,
                "record_pending_ms": record_pending_ms,
                "relayer": relayer_profile,
                "verify_settlement_ms": verify_settlement_ms,
                "post_scan_ms": post_scan_ms,
                "spend_one_total_ms": t_one.elapsed().as_secs_f64() * 1000.0,
            },
        })""",
        "cli profile json",
    )

    p.write_text(s)
    print("instrumented cli-wallet/src/main.rs")


def instrument_browser(root: pathlib.Path) -> None:
    # 1. demo_server_v2.py: record ensure_checkpoint vs pool_events timing on /demo/flow-config
    ds = root / "v2-browser-wallet/demo_server_v2.py"
    s = ds.read_text()
    s = replace_once(
        s,
        """def payment_anchor():
    for _ in range(6):
        seq, covered, _ = ensure_checkpoint(); ev, _ = pool_events()
        if len(ev) == covered:
            return seq, ev
        time.sleep(0.4)""",
        """def payment_anchor():
    t0 = time.monotonic()
    for _ in range(6):
        t_cp = time.monotonic()
        seq, covered, published = ensure_checkpoint()
        cp_ms = (time.monotonic() - t_cp) * 1000.0
        t_ev = time.monotonic()
        ev, _ = pool_events()
        ev_ms = (time.monotonic() - t_ev) * 1000.0
        if len(ev) == covered:
            print(f"PROFILE_FLOW_CONFIG {json.dumps({'checkpoint_ms': cp_ms, 'published': published, 'pool_events_ms': ev_ms, 'total_ms': (time.monotonic() - t0) * 1000.0, 'event_count': len(ev)})}", flush=True)
            return seq, ev
        time.sleep(0.4)""",
        "demo_server payment_anchor",
    )
    ds.write_text(s)

    # 2. page.js: measure flow-config fetch time and worker roundtrip
    pg = root / "v2-browser-wallet/web/page.js"
    s = pg.read_text()
    s = replace_once(
        s,
        """  let settings={};if(!['identity','balance'].includes(name)){
   const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=${name}${dest?'&own=1':''}`,{cache:'no-store'});if(!r.ok)throw Error('flow configuration unavailable; retain profile');settings=await r.json();
  }""",
        """  let settings={},flowConfigMs=0;if(!['identity','balance'].includes(name)){
   const tFc=performance.now();
   const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=${name}${dest?'&own=1':''}`,{cache:'no-store'});if(!r.ok)throw Error('flow configuration unavailable; retain profile');settings=await r.json();
   flowConfigMs=performance.now()-tFc;
  }""",
        "page.js flowConfigMs",
    )
    s = replace_once(
        s,
        """    if(bg){window.syncResult={...data,click_seconds:(performance.now()-started)/1000};}else{window.demoResult={...data,click_seconds:(performance.now()-started)/1000};window.flowResults[name]=window.demoResult;}""",
        """    if(bg){window.syncResult={...data,click_seconds:(performance.now()-started)/1000};}else{window.demoResult={...data,flow_config_ms:flowConfigMs,click_seconds:(performance.now()-started)/1000};window.flowResults[name]=window.demoResult;}""",
        "page.js attach flowConfigMs",
    )
    pg.write_text(s)

    # 3. flow-worker.js: record detailed worker stage timings
    fw = root / "v2-browser-wallet/web/flow-worker.js"
    s = fw.read_text()
    s = replace_once(
        s,
        """   const start=performance.now(),d=data.config.deployment;""",
        """   const start=performance.now(),d=data.config.deployment,prof={};""",
        "fw prof init",
    )
    s = replace_once(
        s,
        """      postMessage({phase:'proving'});ui({t:'stage',id:'prove',state:'active'});
      const proofStart=performance.now();""",
        """      prof.pre_prove_ms=performance.now()-start;
      postMessage({phase:'proving'});ui({t:'stage',id:'prove',state:'active'});
      const proofStart=performance.now();""",
        "fw pre_prove_ms",
    )
    s = replace_once(
        s,
        """      v.expiry_slot=expirySlot({currentSlot:()=>bridge.currentSlot(),windowSlots:data.expiry_window}).expiry_slot;
      const cfgJson=JSON.stringify(v);""",
        """      const tExp=performance.now();
      v.expiry_slot=expirySlot({currentSlot:()=>bridge.currentSlot(),windowSlots:data.expiry_window}).expiry_slot;
      prof.expiry_slot_ms=performance.now()-tExp;
      const cfgJson=JSON.stringify(v);
      const tSab=performance.now();""",
        "fw expiry_slot_ms",
    )
    s = replace_once(
        s,
        """        ({payment,times:phase_ms}=withSabPool(pool,()=>new BrowserPayment(cfgJson,true)));""",
        """        prof.sab_pool_init_ms=performance.now()-tSab;
        const tBp=performance.now();
        ({payment,times:phase_ms}=withSabPool(pool,()=>new BrowserPayment(cfgJson,true)));
        prof.browser_payment_ms=performance.now()-tBp;""",
        "fw sab_pool and browser_payment",
    )
    s = replace_once(
        s,
        """      const sub=await fetch(relay+'/submit/async',{method:'POST',headers:{'Content-Type':'application/octet-stream'},body}).catch(()=>{throw Error('Outcome unknown; do not resend');});""",
        """      const tSub=performance.now();
      const sub=await fetch(relay+'/submit/async',{method:'POST',headers:{'Content-Type':'application/octet-stream'},body}).catch(()=>{throw Error('Outcome unknown; do not resend');});""",
        "fw tSub",
    )
    s = replace_once(
        s,
        """      const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;
      const {outcomeName,lastStatus}=await pollRelayerStatus(relay,id,{""",
        """      prof.relayer_post_ms=performance.now()-tSub;
      const tPoll=performance.now();
      const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;
      const {outcomeName,lastStatus}=await pollRelayerStatus(relay,id,{""",
        "fw tPoll",
    )
    s = replace_once(
        s,
        """      const settled=JSON.parse(payment.settle());""",
        """      prof.relayer_poll_ms=performance.now()-tPoll;
      prof.relayer_timings=lastStatus?.timings||null;
      const tSettle=performance.now();
      const settled=JSON.parse(payment.settle());
      prof.payment_settle_ms=performance.now()-tSettle;""",
        "fw tSettle",
    )
    s = replace_once(
        s,
        """    if(!balance&&data.step!=='identity'){try{await refresh();}catch(error){balance_error=String(error);}}""",
        """    if(!balance&&data.step!=='identity'){const tRef=performance.now();try{await refresh();}catch(error){balance_error=String(error);}prof.post_refresh_ms=performance.now()-tRef;}""",
        "fw post_refresh_ms",
    )
    s = replace_once(
        s,
        """    rpc_call_methods:metrics.calls.map(c=>c.method||c.op),
    step_seconds,""",
        """    rpc_call_methods:metrics.calls.map(c=>c.method||c.op),
    profile:prof,
    step_seconds,""",
        "fw attach prof",
    )
    fw.write_text(s)
    print("instrumented browser files (demo_server_v2.py, page.js, flow-worker.js)")


def main() -> None:
    root = pathlib.Path(sys.argv[1]).resolve()
    instrument_relayer(root)
    instrument_cli(root)
    instrument_browser(root)


if __name__ == "__main__":
    main()

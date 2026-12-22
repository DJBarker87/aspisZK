//! Standalone finalised indexer daemon/CLI for Aspis V2 (`V2-PIN-5R`).
//!
//! Subcommands:
//! - `indexer_v2 sync <config.json>`
//! - `indexer_v2 snapshot <config.json> <out.json>`
//! - `indexer_v2 serve <config.json>`
//!
//! Safety invariants:
//! - Reads ONLY `commitment: "finalized"`.
//! - Never prints `rpc_url` or key material.
//! - Serves HTTP only on loopback unless explicitly configured otherwise.

use aspis_v2_indexer::rpc::FinalizedRpcClientV2;
use aspis_v2_indexer::state::IndexerStateV2;
use aspis_v2_indexer::types::{IndexerConfigV2, IndexerError, RpcCommitmentV2};
use serde_json::{json, Value};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::Duration;

#[derive(Clone, Debug)]
struct DaemonConfig {
    rpc_url: String,
    allow_loopback_http: bool,
    state_path: PathBuf,
    listen: String,
    indexer: IndexerConfigV2,
}

fn load_config(path: &str) -> Result<DaemonConfig, IndexerError> {
    let raw = fs::read_to_string(path).map_err(|e| IndexerError::Io(format!("read config: {e}")))?;
    let v: Value = serde_json::from_str(&raw).map_err(|e| IndexerError::Json(e.to_string()))?;
    let req_s = |k: &str| -> Result<String, IndexerError> {
        v[k].as_str()
            .map(str::to_owned)
            .ok_or_else(|| IndexerError::Json(format!("missing string field {k}")))
    };
    let rpc_url = req_s("rpc_url")?;
    let allow_loopback_http = v["allow_loopback_http"].as_bool().unwrap_or(false);
    let state_path = PathBuf::from(req_s("state_path")?);
    let listen = v["listen"]
        .as_str()
        .unwrap_or("127.0.0.1:18424")
        .to_owned();
    let indexer = IndexerConfigV2 {
        pool: req_s("pool")?,
        master: req_s("master")?,
        mint: req_s("mint")?,
        domain_hex: req_s("domain_hex")?,
        asset_id: v["asset_id"]
            .as_u64()
            .ok_or_else(|| IndexerError::Json("missing asset_id".into()))? as u32,
        creation_signature: v["creation_signature"].as_str().map(str::to_owned),
    };
    Ok(DaemonConfig {
        rpc_url,
        allow_loopback_http,
        state_path,
        listen,
        indexer,
    })
}

fn sync_once(cfg: &DaemonConfig, state: &mut IndexerStateV2) -> Result<(usize, Vec<Value>), IndexerError> {
    let rpc = FinalizedRpcClientV2::new(cfg.rpc_url.clone(), cfg.allow_loopback_http)?;
    let slot = rpc.get_finalized_slot()?;

    // Track Pool transactions strictly at finalised commitment.
    let sigs = rpc.fetch_all_finalized_signatures(&cfg.indexer.master, None)?;
    let mut applied = 0usize;
    for (sig, _sig_slot) in sigs {
        if state.seen_signatures.contains(&sig) {
            continue;
        }
        let tx = rpc.get_finalized_transaction(&sig)?;
        if state.apply_finalized_tx(&tx, RpcCommitmentV2::Finalized)? {
            applied += 1;
        }
    }

    // Reconcile against finalised on-chain Pool accounts (lanes, checkpoints, root pages, markers).
    let accounts = rpc.get_finalized_program_accounts(&cfg.indexer.pool)?;
    let snapshot_slot = slot.max(state.last_finalized_slot);
    state.reconcile_snapshot(&accounts, RpcCommitmentV2::Finalized, snapshot_slot)?;
    state.persist_atomic(&cfg.state_path)?;
    Ok((applied, accounts))
}

fn respond_json(stream: &mut TcpStream, status: u16, body: &Value) {
    let reason = match status {
        200 => "OK",
        404 => "Not Found",
        _ => "Internal Server Error",
    };
    let bytes = serde_json::to_vec(body).unwrap_or_else(|_| b"{}".to_vec());
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        bytes.len()
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(&bytes);
}

fn serve_loop(cfg: DaemonConfig, state: Arc<Mutex<IndexerStateV2>>) -> Result<(), IndexerError> {
    let listener = TcpListener::bind(&cfg.listen)
        .map_err(|e| IndexerError::Io(format!("bind {}: {e}", cfg.listen)))?;
    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else {
            continue;
        };
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
        let mut buf = [0u8; 4096];
        let Ok(n) = stream.read(&mut buf) else {
            continue;
        };
        if n == 0 {
            continue;
        }
        let line = String::from_utf8_lossy(&buf[..n]);
        let path = line
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .unwrap_or("/");
        match path {
            "/health" | "/status" => {
                let st = state.lock().unwrap();
                respond_json(
                    &mut stream,
                    200,
                    &json!({
                        "status": "ok",
                        "commitment": "finalized",
                        "pool": st.config.pool,
                        "master": st.config.master,
                        "last_finalized_slot": st.last_finalized_slot,
                        "lane_counts": st.lane_counts,
                        "checkpoint_count": st.checkpoints.len(),
                        "marker_count": st.markers.len(),
                        "root_page_count": st.root_pages.len(),
                        "tx_count": st.raw_transactions.len(),
                    }),
                );
            }
            "/lanes" => {
                let st = state.lock().unwrap();
                respond_json(
                    &mut stream,
                    200,
                    &json!({
                        "commitment": "finalized",
                        "lane_counts": st.lane_counts,
                        "lane_roots_hex": st.lane_roots_hex,
                    }),
                );
            }
            "/checkpoints" => {
                let st = state.lock().unwrap();
                let list: Vec<_> = st.checkpoints.values().cloned().collect();
                respond_json(
                    &mut stream,
                    200,
                    &json!({ "commitment": "finalized", "checkpoints": list }),
                );
            }
            "/markers" => {
                let st = state.lock().unwrap();
                let list: Vec<_> = st.markers.values().cloned().collect();
                respond_json(
                    &mut stream,
                    200,
                    &json!({ "commitment": "finalized", "markers": list }),
                );
            }
            "/events" => {
                let st = state.lock().unwrap();
                respond_json(
                    &mut stream,
                    200,
                    &json!({
                        "commitment": "finalized",
                        "events_hex": st.raw_events_hex,
                        "deposits": st.deposits.len(),
                        "spends": st.spends.len(),
                        "carriers": st.carriers.len(),
                    }),
                );
            }
            "/wallet-rescan" => {
                let mut st = state.lock().unwrap();
                match sync_once(&cfg, &mut st) {
                    Ok((_, accounts)) => {
                        let bundle = st.wallet_rescan_bundle(accounts);
                        respond_json(&mut stream, 200, &serde_json::to_value(bundle).unwrap());
                    }
                    Err(e) => {
                        respond_json(&mut stream, 500, &json!({ "error": e.to_string() }));
                    }
                }
            }
            _ => {
                respond_json(&mut stream, 404, &json!({ "error": "not found" }));
            }
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: indexer_v2 <sync|snapshot|serve> <config.json> [out.json]");
        std::process::exit(2);
    }
    let mode = args[1].as_str();
    let cfg = match load_config(&args[2]) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("config error: {e}");
            std::process::exit(1);
        }
    };
    let mut state = if cfg.state_path.exists() {
        match IndexerStateV2::load_verified(&cfg.state_path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("state load error: {e}");
                std::process::exit(1);
            }
        }
    } else {
        match IndexerStateV2::new(cfg.indexer.clone()) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("state init error: {e}");
                std::process::exit(1);
            }
        }
    };

    match mode {
        "sync" => match sync_once(&cfg, &mut state) {
            Ok((applied, _)) => {
                println!(
                    "{}",
                    json!({
                        "status": "ok",
                        "commitment": "finalized",
                        "applied_txs": applied,
                        "last_finalized_slot": state.last_finalized_slot,
                        "lane_counts": state.lane_counts,
                        "lane_roots_hex": state.lane_roots_hex,
                        "checkpoint_count": state.checkpoints.len(),
                        "marker_count": state.markers.len(),
                        "root_page_count": state.root_pages.len(),
                        "deposits": state.deposits.len(),
                        "spends": state.spends.len(),
                    })
                );
            }
            Err(e) => {
                eprintln!("sync error: {e}");
                std::process::exit(1);
            }
        },
        "snapshot" => {
            if args.len() < 4 {
                eprintln!("usage: indexer_v2 snapshot <config.json> <out.json>");
                std::process::exit(2);
            }
            match sync_once(&cfg, &mut state) {
                Ok((_, accounts)) => {
                    let bundle = state.wallet_rescan_bundle(accounts);
                    let bytes = serde_json::to_vec_pretty(&bundle).unwrap();
                    if let Err(e) = fs::write(&args[3], bytes) {
                        eprintln!("write snapshot error: {e}");
                        std::process::exit(1);
                    }
                    println!(
                        "{}",
                        json!({
                            "status": "ok",
                            "commitment": "finalized",
                            "out": args[3],
                            "tx_count": bundle.transactions.len(),
                            "account_count": bundle.accounts_snapshot.len(),
                            "checkpoint_count": bundle.checkpoints.len(),
                            "marker_count": bundle.marker_count,
                        })
                    );
                }
                Err(e) => {
                    eprintln!("snapshot error: {e}");
                    std::process::exit(1);
                }
            }
        }
        "serve" => {
            if let Err(e) = sync_once(&cfg, &mut state) {
                eprintln!("initial sync error: {e}");
                std::process::exit(1);
            }
            if let Err(e) = serve_loop(cfg, Arc::new(Mutex::new(state))) {
                eprintln!("serve error: {e}");
                std::process::exit(1);
            }
        }
        other => {
            eprintln!("unknown mode: {other}");
            std::process::exit(2);
        }
    }
}

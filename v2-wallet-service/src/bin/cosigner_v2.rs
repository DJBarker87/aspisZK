//! Standalone sponsored-SPL-deposit cosigner for Aspis V2 (`W6`).
//!
//! Runs in a separate OS process from `relayer_v2` with no spend-relayer funding key,
//! no `/submit/async` endpoint, and no recovery directory, preventing a compromised
//! spend relayer from correlating depositor identities with spend submissions.
//!
//! Endpoints:
//! - `GET /fees` -> `{"deposit_sponsor": "...", "pool": "...", "mint": "..."}`
//! - `POST /cosign-deposit` -> strict v0 SPL `AS2D` cosigner with atomic spend cap (`W1`)
//!   and readonly program_id + 152-byte `ASNE` v2 payload enforcement (`W4`).

use aspis_pool::NATIVE_SOL_ASSET_MINT;
use serde_json::{json, Value};
use std::{
    fs,
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    sync::Arc,
    thread,
};
use v2_wallet_service::{
    handle_cosign_deposit, load_key, p, pk_of, read_http_request, respond, CosignConfig,
    CosignLimiter,
};

fn handle_client(mut stream: TcpStream, cfg: CosignConfig, limiter: Arc<CosignLimiter>) {
    let Some((method, path, body)) = read_http_request(&mut stream, 16_384) else {
        return;
    };
    if method == "GET" && path == "/fees" {
        let resp = json!({
            "deposit_sponsor": pk_of(&cfg.sponsor).to_string(),
            "pool": cfg.pool.to_string(),
            "mint": cfg.mint.to_string(),
        })
        .to_string();
        respond(&mut stream, 200, "application/json", resp.as_bytes());
        return;
    }
    if method == "POST" && path == "/cosign-deposit" {
        handle_cosign_deposit(&mut stream, &cfg, &limiter, &body);
        return;
    }
    respond(
        &mut stream,
        404,
        "application/json",
        br#"{"error":"not found"}"#,
    );
}

fn main() {
    let cfg_path = std::env::args()
        .nth(1)
        .expect("usage: cosigner_v2 <config.json>");
    let v: Value =
        serde_json::from_str(&fs::read_to_string(&cfg_path).expect("read cfg")).expect("parse cfg");
    let mint = p(v["mint"].as_str().expect("mint required for cosigner_v2"));
    if mint == NATIVE_SOL_ASSET_MINT {
        panic!("cosigner_v2 supports SPL pools only");
    }
    let asset_id = v
        .get("asset_id")
        .and_then(Value::as_u64)
        .or_else(|| {
            v.get("fee_table")
                .and_then(Value::as_array)
                .and_then(|rows| rows.first())
                .and_then(|row| row.as_array())
                .and_then(|r| r.first())
                .and_then(Value::as_u64)
        })
        .expect("asset_id or fee_table[0][0] required") as u32;
    let unit = v.get("unit").and_then(Value::as_u64).unwrap_or(1_000);
    let sponsor_key_path = v["deposit_sponsor_key_path"]
        .as_str()
        .expect("deposit_sponsor_key_path required");
    let lim_v = v.get("limits");
    let lim_u64 = |k: &str, default: u64| -> u64 {
        lim_v
            .and_then(|m| m.get(k))
            .and_then(Value::as_u64)
            .unwrap_or(default)
    };
    let listen = v["listen"].as_str().expect("listen required").to_string();
    let sponsor_key = load_key(Path::new(sponsor_key_path));
    let sponsor_pk = pk_of(&sponsor_key);
    let state_path = v
        .get("cosign_state_path")
        .and_then(Value::as_str)
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            CosignLimiter::default_state_path(Path::new(sponsor_key_path), &sponsor_pk)
        });
    let deposit_limits_mode = v
        .get("deposit_limits")
        .and_then(Value::as_str)
        .map(v2_wallet_service::deposit_limits::DepositLimitsMode::parse)
        .transpose()
        .expect("invalid deposit_limits mode")
        .unwrap_or(v2_wallet_service::deposit_limits::DepositLimitsMode::Auto);
    let cfg = CosignConfig {
        rpc_url: v2_wallet_service::validate_service_rpc_url(
            v["rpc_url"].as_str().expect("rpc_url required"),
            v.get("allow_loopback_http").and_then(Value::as_bool).unwrap_or(false),
        ).expect("validate cosigner rpc_url").as_str().to_string(),
        sponsor: sponsor_key,
        pool: p(v["pool"].as_str().expect("pool required")),
        mint,
        asset_id,
        unit,
        deposit_limits_mode,
    };
    let limiter = Arc::new(
        CosignLimiter::new_persistent(
            lim_u64("cosign_per_hour", 200) as u32,
            lim_u64("cosign_spend_lamports_per_hour", 500_000_000),
            state_path,
        )
        .expect("init persistent cosign limiter"),
    );
    let listener = TcpListener::bind(&listen).expect("bind");
    println!("cosigner_v2 listening on {listen}");
    for stream in listener.incoming().flatten() {
        let c = cfg.clone();
        let l = limiter.clone();
        thread::spawn(move || handle_client(stream, c, l));
    }
}

//! Minimal Kora-compatible JSON-RPC signer for Solana v2 (`0x82`) ML-DSA-44 (`0x01`)
//! transactions on Edgenet (FIPS 204 ML-DSA-44, SIMD-0759 typed signatures, SIMD-0385 split layout).
//!
//! Speaks the same loopback JSON-RPC interface as stock Solana Foundation Kora v3.1.0:
//!   - `getPayerSigner`
//!   - `getVersion`
//!   - `liveness`
//!   - `getBlockhash`
//!   - `signTransaction`
//!   - `signAndSendTransaction`
//!
//! Intended to sit on loopback behind `kora_aspis_gateway.py` (which enforces Aspis fee payment
//! and session checks), mirroring stock Kora v3.1.0 on devnet. Never prints secret key bytes or
//! RPC URLs.

use base64::{engine::general_purpose::STANDARD, Engine as _};
use curve25519_dalek::edwards::CompressedEdwardsY;
use fips204::ml_dsa_44;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

const TX_VERSION_V2: u8 = 0x82;
const SCHEME_ML_DSA_44: u8 = 0x01;
const ML_DSA_44_TYPED_SIG_LEN: usize = 1 + 1 + ml_dsa_44::PK_LEN + ml_dsa_44::SIG_LEN; // 3734
const MAX_V2_WIRE_BYTES: usize = 8_192;
const SYSTEM_PROGRAM_BYTES: [u8; 32] = [0u8; 32];
const SYSTEM_PROGRAM_STR: &str = "11111111111111111111111111111111";

fn to_b58(b: &[u8; 32]) -> String {
    bs58::encode(b).into_string()
}

fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn is_on_curve(bytes: &[u8; 32]) -> bool {
    CompressedEdwardsY(*bytes).decompress().is_some()
}

fn find_typed_signer_pda(pk_bytes: &[u8; ml_dsa_44::PK_LEN]) -> ([u8; 32], u8) {
    let pk_hash: [u8; 32] = Sha256::digest(pk_bytes).into();
    for bump in (0u8..=255u8).rev() {
        let mut h = Sha256::new();
        h.update(b"typed-signer");
        h.update([SCHEME_ML_DSA_44]);
        h.update(pk_hash);
        h.update([bump]);
        h.update(SYSTEM_PROGRAM_BYTES);
        h.update(b"ProgramDerivedAddress");
        let cand: [u8; 32] = h.finalize().into();
        if !is_on_curve(&cand) {
            return (cand, bump);
        }
    }
    panic!("no off-curve typed-signer bump found");
}

struct MlDsa44Signer {
    pk: ml_dsa_44::PublicKey,
    sk: ml_dsa_44::PrivateKey,
    pk_bytes: [u8; ml_dsa_44::PK_LEN],
    address: [u8; 32],
    address_b58: String,
    bump: u8,
}

impl MlDsa44Signer {
    fn load(path: &Path) -> Result<Self, String> {
        let raw = fs::read(path).map_err(|e| format!("read key file failed: {e}"))?;
        let seed: [u8; 32] = raw
            .try_into()
            .map_err(|_| "expected 32-byte ML-DSA-44 seed file".to_string())?;
        let mut h = Sha256::new();
        h.update(b"solana-ml-dsa-44-key-derive-v1");
        h.update(seed);
        let xi: [u8; 32] = h.finalize().into();
        let (pk, sk) = ml_dsa_44::KG::keygen_from_seed(&xi);
        let pk_bytes = pk.clone().into_bytes();
        let (address, bump) = find_typed_signer_pda(&pk_bytes);
        let address_b58 = to_b58(&address);
        Ok(Self {
            pk,
            sk,
            pk_bytes,
            address,
            address_b58,
            bump,
        })
    }

    fn sign_typed(&self, msg: &[u8]) -> Result<Vec<u8>, String> {
        let sig = self
            .sk
            .try_sign(msg, &self.address)
            .map_err(|e| format!("ML-DSA-44 sign failed: {e}"))?;
        if !self.pk.verify(msg, &sig, &self.address) {
            return Err("ML-DSA-44 local verify failed".into());
        }
        let mut out = Vec::with_capacity(ML_DSA_44_TYPED_SIG_LEN);
        out.push(SCHEME_ML_DSA_44);
        out.push(self.bump);
        out.extend_from_slice(&self.pk_bytes);
        out.extend_from_slice(&sig);
        Ok(out)
    }
}

fn v2_txid_hex(msg: &[u8]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"solana-tx-message-v1");
    h.update(msg);
    hex_encode(h.finalize().as_bytes())
}

struct Config {
    listen: String,
    rpc_url: String,
    signer: MlDsa44Signer,
    allowed_programs: HashSet<String>,
    max_allowed_lamports: u64,
}

fn rpc_post(rpc_url: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let mut child = Command::new("curl")
        .args([
            "-sS",
            "--max-time",
            "60",
            "-X",
            "POST",
            "-H",
            "Content-Type: application/json",
            "--data-binary",
            "@-",
            rpc_url,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("curl spawn failed: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(body.as_bytes())
            .map_err(|e| format!("curl stdin write failed: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("curl wait failed: {e}"))?;
    if !out.status.success() {
        return Err(format!("upstream RPC curl exited {}", out.status));
    }
    let v: Value =
        serde_json::from_slice(&out.stdout).map_err(|_| "upstream RPC invalid JSON".to_string())?;
    if !v["error"].is_null() {
        return Err(format!("RPC {method} error: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

/// Extract and validate the v2 (`0x82`) message portion from an unsigned v2 message
/// (or a v2 wire packet carrying a zero/existing trailing signature).
fn extract_and_validate_v2_msg(raw: &[u8], cfg: &Config) -> Result<Vec<u8>, String> {
    if raw.len() < 42 || raw[0] != TX_VERSION_V2 {
        return Err("expected Solana v2 (0x82) message".into());
    }
    let num_req = raw[1];
    if num_req != 1 {
        return Err(format!("only single-signer v2 transactions supported (got {num_req})"));
    }
    let mask = u32::from_le_bytes(raw[4..8].try_into().unwrap());
    if (mask >> 5) != 0 {
        return Err(format!("unsupported v2 config mask 0x{mask:x}"));
    }
    let ix_count = raw[40] as usize;
    let key_count = raw[41] as usize;
    if ix_count == 0 || ix_count > 64 || key_count == 0 || key_count > 64 {
        return Err("v2 header bounds invalid".into());
    }
    let mut off = 42usize;
    if off + key_count * 32 > raw.len() {
        return Err("truncated v2 account keys".into());
    }
    let mut keys = Vec::with_capacity(key_count);
    for i in 0..key_count {
        let mut kb = [0u8; 32];
        kb.copy_from_slice(&raw[off + 32 * i..off + 32 * (i + 1)]);
        keys.push(to_b58(&kb));
    }
    off += key_count * 32;

    if keys[0] != cfg.signer.address_b58 {
        return Err("fee payer does not match ML-DSA-44 Kora signer".into());
    }

    let mut cfg_size = 0usize;
    if (mask & 0b11) == 0b11 {
        cfg_size += 8;
    } else if (mask & 0b11) != 0 {
        return Err("partial priority fee mask".into());
    }
    if (mask & 0b100) != 0 {
        cfg_size += 4;
    }
    if (mask & 0b1000) != 0 {
        cfg_size += 4;
    }
    if (mask & 0b10000) != 0 {
        cfg_size += 4;
    }
    off += cfg_size;
    if off + ix_count * 4 > raw.len() {
        return Err("truncated v2 instruction headers".into());
    }
    let mut hdrs = Vec::with_capacity(ix_count);
    for _ in 0..ix_count {
        let prog_idx = raw[off] as usize;
        let acnt = raw[off + 1] as usize;
        let dlen = u16::from_le_bytes([raw[off + 2], raw[off + 3]]) as usize;
        off += 4;
        if prog_idx >= key_count {
            return Err("instruction program index out of range".into());
        }
        hdrs.push((prog_idx, acnt, dlen));
    }
    for (prog_idx, acnt, dlen) in hdrs {
        if off + acnt + dlen > raw.len() {
            return Err("truncated v2 instruction payload".into());
        }
        let acct_idxs = &raw[off..off + acnt];
        off += acnt;
        for &ai in acct_idxs {
            if (ai as usize) >= key_count {
                return Err("instruction account index out of range".into());
            }
        }
        let data = &raw[off..off + dlen];
        off += dlen;

        let prog = &keys[prog_idx];
        if !cfg.allowed_programs.is_empty() && !cfg.allowed_programs.contains(prog) {
            return Err(format!("program {prog} not in allowed_programs"));
        }
        if prog == SYSTEM_PROGRAM_STR {
            if data.len() < 44 {
                return Err("unsupported System instruction".into());
            }
            let disc = u32::from_le_bytes(data[0..4].try_into().unwrap());
            if disc != 3 {
                return Err("only System::CreateAccountWithSeed allowed".into());
            }
            let mut base = [0u8; 32];
            base.copy_from_slice(&data[4..36]);
            if base != cfg.signer.address {
                return Err("CreateAccountWithSeed base must be signer".into());
            }
            let slen = u64::from_le_bytes(data[36..44].try_into().unwrap()) as usize;
            if slen == 0 || slen > 32 || data.len() != 44 + slen + 48 {
                return Err("invalid CreateAccountWithSeed layout".into());
            }
            let lamports = u64::from_le_bytes(data[44 + slen..44 + slen + 8].try_into().unwrap());
            if lamports > cfg.max_allowed_lamports {
                return Err(format!(
                    "CreateAccountWithSeed lamports {lamports} exceeds cap {}",
                    cfg.max_allowed_lamports
                ));
            }
        }
    }

    let msg_len = off;
    if raw.len() != msg_len && raw.len() != msg_len + ML_DSA_44_TYPED_SIG_LEN {
        return Err(format!(
            "unexpected v2 input length {} (msg_len={msg_len})",
            raw.len()
        ));
    }
    if msg_len + ML_DSA_44_TYPED_SIG_LEN > MAX_V2_WIRE_BYTES {
        return Err("signed v2 wire packet exceeds 8,192 bytes".into());
    }
    Ok(raw[..msg_len].to_vec())
}

fn sign_v2(cfg: &Config, tx_b64: &str) -> Result<(String, String), String> {
    let raw = STANDARD
        .decode(tx_b64)
        .map_err(|_| "invalid base64 transaction".to_string())?;
    let msg = extract_and_validate_v2_msg(&raw, cfg)?;
    let sig = cfg.signer.sign_typed(&msg)?;
    let mut wire = Vec::with_capacity(msg.len() + sig.len());
    wire.extend_from_slice(&msg);
    wire.extend_from_slice(&sig);
    let txid = v2_txid_hex(&msg);
    Ok((txid, STANDARD.encode(&wire)))
}

fn send_and_confirm_v2(cfg: &Config, wire_b64: &str, expected_txid: &str, wait_confirm: bool) -> Result<String, String> {
    let sent = rpc_post(
        &cfg.rpc_url,
        "sendTransaction",
        json!([wire_b64, {"encoding": "base64", "skipPreflight": false, "preflightCommitment": "confirmed", "maxRetries": 5}]),
    )?;
    let sig = sent
        .as_str()
        .ok_or("sendTransaction missing signature")?
        .to_string();
    if sig != expected_txid {
        return Err(format!("txid mismatch: {sig} != {expected_txid}"));
    }
    if !wait_confirm {
        return Ok(sig);
    }
    let deadline = Instant::now() + Duration::from_secs(90);
    while Instant::now() < deadline {
        if let Ok(st) = rpc_post(
            &cfg.rpc_url,
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        ) {
            let row = &st["value"][0];
            if !row.is_null() {
                if !row["err"].is_null() {
                    return Err(format!("tx {sig} failed: {}", row["err"]));
                }
                let cs = row["confirmationStatus"].as_str().unwrap_or("");
                if cs == "confirmed" || cs == "finalized" {
                    return Ok(sig);
                }
            }
        }
        thread::sleep(Duration::from_millis(350));
    }
    Err(format!("timeout waiting for confirmation of {sig}"))
}

fn write_http_json(stream: &mut TcpStream, status: u16, body: &Value) {
    let raw = body.to_string();
    let reason = match status {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        413 => "Payload Too Large",
        _ => "Error",
    };
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        raw.len()
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(raw.as_bytes());
}

fn handle_client(mut stream: TcpStream, cfg: Arc<Config>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(30)));
    let mut buf = Vec::with_capacity(4096);
    let mut tmp = [0u8; 4096];
    let mut hdr_end = None;
    let mut content_len = 0usize;
    loop {
        match stream.read(&mut tmp) {
            Ok(0) => break,
            Ok(n) => {
                buf.extend_from_slice(&tmp[..n]);
                if buf.len() > 262_144 {
                    write_http_json(&mut stream, 413, &json!({"error": "payload too large"}));
                    return;
                }
                if hdr_end.is_none() {
                    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                        hdr_end = Some(pos + 4);
                        let hdr_str = String::from_utf8_lossy(&buf[..pos]);
                        for line in hdr_str.lines().skip(1) {
                            if let Some((k, v)) = line.split_once(':') {
                                if k.trim().eq_ignore_ascii_case("content-length") {
                                    content_len = v.trim().parse().unwrap_or(0);
                                }
                            }
                        }
                    }
                }
                if let Some(he) = hdr_end {
                    if buf.len() >= he + content_len {
                        break;
                    }
                }
            }
            Err(_) => return,
        }
    }
    let Some(he) = hdr_end else {
        return;
    };
    let first_line = String::from_utf8_lossy(&buf[..he])
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let parts: Vec<&str> = first_line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0];
    let path = parts[1].split('?').next().unwrap_or("/");
    if method == "GET" && (path == "/health" || path == "/liveness") {
        write_http_json(
            &mut stream,
            200,
            &json!({"status": "ok", "signer_address": cfg.signer.address_b58, "scheme": "ml-dsa-44", "tx_version": 2}),
        );
        return;
    }
    if method != "POST" {
        write_http_json(&mut stream, 404, &json!({"error": "not found"}));
        return;
    }
    let body_slice = &buf[he..buf.len().min(he + content_len)];
    let req: Value = match serde_json::from_slice(body_slice) {
        Ok(v) => v,
        Err(_) => {
            write_http_json(
                &mut stream,
                400,
                &json!({"jsonrpc": "2.0", "id": null, "error": {"code": -32700, "message": "parse error"}}),
            );
            return;
        }
    };
    let req_id = req.get("id").cloned().unwrap_or(json!(1));
    let rpc_method = req["method"].as_str().unwrap_or("");
    let params = &req["params"];

    let reply = match rpc_method {
        "getPayerSigner" => Ok(json!({
            "signer_address": cfg.signer.address_b58,
            "payment_address": cfg.signer.address_b58,
        })),
        "getVersion" => Ok(json!({"version": "kora-mldsa44-v2/0.1.0"})),
        "liveness" => Ok(json!({})),
        "getBlockhash" => rpc_post(&cfg.rpc_url, "getLatestBlockhash", json!([{"commitment": "confirmed"}]))
            .and_then(|v| {
                let bh = v["value"]["blockhash"]
                    .as_str()
                    .ok_or("missing blockhash")?;
                Ok(json!({"blockhash": bh}))
            }),
        "signTransaction" => {
            let tx_b64 = params["transaction"].as_str().unwrap_or("");
            sign_v2(&cfg, tx_b64).map(|(txid, signed)| {
                json!({
                    "signature": txid,
                    "signed_transaction": signed,
                    "signer_pubkey": cfg.signer.address_b58,
                })
            })
        }
        "signAndSendTransaction" => {
            let tx_b64 = params["transaction"].as_str().unwrap_or("");
            let wait = params["respond_after"].as_str().unwrap_or("confirmed") != "sent";
            sign_v2(&cfg, tx_b64).and_then(|(txid, signed)| {
                let sig = send_and_confirm_v2(&cfg, &signed, &txid, wait)?;
                Ok(json!({
                    "signature": sig,
                    "signed_transaction": signed,
                    "signer_pubkey": cfg.signer.address_b58,
                }))
            })
        }
        _ => {
            write_http_json(
                &mut stream,
                200,
                &json!({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": format!("method {rpc_method} not found")}}),
            );
            return;
        }
    };

    match reply {
        Ok(res) => write_http_json(
            &mut stream,
            200,
            &json!({"jsonrpc": "2.0", "id": req_id, "result": res}),
        ),
        Err(e) => write_http_json(
            &mut stream,
            200,
            &json!({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32000, "message": e}}),
        ),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: kora_mldsa44_signer <config.json>");
        std::process::exit(2);
    }
    let raw = fs::read_to_string(&args[1]).expect("read config");
    let v: Value = serde_json::from_str(&raw).expect("parse config");
    let listen = v["listen"].as_str().expect("listen").to_string();
    let rpc_url = if let Some(env_name) = v.get("rpc_url_env").and_then(Value::as_str) {
        env::var(env_name).expect("rpc_url_env missing").trim().to_string()
    } else if let Some(p) = v.get("rpc_url_file").and_then(Value::as_str) {
        fs::read_to_string(p).expect("read rpc_url_file").trim().to_string()
    } else {
        v["rpc_url"].as_str().expect("rpc_url").trim().to_string()
    };
    let key_path = Path::new(v["key_path"].as_str().expect("key_path"));
    let signer = MlDsa44Signer::load(key_path).expect("load ML-DSA-44 key");
    let allowed_programs: HashSet<String> = v
        .get("allowed_programs")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default();
    let max_allowed_lamports = v
        .get("max_allowed_lamports")
        .and_then(Value::as_u64)
        .unwrap_or(600_000_000);

    let cfg = Arc::new(Config {
        listen: listen.clone(),
        rpc_url,
        signer,
        allowed_programs,
        max_allowed_lamports,
    });
    let listener = TcpListener::bind(&cfg.listen).expect("bind listen address");
    println!(
        "kora_mldsa44_signer ready on {} (signer={})",
        cfg.listen, cfg.signer.address_b58
    );
    for stream in listener.incoming().flatten() {
        let c = Arc::clone(&cfg);
        thread::spawn(move || handle_client(stream, c));
    }
}

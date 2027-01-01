//! Hardened HTTP relayer for Aspis V2 width-24 payments (`ASQ2` + 65,372-byte proofs).
//!
//! Endpoints:
//! - `GET /fees` -> `{"payout_account": ..., "fee_table": [[asset_id, transfer_fee, withdrawal_fee]], ...}`
//! - `POST /submit/async` (and `/submit`) -> validates framing, Pool/domain/carrier/`delivery_digest`,
//!   preflights on-chain B1 nullifier marker, live output lane sequence, checkpoint root, vault bump
//!   hints (`W3`), withdrawal destination & vault funds (`W3`), host STARK verification via
//!   `f5w24_one_tx::verify_unobserved` (`W3`), in-flight `(nullifier, output_lane)` deduplication (`W3`),
//!   and admission caps before funding; returns `400`/`409`/`429`/`503` on refusal or `200 {"id": "..."}`.
//! - `GET /status/{id}` -> returns persisted JSON progress/outcome (`404` JSON if unknown).
//! - `POST /cosign-deposit` -> DISABLED by default (`404`, `W6`); run the standalone `cosigner_v2`
//!   binary in a separate OS process. Legacy single-process testing may opt in explicitly via
//!   `"allow_colocated_cosign": true` in config.
//!
//! Crash safety (`W2`): persists `{base_pk}.base` as a `0o600` fsynced JSON record containing
//! `base_seed`, `seed_str`, `proof_pk`, `vcheck_pk`, `upload`, `verifier`, and `job_id` before
//! Stage 1 funding. On startup, sweeps every orphaned `.base` record in `recovery_dir` (closing
//! `proof_pk` and `vcheck_pk` and sweeping remaining lamports back to `funding_pk`), deleting the
//! record only after both staging accounts are closed and `base_pk` holds `<= 5000` lamports.

use aspis_core::Digest32;
use aspis_pool::pair_forest_w24::{
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_BYTES,
    NULLIFIER_MARKER_24_MAGIC, W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_authority_address,
    pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT,
};
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24, PaymentPublic24,
    ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::{
    POOL_V1_DELIVERY_CARRIER_KIND_OFFSET, POOL_V1_DELIVERY_CARRIER_MAGIC,
    POOL_V1_DELIVERY_CARRIER_PROGRAM, POOL_V1_DELIVERY_DIGEST_DOMAIN,
    POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET, POOL_V2_DELIVERY_CARRIER_VERSION,
    POOL_V2_DELIVERY_RANGE_START,
};
use aspis_statement::poseidon24::encode_digest24_canonical;
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
    sysvar,
};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    str::FromStr,
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc, Condvar, Mutex, OnceLock,
    },
    thread,
    time::{Duration, Instant},
};
use v2_wallet_service::{
    cached_rent_min, serve_account_facts, FactsLimiter, FACTS_MAX_BODY_BYTES,
    FACTS_PER_MINUTE_DEFAULT, durable_write, encode_base58, ensure_private_dir,
    handle_cosign_deposit, hex_decode_fixed, hex_encode, load_key, p, pk_of, read_http_request,
    respond, respond_with_cors, rpc_call, unix_time_ms, validate_envelope_header, CosignConfig, CosignLimiter,
    CHANGE_ENVELOPE_24_BYTES, COMPUTE_BUDGET, RECIPIENT_ENVELOPE_24_BYTES, STRICT_CU_LIMIT,
};

const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";
const UPLOAD_WRITE_CHUNK: usize = 3600;
const UPLOAD_MAX_CONCURRENCY: usize = 19;
const UPLOAD_MAX_ROUNDS: usize = 4;
const UPLOAD_ROUND_CONFIRM_TIMEOUT: Duration = Duration::from_secs(25);
const UPLOAD_POLL_INTERVAL: Duration = Duration::from_millis(75);
const SEND_POLL_INTERVAL: Duration = Duration::from_millis(75);
const UPLOAD_RETRY_BACKOFF: Duration = Duration::from_millis(200);
const UPLOAD_READBACK_RETRIES: usize = 2;
const UPLOAD_READBACK_RETRY_DELAY: Duration = Duration::from_millis(150);
const BLOCKHASH_CACHE_TTL: Duration = Duration::from_secs(15);
const PREPARED_SESSION_TTL_DEFAULT: Duration = Duration::from_secs(45);
const STATUS_LONG_POLL_MAX_MS: u64 = 10_000;
const ASC8_V2_HEADER_BYTES: usize = POOL_V2_DELIVERY_RANGE_START; // 208
const ASC8_V2_SCHEME_W24_XWING: u8 = 0x03;
const ASC8_V2_TRANSFER_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES + CHANGE_ENVELOPE_24_BYTES; // 1608
const ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + CHANGE_ENVELOPE_24_BYTES; // 360

/// Pool V2-PIN-4 error codes (`programs/aspis-pool/src/error.rs`, unchanged from V2-PIN-3).
const ERR_STATE_HISTORY_MISMATCH: &str = "Custom(1095966723)"; // 0x4153_2003
const ERR_NULLIFIER_ALREADY_CONSUMED: &str = "Custom(1095966758)"; // 0x4153_2026

const DEFAULT_DOMAIN: [u8; 32] = [
    0x82, 0x00, 0xb5, 0xa3, 0x70, 0x70, 0xe6, 0x62, 0x83, 0xf8, 0xe0, 0x51, 0x97, 0x53, 0x42, 0x57,
    0xec, 0x9a, 0xbe, 0x2c, 0x80, 0xb7, 0x61, 0xbb, 0x1b, 0x61, 0x67, 0xe6, 0x81, 0xed, 0x9d, 0x64,
];
const DEFAULT_PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
const DEFAULT_RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
];

fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn signer(k: Pubkey, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(k, true)
    } else {
        AccountMeta::new_readonly(k, true)
    }
}

#[derive(Clone, Copy)]
struct Sha256Digest32;
impl Digest32 for Sha256Digest32 {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for part in parts {
            h.update(part);
        }
        h.finalize().into()
    }
}

fn cu_budget_ixs(limit: u32) -> Vec<Instruction> {
    let cb = p(COMPUTE_BUDGET);
    let mut heap = vec![1u8];
    heap.extend_from_slice(&(256u32 * 1024).to_le_bytes());
    let mut lim = vec![2u8];
    lim.extend_from_slice(&limit.to_le_bytes());
    vec![
        Instruction {
            program_id: cb,
            accounts: vec![],
            data: heap,
        },
        Instruction {
            program_id: cb,
            accounts: vec![],
            data: lim,
        },
    ]
}

fn blockhash_cache() -> &'static Mutex<HashMap<String, ([u8; 32], Instant)>> {
    static CACHE: OnceLock<Mutex<HashMap<String, ([u8; 32], Instant)>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn invalidate_blockhash(endpoint: &str) {
    if let Ok(mut guard) = blockhash_cache().lock() {
        guard.remove(endpoint);
    }
}

fn get_blockhash_cached(endpoint: &str, force_fresh: bool) -> Result<[u8; 32], String> {
    if !force_fresh {
        if let Ok(guard) = blockhash_cache().lock() {
            if let Some(&(bh, at)) = guard.get(endpoint) {
                if at.elapsed() < BLOCKHASH_CACHE_TTL {
                    return Ok(bh);
                }
            }
        }
    }
    let bh = get_blockhash(endpoint)?;
    if let Ok(mut guard) = blockhash_cache().lock() {
        guard.insert(endpoint.to_string(), (bh, Instant::now()));
    }
    Ok(bh)
}

fn get_blockhash(endpoint: &str) -> Result<[u8; 32], String> {
    let s = rpc_call(
        endpoint,
        "getLatestBlockhash",
        json!([{"commitment":"confirmed"}]),
    )?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let h = solana_program::hash::Hash::from_str(&s).map_err(|e| format!("{e}"))?;
    Ok(h.to_bytes())
}

fn send_v1_tx_inner(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
    finalize: bool,
    fetch_meta: bool,
) -> Result<(String, u64, Option<Vec<u8>>, Option<u64>), String> {
    let payer_pk = pk_of(signers[0]);
    let mut sig = String::new();
    for attempt in 0..2 {
        let bh = get_blockhash_cached(endpoint, attempt > 0)?;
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
        match rpc_call(
            endpoint,
            "sendTransaction",
            json!([encoded, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
        ) {
            Ok(v) => {
                sig = v.as_str().ok_or("sig")?.to_string();
                break;
            }
            Err(e) if attempt == 0 && e.to_ascii_lowercase().contains("blockhash") => {
                invalidate_blockhash(endpoint);
                continue;
            }
            Err(e) => return Err(e),
        }
    }
    let target = if finalize { "finalized" } else { "confirmed" };
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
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
            if cs == "finalized" || (!finalize && cs == "confirmed") {
                if !fetch_meta {
                    return Ok((sig, 0, None, row["slot"].as_u64()));
                }
                let tx_commit = if finalize { "finalized" } else { "confirmed" };
                let mut tx = Value::Null;
                for _ in 0..20 {
                    tx = rpc_call(
                        endpoint,
                        "getTransaction",
                        json!([sig, {"encoding":"json","commitment":tx_commit,"maxSupportedTransactionVersion":1}]),
                    )?;
                    if !tx.is_null() && !tx["meta"].is_null() {
                        break;
                    }
                    thread::sleep(SEND_POLL_INTERVAL);
                }
                if tx.is_null() || tx["meta"].is_null() {
                    return Err(format!("tx {sig} metadata unavailable at {tx_commit}"));
                }
                if !tx["meta"]["err"].is_null() {
                    return Err(format!("tx {sig} meta err: {}", tx["meta"]["err"]));
                }
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                let slot = tx["slot"].as_u64().or_else(|| row["slot"].as_u64());
                let ret = tx["meta"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok());
                return Ok((sig, cu, ret, slot));
            }
        }
        thread::sleep(SEND_POLL_INTERVAL);
    }
    Err(format!("tx {sig} timed out waiting for {target}"))
}

fn send_v1_tx(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
    finalize: bool,
) -> Result<(String, u64, Option<Vec<u8>>), String> {
    let (sig, cu, ret, _) = send_v1_tx_inner(endpoint, ixs, signers, finalize, finalize)?;
    Ok((sig, cu, ret))
}

fn send_v1_tx_confirmed_with_meta(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
) -> Result<(String, u64, Option<Vec<u8>>, Option<u64>), String> {
    send_v1_tx_inner(endpoint, ixs, signers, false, true)
}

// ============================================================================
// Relayer Config, Admission Limits, In-Flight Deduplication, Progress Board
// ============================================================================

#[derive(Clone)]
struct Config {
    listen: String,
    rpc_url: String,
    funding: SigningKey,
    deposit_sponsor: Option<SigningKey>,
    allow_colocated_cosign: bool,
    pool: Pubkey,
    mint: Pubkey,
    registry: Pubkey,
    verifier: Pubkey,
    upload: Pubkey,
    payout_account: Pubkey,
    asset_id: u32,
    transfer_fee: u32,
    withdrawal_fee: u32,
    domain: [u8; 32],
    profile: [u8; 32],
    release: [u8; 32],
    unit: u64,
    recovery_dir: PathBuf,
    max_in_flight: usize,
    submit_per_hour: u32,
    spend_lamports_per_hour: u64,
    facts_per_minute: u32,
    test_upload_delay_ms: u64,
    prepared_session_ttl: Duration,
    use_registry_v1: bool,
    cors_allow_origin: Option<String>,
}

const SUBMIT_WINDOW_HOUR_MS: u64 = 3_600_000;
const SUBMIT_WINDOW_VERSION: u64 = 1;

#[derive(Clone, Copy, Debug)]
struct LimitWindow {
    window_start_ms: u64,
    submits: u32,
    start_funding_total: Option<u64>,
}

struct Flight {
    id: String,
    nullifier: [u8; 40],
    output_lane: u8,
    accounts: Option<[Pubkey; 3]>,
}

struct Limiter {
    max_in_flight: usize,
    preflight_cap: usize,
    submit_per_hour: u32,
    spend_lamports_per_hour: u64,
    preflight_in_flight: AtomicUsize,
    window: Mutex<LimitWindow>,
    state_path: Option<PathBuf>,
    lock_path: Option<PathBuf>,
    flights: Mutex<Vec<Flight>>,
    facts: FactsLimiter,
}

struct PreflightGuard<'a>(&'a Limiter);
impl Drop for PreflightGuard<'_> {
    fn drop(&mut self) {
        self.0.preflight_in_flight.fetch_sub(1, Ordering::AcqRel);
    }
}

impl Limiter {
    #[cfg(test)]
    fn new(cfg: &Config) -> Self {
        Self {
            max_in_flight: cfg.max_in_flight,
            preflight_cap: cfg.max_in_flight.saturating_mul(2).clamp(2, 16),
            submit_per_hour: cfg.submit_per_hour,
            spend_lamports_per_hour: cfg.spend_lamports_per_hour,
            preflight_in_flight: AtomicUsize::new(0),
            window: Mutex::new(LimitWindow {
                window_start_ms: unix_time_ms(),
                submits: 0,
                start_funding_total: None,
            }),
            state_path: None,
            lock_path: None,
            flights: Mutex::new(Vec::new()),
            facts: FactsLimiter::new(cfg.facts_per_minute),
        }
    }

    /// Persistent hourly submit/spend limiter (`0o600` JSON in `0o700` dir, `flock`-guarded).
    /// Closes the remaining operational note in `WALLET-PIN3.md` §5 and `RELAYER.md` §5:
    /// restarting `relayer_v2` no longer resets `submit_per_hour` or `spend_lamports_per_hour`.
    /// Corrupt state files fail closed.
    fn new_persistent(cfg: &Config, state_path: PathBuf) -> Result<Self, String> {
        let parent = state_path.parent().unwrap_or_else(|| Path::new("."));
        ensure_private_dir(parent)?;
        let lock_path = state_path.with_extension("lock");
        let limiter = Self {
            max_in_flight: cfg.max_in_flight,
            preflight_cap: cfg.max_in_flight.saturating_mul(2).clamp(2, 16),
            submit_per_hour: cfg.submit_per_hour,
            spend_lamports_per_hour: cfg.spend_lamports_per_hour,
            preflight_in_flight: AtomicUsize::new(0),
            window: Mutex::new(LimitWindow {
                window_start_ms: unix_time_ms(),
                submits: 0,
                start_funding_total: None,
            }),
            state_path: Some(state_path),
            lock_path: Some(lock_path),
            flights: Mutex::new(Vec::new()),
            facts: FactsLimiter::new(cfg.facts_per_minute),
        };
        let _flock = limiter.acquire_file_lock()?;
        let loaded = limiter.load_window_locked(unix_time_ms())?;
        *limiter.window.lock().map_err(|_| "window lock poisoned")? = loaded;
        Ok(limiter)
    }

    #[cfg(unix)]
    fn acquire_file_lock(
        &self,
    ) -> Result<Option<v2_wallet_service::file_lock::FileLockGuard>, String> {
        match &self.lock_path {
            Some(p) => Ok(Some(
                v2_wallet_service::file_lock::FileLockGuard::lock_exclusive(p)?,
            )),
            None => Ok(None),
        }
    }

    #[cfg(not(unix))]
    fn acquire_file_lock(&self) -> Result<Option<()>, String> {
        Ok(None)
    }

    fn reset_if_expired(w: &mut LimitWindow, now_ms: u64) {
        if now_ms.saturating_sub(w.window_start_ms) >= SUBMIT_WINDOW_HOUR_MS {
            *w = LimitWindow {
                window_start_ms: now_ms,
                submits: 0,
                start_funding_total: None,
            };
        }
    }

    fn load_window_locked(&self, now_ms: u64) -> Result<LimitWindow, String> {
        let Some(path) = &self.state_path else {
            return Err("submit window path missing".into());
        };
        let raw = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(LimitWindow {
                    window_start_ms: now_ms,
                    submits: 0,
                    start_funding_total: None,
                });
            }
            Err(e) => return Err(format!("read submit window {}: {e}", path.display())),
        };
        let v: Value = serde_json::from_str(&raw)
            .map_err(|e| format!("corrupt submit window {}: {e}", path.display()))?;
        if v.get("version").and_then(Value::as_u64) != Some(SUBMIT_WINDOW_VERSION) {
            return Err("unsupported submit window version".into());
        }
        let window_start_ms = v
            .get("window_start_ms")
            .and_then(Value::as_u64)
            .ok_or("missing window_start_ms")?;
        let submits_u64 = v
            .get("submits")
            .and_then(Value::as_u64)
            .ok_or("missing submits")?;
        let submits = u32::try_from(submits_u64).map_err(|_| "submits overflow")?;
        let start_funding_total = match v.get("start_funding_total") {
            None | Some(Value::Null) => None,
            Some(x) => Some(x.as_u64().ok_or("invalid start_funding_total")?),
        };
        let mut w = LimitWindow {
            window_start_ms,
            submits,
            start_funding_total,
        };
        Self::reset_if_expired(&mut w, now_ms);
        Ok(w)
    }

    fn save_window_locked(&self, w: &LimitWindow) -> Result<(), String> {
        let Some(path) = &self.state_path else {
            return Ok(());
        };
        let body = json!({
            "version": SUBMIT_WINDOW_VERSION,
            "window_start_ms": w.window_start_ms,
            "submits": w.submits,
            "start_funding_total": w.start_funding_total,
        })
        .to_string();
        durable_write(path, body.as_bytes())
    }

    fn refresh_window_locked(&self, w: &mut LimitWindow, now_ms: u64) -> Result<(), String> {
        if self.state_path.is_some() {
            *w = self.load_window_locked(now_ms)?;
        } else {
            Self::reset_if_expired(w, now_ms);
        }
        Ok(())
    }

    /// Cheap pre-preflight gate (`R4`): reject exhausted hourly quotas, saturated flight
    /// slots, and excess concurrent preflights BEFORE running submission parsing, RPC
    /// queries, or host STARK verification (`verify_unobserved`).
    fn enter_preflight(&self) -> Result<PreflightGuard<'_>, (u16, &'static str)> {
        {
            let flights = self.flights.lock().map_err(|_| (503, "busy"))?;
            let mut w = self.window.lock().map_err(|_| (503, "busy"))?;
            let _flock = self
                .acquire_file_lock()
                .map_err(|_| (503, "submit window lock unavailable"))?;
            self.refresh_window_locked(&mut w, unix_time_ms())
                .map_err(|_| (503, "submit window unavailable"))?;
            if w.submits >= self.submit_per_hour {
                return Err((429, "rate limit"));
            }
            if flights.len() >= self.max_in_flight {
                return Err((503, "busy"));
            }
        }
        loop {
            let cur = self.preflight_in_flight.load(Ordering::Acquire);
            if cur >= self.preflight_cap {
                return Err((503, "busy"));
            }
            if self
                .preflight_in_flight
                .compare_exchange(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return Ok(PreflightGuard(self));
            }
        }
    }

    /// Check in-flight deduplication (`W3`), rate/spend limits, and funding balance atomically.
    /// When `prefetched_funding_bal` is provided and there are no other in-flight jobs, avoids
    /// an extra `getMultipleAccounts` RPC round-trip.
    fn admit_submit(
        &self,
        rpc_url: &str,
        funding_pk: Pubkey,
        id: &str,
        nullifier: [u8; 40],
        output_lane: u8,
        need: u64,
        prefetched_funding_bal: Option<u64>,
    ) -> Result<(), (u16, Option<&'static str>, &'static str)> {
        let mut flights = self.flights.lock().map_err(|_| (503, None, "busy"))?;
        let mut w = self.window.lock().map_err(|_| (503, None, "busy"))?;
        let _flock = self
            .acquire_file_lock()
            .map_err(|_| (503, None, "submit window lock unavailable"))?;
        self.refresh_window_locked(&mut w, unix_time_ms())
            .map_err(|_| (503, None, "submit window unavailable"))?;

        // W3: Reject duplicate in-flight nullifiers and conflicting output-lane submissions.
        if flights.iter().any(|f| f.nullifier == nullifier) {
            return Err((409, Some("already_spent"), "duplicate in-flight nullifier"));
        }
        if flights.iter().any(|f| f.output_lane == output_lane) {
            return Err((
                409,
                Some("reprove"),
                "output lane already has an in-flight payment",
            ));
        }

        if w.submits >= self.submit_per_hour {
            return Err((429, None, "rate limit"));
        }
        if flights.len() >= self.max_in_flight {
            return Err((503, None, "busy"));
        }

        let (funding_bal, held, outstanding) = if flights.is_empty() {
            if let Some(bal) = prefetched_funding_bal {
                (bal, 0u64, 0u64)
            } else {
                let snap = rpc_call(
                    rpc_url,
                    "getMultipleAccounts",
                    json!([[funding_pk.to_string()], {"commitment": "confirmed", "encoding": "base64"}]),
                )
                .map_err(|_| (503, None, "balance unavailable"))?;
                let vals = snap["value"]
                    .as_array()
                    .filter(|a| a.len() == 1)
                    .ok_or((503, None, "balance unavailable"))?;
                let b = if vals[0].is_null() {
                    0
                } else {
                    vals[0]["lamports"].as_u64().unwrap_or(0)
                };
                (b, 0u64, 0u64)
            }
        } else {
            // Snapshot funding + in-flight accounts in one getMultipleAccounts (V1 bin/relayer.rs:807-832).
            let mut keys = vec![funding_pk.to_string()];
            for f in flights.iter() {
                if let Some(accts) = &f.accounts {
                    keys.extend(accts.iter().map(ToString::to_string));
                }
            }
            let snap = rpc_call(
                rpc_url,
                "getMultipleAccounts",
                json!([keys, {"commitment": "confirmed", "encoding": "base64"}]),
            )
            .map_err(|_| (503, None, "balance unavailable"))?;
            let vals = snap["value"]
                .as_array()
                .filter(|a| a.len() == keys.len())
                .ok_or((503, None, "balance unavailable"))?;
            let lamports = |i: usize| -> u64 {
                if vals[i].is_null() {
                    0
                } else {
                    vals[i]["lamports"].as_u64().unwrap_or(0)
                }
            };
            let fb = lamports(0);
            let (mut h_total, mut out_total, mut at) = (0u64, 0u64, 1usize);
            for f in flights.iter() {
                let mut h = 0u64;
                if f.accounts.is_some() {
                    for i in at..at + 3 {
                        h = h.saturating_add(lamports(i));
                    }
                    at += 3;
                }
                h_total = h_total.saturating_add(h);
                out_total = out_total.saturating_add(need.saturating_sub(h));
            }
            (fb, h_total, out_total)
        };
        let total = funding_bal.saturating_add(held);
        let start = *w.start_funding_total.get_or_insert(total);
        if start.saturating_sub(total) >= self.spend_lamports_per_hour {
            return Err((429, None, "spend limit"));
        }
        if funding_bal < outstanding.saturating_add(need) {
            return Err((503, None, "insufficient funding balance"));
        }
        let mut next = *w;
        next.submits = next.submits.saturating_add(1);
        self.save_window_locked(&next)
            .map_err(|_| (503, None, "submit window persist failed"))?;
        *w = next;
        flights.push(Flight {
            id: id.to_string(),
            nullifier,
            output_lane,
            accounts: None,
        });
        Ok(())
    }

    /// Gate `POST /prepare` against the same hourly submit and spend caps so pre-staged
    /// funding cannot bypass admission controls.
    fn check_prepare_quota(
        &self,
        rpc_url: &str,
        funding_pk: Pubkey,
        need: u64,
        active_prepared: usize,
    ) -> Result<(), (u16, &'static str)> {
        let flights = self.flights.lock().map_err(|_| (503, "busy"))?;
        let mut w = self.window.lock().map_err(|_| (503, "busy"))?;
        let _flock = self
            .acquire_file_lock()
            .map_err(|_| (503, "submit window lock unavailable"))?;
        self.refresh_window_locked(&mut w, unix_time_ms())
            .map_err(|_| (503, "submit window unavailable"))?;
        if w.submits >= self.submit_per_hour {
            return Err((429, "rate limit"));
        }
        if flights.len().saturating_add(active_prepared) >= self.max_in_flight {
            return Err((503, "busy"));
        }
        let snap = rpc_call(
            rpc_url,
            "getBalance",
            json!([funding_pk.to_string(), {"commitment": "confirmed"}]),
        )
        .map_err(|_| (503, "balance unavailable"))?;
        let funding_bal = snap["value"].as_u64().unwrap_or(0);
        let start = *w.start_funding_total.get_or_insert(funding_bal);
        if start.saturating_sub(funding_bal) >= self.spend_lamports_per_hour {
            return Err((429, "spend limit"));
        }
        if funding_bal < need {
            return Err((503, "insufficient funding balance"));
        }
        Ok(())
    }

    #[cfg(test)]
    fn check_dedup_for_test(
        &self,
        id: &str,
        nullifier: [u8; 40],
        output_lane: u8,
    ) -> Result<(), (u16, Option<&'static str>, &'static str)> {
        let mut flights = self.flights.lock().unwrap();
        if flights.iter().any(|f| f.nullifier == nullifier) {
            return Err((409, Some("already_spent"), "duplicate in-flight nullifier"));
        }
        if flights.iter().any(|f| f.output_lane == output_lane) {
            return Err((
                409,
                Some("reprove"),
                "output lane already has an in-flight payment",
            ));
        }
        flights.push(Flight {
            id: id.to_string(),
            nullifier,
            output_lane,
            accounts: None,
        });
        Ok(())
    }

    fn set_flight_accounts(&self, id: &str, accts: [Pubkey; 3]) {
        if let Ok(mut flights) = self.flights.lock() {
            if let Some(f) = flights.iter_mut().find(|f| f.id == id) {
                f.accounts = Some(accts);
            }
        }
    }

    fn release_flight(&self, id: &str) {
        if let Ok(mut flights) = self.flights.lock() {
            flights.retain(|f| f.id != id);
        }
    }
}

#[derive(Default, Clone)]
struct Progress {
    plan: Vec<(String, usize)>,
    txs: Vec<Value>,
    outcome: Option<String>,
    verify_cu: Option<u64>,
    return_data_sha256: Option<String>,
    error: Option<String>,
    closed_on_failure: bool,
    swept_lamports: Option<u64>,
    staging_seconds: Option<f64>,
    upload_seconds: Option<f64>,
}

impl Progress {
    fn to_json(&self) -> Value {
        let plan: Vec<Value> = self
            .plan
            .iter()
            .map(|(s, n)| json!({"stage": s, "n": n}))
            .collect();
        json!({
            "plan": plan,
            "txs": self.txs,
            "outcome": self.outcome,
            "verify_cu": self.verify_cu,
            "return_data_sha256": self.return_data_sha256,
            "error": self.error,
            "closed_on_failure": self.closed_on_failure,
            "swept_lamports": self.swept_lamports,
            "staging_seconds": self.staging_seconds,
            "upload_seconds": self.upload_seconds,
        })
    }

    fn from_json(v: &Value) -> Option<Self> {
        let plan = v
            .get("plan")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|row| {
                        Some((
                            row.get("stage")?.as_str()?.to_string(),
                            row.get("n")?.as_u64()? as usize,
                        ))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let txs = v
            .get("txs")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        Some(Self {
            plan,
            txs,
            outcome: v.get("outcome").and_then(Value::as_str).map(String::from),
            verify_cu: v.get("verify_cu").and_then(Value::as_u64),
            return_data_sha256: v
                .get("return_data_sha256")
                .and_then(Value::as_str)
                .map(String::from),
            error: v.get("error").and_then(Value::as_str).map(String::from),
            closed_on_failure: v
                .get("closed_on_failure")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            swept_lamports: v.get("swept_lamports").and_then(Value::as_u64),
            staging_seconds: v.get("staging_seconds").and_then(Value::as_f64),
            upload_seconds: v.get("upload_seconds").and_then(Value::as_f64),
        })
    }
}

fn finalized_verify_cu(txs: &[Value]) -> Option<Option<u64>> {
    txs.iter().find_map(|t| {
        let state = t.get("state").and_then(Value::as_str);
        if t.get("stage").and_then(Value::as_str) == Some("verify")
            && (state == Some("finalized") || state == Some("confirmed"))
        {
            Some(t.get("cu").and_then(Value::as_u64))
        } else {
            None
        }
    })
}

fn has_finalized_verify(txs: &[Value]) -> bool {
    finalized_verify_cu(txs).is_some()
}

struct BoardStore {
    map: Mutex<BTreeMap<String, Progress>>,
    cv: Condvar,
    status_dir: PathBuf,
}

impl BoardStore {
    fn load(recovery_dir: &Path) -> Self {
        let status_dir = recovery_dir.join("status");
        // R6: Enforce owner-only 0o700 permissions on recovery_dir/status.
        let _ = ensure_private_dir(&status_dir);
        let mut map = BTreeMap::new();
        if let Ok(entries) = fs::read_dir(&status_dir) {
            for ent in entries.flatten() {
                let p = ent.path();
                if p.extension().and_then(|s| s.to_str()) != Some("json") {
                    continue;
                }
                let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
                    continue;
                };
                if let Ok(raw) = fs::read(&p) {
                    if let Ok(v) = serde_json::from_slice::<Value>(&raw) {
                        if let Some(mut prog) = Progress::from_json(&v) {
                            if prog.outcome.is_none() {
                                // R3: If Stage-3 verify already confirmed/finalised before crash, classify as settled.
                                if let Some(cu_opt) = finalized_verify_cu(&prog.txs) {
                                    prog.outcome = Some("settled".into());
                                    if prog.verify_cu.is_none() {
                                        prog.verify_cu = cu_opt;
                                    }
                                    prog.closed_on_failure = false;
                                    prog.error = None;
                                } else {
                                    prog.outcome = Some("unknown".into());
                                    prog.error =
                                        Some("relayer restarted while job in flight".into());
                                }
                            }
                            map.insert(stem.to_string(), prog);
                        }
                    }
                }
            }
        }
        Self {
            map: Mutex::new(map),
            cv: Condvar::new(),
            status_dir,
        }
    }

    fn insert(&self, id: &str, prog: Progress) {
        let j = prog.to_json().to_string();
        if let Ok(mut m) = self.map.lock() {
            m.insert(id.to_string(), prog);
            self.cv.notify_all();
        }
        let _ = durable_write(&self.status_dir.join(format!("{id}.json")), j.as_bytes());
    }

    fn update(&self, id: &str, f: impl FnOnce(&mut Progress)) {
        let Ok(mut m) = self.map.lock() else {
            return;
        };
        if let Some(p) = m.get_mut(id) {
            f(p);
            let j = p.to_json().to_string();
            // Persist to disk before exposing the update to readers or waking long-poll waiters.
            let _ = durable_write(&self.status_dir.join(format!("{id}.json")), j.as_bytes());
            self.cv.notify_all();
        }
    }

    fn get(&self, id: &str) -> Option<Progress> {
        self.map.lock().ok()?.get(id).cloned()
    }

    /// Long-poll wait until `outcome` is set, `txs.len() > after_txs`, or `wait` elapses.
    fn wait_for_update(&self, id: &str, after_txs: Option<usize>, wait: Duration) -> Option<Progress> {
        let mut guard = self.map.lock().ok()?;
        let deadline = Instant::now() + wait;
        loop {
            let p = guard.get(id)?;
            if p.outcome.is_some()
                || after_txs.map_or(false, |n| p.txs.len() > n)
                || Instant::now() >= deadline
            {
                return Some(p.clone());
            }
            let rem = deadline.saturating_duration_since(Instant::now());
            let (g, _) = self.cv.wait_timeout(guard, rem).ok()?;
            guard = g;
        }
    }
}

type Board = Arc<BoardStore>;

// ============================================================================
// Overlapped Stage-1 Pre-Staging Sessions (`POST /prepare` + TTL Reaper)
// ============================================================================

#[derive(Clone, Debug)]
enum PreparedStage1 {
    Running,
    Ready { open_sig: String },
    Failed(String),
}

struct PreparedSession {
    session_id: String,
    base_seed: [u8; 32],
    base_pk: Pubkey,
    seed_str: String,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
    recovery_file: PathBuf,
    created_at: Instant,
    claimed: AtomicBool,
    stage1: Mutex<PreparedStage1>,
    stage1_cv: Condvar,
}

impl PreparedSession {
    fn set_stage1(&self, st: PreparedStage1) {
        if let Ok(mut g) = self.stage1.lock() {
            *g = st;
            self.stage1_cv.notify_all();
        }
    }

    fn wait_stage1(&self, timeout: Duration) -> Result<String, String> {
        let mut g = self.stage1.lock().map_err(|_| "prepared lock poisoned".to_string())?;
        let deadline = Instant::now() + timeout;
        loop {
            match &*g {
                PreparedStage1::Ready { open_sig } => return Ok(open_sig.clone()),
                PreparedStage1::Failed(e) => return Err(e.clone()),
                PreparedStage1::Running => {
                    let rem = deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        return Err("prepared Stage 1 timed out".into());
                    }
                    let (ng, _) = self
                        .stage1_cv
                        .wait_timeout(g, rem)
                        .map_err(|_| "prepared wait failed".to_string())?;
                    g = ng;
                }
            }
        }
    }
}

struct PreparedSessionStore {
    sessions: Mutex<HashMap<String, Arc<PreparedSession>>>,
    /// `base_pk`s currently claimed by an in-flight payment or cleanup thread; kept populated until
    /// `PreparedLease` drops so `sweep_orphan_staging` can never race an active staging session.
    in_use_bases: Mutex<HashSet<Pubkey>>,
    ttl: Duration,
}

struct PreparedLease {
    sess: Arc<PreparedSession>,
    store: Arc<PreparedSessionStore>,
}

impl std::ops::Deref for PreparedLease {
    type Target = PreparedSession;
    fn deref(&self) -> &Self::Target {
        &self.sess
    }
}

impl Drop for PreparedLease {
    fn drop(&mut self) {
        if let Ok(mut g) = self.store.in_use_bases.lock() {
            g.remove(&self.sess.base_pk);
        }
    }
}

impl PreparedSessionStore {
    fn new(ttl: Duration) -> Arc<Self> {
        Arc::new(Self {
            sessions: Mutex::new(HashMap::new()),
            in_use_bases: Mutex::new(HashSet::new()),
            ttl,
        })
    }

    fn len(&self) -> usize {
        self.sessions.lock().map(|m| m.len()).unwrap_or(0)
    }

    fn insert(&self, sess: Arc<PreparedSession>) {
        if let Ok(mut m) = self.sessions.lock() {
            m.insert(sess.session_id.clone(), sess);
        }
    }

    fn remove_unclaimed(&self, session_id: &str) {
        if let Ok(mut m) = self.sessions.lock() {
            m.remove(session_id);
        }
    }

    fn take(self: &Arc<Self>, session_id: &str) -> Option<PreparedLease> {
        let mut m = self.sessions.lock().ok()?;
        let sess = m.remove(session_id)?;
        if sess.claimed.swap(true, Ordering::AcqRel) {
            return None;
        }
        if let Ok(mut u) = self.in_use_bases.lock() {
            u.insert(sess.base_pk);
        }
        Some(PreparedLease {
            sess,
            store: Arc::clone(self),
        })
    }

    fn contains_base_pk(&self, base_pk: &Pubkey) -> bool {
        let in_sessions = self
            .sessions
            .lock()
            .map(|m| m.values().any(|s| s.base_pk == *base_pk))
            .unwrap_or(true);
        if in_sessions {
            return true;
        }
        self.in_use_bases
            .lock()
            .map(|u| u.contains(base_pk))
            .unwrap_or(true)
    }

    fn take_expired(self: &Arc<Self>) -> Vec<PreparedLease> {
        let mut expired = Vec::new();
        if let Ok(mut m) = self.sessions.lock() {
            let keys: Vec<String> = m
                .iter()
                .filter(|(_, s)| !s.claimed.load(Ordering::Acquire) && s.created_at.elapsed() >= self.ttl)
                .map(|(k, _)| k.clone())
                .collect();
            for k in keys {
                if let Some(s) = m.remove(&k) {
                    if !s.claimed.swap(true, Ordering::AcqRel) {
                        if let Ok(mut u) = self.in_use_bases.lock() {
                            u.insert(s.base_pk);
                        }
                        expired.push(PreparedLease {
                            sess: s,
                            store: Arc::clone(self),
                        });
                    }
                }
            }
        }
        expired
    }
}

fn cleanup_prepared_session(cfg: &Config, sess: &PreparedSession) -> (Option<String>, u64, bool) {
    // Wait briefly if Stage 1 is still in flight so we close/sweep after funding lands.
    let _ = sess.wait_stage1(Duration::from_secs(30));
    let base_kp = SigningKey::from_bytes(&sess.base_seed);
    cleanup_staging(
        cfg,
        &base_kp,
        &sess.seed_str,
        sess.proof_pk,
        sess.vcheck_pk,
        cfg.upload,
        cfg.verifier,
        &sess.recovery_file,
    )
}

fn prepared_reaper_loop(cfg: Config, store: Arc<PreparedSessionStore>) {
    loop {
        thread::sleep(Duration::from_secs(1));
        for lease in store.take_expired() {
            let cfg_c = cfg.clone();
            thread::spawn(move || {
                let (_sig, swept, cleaned) = cleanup_prepared_session(&cfg_c, &lease);
                eprintln!(
                    "relayer_v2 prepared session {} expired without submit: swept={} cleaned={}",
                    lease.session_id, swept, cleaned
                );
            });
        }
    }
}

fn start_prepared_session(
    cfg: &Config,
    limiter: &Limiter,
    store: &Arc<PreparedSessionStore>,
) -> Result<(String, Pubkey), (u16, String)> {
    let blob_len = (TREE_STATE_24_BYTES + PROOF_BYTES) as u64;
    let proof_rent = cached_rent_min(&cfg.rpc_url, blob_len).map_err(|e| (503, e))?;
    let vcheck_rent = cached_rent_min(&cfg.rpc_url, 1768).map_err(|e| (503, e))?;
    let marker_rent = cached_rent_min(&cfg.rpc_url, 48).map_err(|e| (503, e))?;
    let page_rent = cached_rent_min(&cfg.rpc_url, 5184).map_err(|e| (503, e))?;
    let need_lamports = proof_rent + vcheck_rent + marker_rent + page_rent + 2_000_000;

    let funding_pk = pk_of(&cfg.funding);
    limiter
        .check_prepare_quota(&cfg.rpc_url, funding_pk, need_lamports, store.len())
        .map_err(|(c, m)| (c, m.to_string()))?;

    let mut sid_bytes = [0u8; 8];
    getrandom::fill(&mut sid_bytes).unwrap();
    let session_id = hex_encode(&sid_bytes);
    let mut base_seed = [0u8; 32];
    getrandom::fill(&mut base_seed).unwrap();
    let base_kp = SigningKey::from_bytes(&base_seed);
    let base_pk = pk_of(&base_kp);
    let mut seed_rand = [0u8; 16];
    getrandom::fill(&mut seed_rand).unwrap();
    let seed_str = hex_encode(&seed_rand);
    let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.upload).unwrap();
    let vcheck_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.verifier).unwrap();

    // Register in `store` BEFORE persisting `{base_pk}.base` so `sweep_orphan_staging` can never
    // mistake the brand-new recovery record for an orphan.
    let recovery_file = cfg.recovery_dir.join(format!("{base_pk}.base"));
    let sess = Arc::new(PreparedSession {
        session_id: session_id.clone(),
        base_seed,
        base_pk,
        seed_str: seed_str.clone(),
        proof_pk,
        vcheck_pk,
        recovery_file: recovery_file.clone(),
        created_at: Instant::now(),
        claimed: AtomicBool::new(false),
        stage1: Mutex::new(PreparedStage1::Running),
        stage1_cv: Condvar::new(),
    });
    store.insert(Arc::clone(&sess));

    // W2: Persist 0o600 fsynced recovery record BEFORE sending Stage 1 funding.
    let rec = RecoveryRecord {
        base_pk,
        base_seed,
        seed_str: seed_str.clone(),
        proof_pk,
        vcheck_pk,
        upload: cfg.upload,
        verifier: cfg.verifier,
        job_id: None,
    };
    if let Err(e) = durable_write(&recovery_file, &rec.encode_json()) {
        store.remove_unclaimed(&session_id);
        return Err((503, format!("prepare recovery write failed: {e}")));
    }

    let cfg_bg = cfg.clone();
    thread::spawn(move || {
        #[allow(deprecated)]
        let open_ixs = vec![
            solana_program::system_instruction::transfer(&funding_pk, &base_pk, need_lamports),
            solana_program::system_instruction::create_account_with_seed(
                &base_pk,
                &proof_pk,
                &base_pk,
                &seed_str,
                proof_rent,
                blob_len,
                &cfg_bg.upload,
            ),
            solana_program::system_instruction::create_account_with_seed(
                &base_pk,
                &vcheck_pk,
                &base_pk,
                &seed_str,
                vcheck_rent,
                1768,
                &cfg_bg.verifier,
            ),
        ];
        match send_v1_tx(&cfg_bg.rpc_url, &open_ixs, &[&cfg_bg.funding, &base_kp], false) {
            Ok((open_sig, _, _)) => sess.set_stage1(PreparedStage1::Ready { open_sig }),
            Err(e) => sess.set_stage1(PreparedStage1::Failed(e)),
        }
    });

    Ok((session_id, base_pk))
}

// ============================================================================
// Recovery Record (Defect W2)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
struct RecoveryRecord {
    base_pk: Pubkey,
    base_seed: [u8; 32],
    seed_str: String,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
    upload: Pubkey,
    verifier: Pubkey,
    job_id: Option<String>,
}

impl RecoveryRecord {
    fn encode_json(&self) -> Vec<u8> {
        json!({
            "version": 1,
            "base_pk": self.base_pk.to_string(),
            "base_seed": hex_encode(&self.base_seed),
            "seed_str": self.seed_str,
            "proof_pk": self.proof_pk.to_string(),
            "vcheck_pk": self.vcheck_pk.to_string(),
            "upload": self.upload.to_string(),
            "verifier": self.verifier.to_string(),
            "job_id": self.job_id,
        })
        .to_string()
        .into_bytes()
    }

    fn decode_json(raw: &[u8]) -> Result<Self, String> {
        let v: Value = serde_json::from_slice(raw).map_err(|e| format!("bad recovery json: {e}"))?;
        if v.get("version").and_then(Value::as_u64) != Some(1) {
            return Err("unsupported recovery record version".into());
        }
        let base_seed: [u8; 32] =
            hex_decode_fixed(v["base_seed"].as_str().ok_or("missing base_seed")?)?;
        let base_kp = SigningKey::from_bytes(&base_seed);
        let derived_base_pk = pk_of(&base_kp);
        let base_pk = Pubkey::from_str(v["base_pk"].as_str().ok_or("missing base_pk")?)
            .map_err(|e| format!("bad base_pk: {e}"))?;
        if base_pk != derived_base_pk {
            return Err("recovery base_pk does not match base_seed".into());
        }
        let seed_str = v["seed_str"]
            .as_str()
            .ok_or("missing seed_str")?
            .to_string();
        let upload = Pubkey::from_str(v["upload"].as_str().ok_or("missing upload")?)
            .map_err(|e| format!("bad upload: {e}"))?;
        let verifier = Pubkey::from_str(v["verifier"].as_str().ok_or("missing verifier")?)
            .map_err(|e| format!("bad verifier: {e}"))?;
        let proof_pk = Pubkey::from_str(v["proof_pk"].as_str().ok_or("missing proof_pk")?)
            .map_err(|e| format!("bad proof_pk: {e}"))?;
        let vcheck_pk = Pubkey::from_str(v["vcheck_pk"].as_str().ok_or("missing vcheck_pk")?)
            .map_err(|e| format!("bad vcheck_pk: {e}"))?;
        let exp_proof = Pubkey::create_with_seed(&base_pk, &seed_str, &upload)
            .map_err(|e| format!("proof_pk derive: {e}"))?;
        let exp_vcheck = Pubkey::create_with_seed(&base_pk, &seed_str, &verifier)
            .map_err(|e| format!("vcheck_pk derive: {e}"))?;
        if proof_pk != exp_proof || vcheck_pk != exp_vcheck {
            return Err("recovery derived staging addresses mismatch".into());
        }
        let job_id = v.get("job_id").and_then(Value::as_str).map(String::from);
        Ok(Self {
            base_pk,
            base_seed,
            seed_str,
            proof_pk,
            vcheck_pk,
            upload,
            verifier,
            job_id,
        })
    }
}

// ============================================================================
// Submission Parsing, Carrier Integrity & On-Chain Preflight (D4 / W3)
// ============================================================================

struct ParsedSubmission {
    request: PairForestTerminalRequest24,
    request_bytes: [u8; TERMINAL_REQUEST_24_BYTES],
    afterstate: PairVerifiedAfterstate24,
    afterstate_bytes: Vec<u8>,
    proof: Vec<u8>,
    hints: [u8; W24_BUMP_HINTS_BYTES],
    carrier: Vec<u8>,
    nullifier_bytes: [u8; 40],
}

struct SubmissionPolicy {
    pool: Pubkey,
    master: Pubkey,
    is_native: bool,
    domain: [u8; 32],
    profile: [u8; 32],
    release: [u8; 32],
    asset_id: u32,
    transfer_fee: u32,
    withdrawal_fee: u32,
    payout_account: Pubkey,
}

impl SubmissionPolicy {
    fn from_config(cfg: &Config) -> Self {
        let master = pool_v1_pair_forest_master_address(&cfg.pool, &cfg.mint).0;
        Self {
            pool: cfg.pool,
            master,
            is_native: cfg.mint == NATIVE_SOL_ASSET_MINT,
            domain: cfg.domain,
            profile: cfg.profile,
            release: cfg.release,
            asset_id: cfg.asset_id,
            transfer_fee: cfg.transfer_fee,
            withdrawal_fee: cfg.withdrawal_fee,
            payout_account: cfg.payout_account,
        }
    }
}

fn validate_carrier_v2(
    carrier: &[u8],
    withdrawal: bool,
    expected_digest: &[u8; 32],
) -> Result<(), String> {
    let expected_len = if withdrawal {
        ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES
    } else {
        ASC8_V2_TRANSFER_CARRIER_24_BYTES
    };
    let expected_kind = if withdrawal { 2u8 } else { 1u8 };
    if carrier.len() != expected_len
        || carrier[0..4] != POOL_V1_DELIVERY_CARRIER_MAGIC
        || carrier[4] != POOL_V2_DELIVERY_CARRIER_VERSION
        || carrier[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] != expected_kind
        || carrier[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] != ASC8_V2_SCHEME_W24_XWING
    {
        return Err("invalid ASC8 v2 carrier header or length".into());
    }
    let mut h = Sha256::new();
    h.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
    h.update(&carrier[ASC8_V2_HEADER_BYTES..]);
    let actual: [u8; 32] = h.finalize().into();
    if &actual != expected_digest {
        return Err("ASC8 delivery_digest mismatch".into());
    }
    if withdrawal {
        validate_envelope_header(&carrier[ASC8_V2_HEADER_BYTES..], false)?;
    } else {
        validate_envelope_header(
            &carrier[ASC8_V2_HEADER_BYTES..ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES],
            true,
        )?;
        validate_envelope_header(
            &carrier[ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES..],
            false,
        )?;
    }
    Ok(())
}

/// Strictly decode and validate an `AS2REL01` submission against relayer policy before
/// any RPC call or funding (ports V1 `PublicationRequest::decode`, Defect D4 / W3).
fn parse_and_validate_submission(
    body: &[u8],
    pol: &SubmissionPolicy,
) -> Result<ParsedSubmission, String> {
    let min_len = 8
        + TERMINAL_REQUEST_24_BYTES
        + TREE_STATE_24_BYTES
        + PROOF_BYTES
        + W24_BUMP_HINTS_BYTES
        + 2;
    if body.len() < min_len || &body[0..8] != V2_RELAY_MAGIC {
        return Err("invalid V2 submission framing".into());
    }
    let mut off = 8;
    let request_bytes: [u8; TERMINAL_REQUEST_24_BYTES] = body
        [off..off + TERMINAL_REQUEST_24_BYTES]
        .try_into()
        .unwrap();
    off += TERMINAL_REQUEST_24_BYTES;
    let request =
        PairForestTerminalRequest24::decode(&request_bytes).map_err(|_| "bad request24")?;
    let afterstate_bytes = body[off..off + TREE_STATE_24_BYTES].to_vec();
    off += TREE_STATE_24_BYTES;
    let afterstate =
        PairVerifiedAfterstate24::decode(&afterstate_bytes).map_err(|_| "bad afterstate24")?;
    if afterstate.next_pair_index == 0 {
        return Err("invalid afterstate next_pair_index 0".into());
    }
    let proof = body[off..off + PROOF_BYTES].to_vec();
    off += PROOF_BYTES;
    let hints: [u8; W24_BUMP_HINTS_BYTES] = body[off..off + W24_BUMP_HINTS_BYTES]
        .try_into()
        .unwrap();
    off += W24_BUMP_HINTS_BYTES;
    let carrier_len = u16::from_le_bytes(body[off..off + 2].try_into().unwrap()) as usize;
    off += 2;
    if body.len() != off + carrier_len {
        return Err("carrier length framing mismatch".into());
    }
    let carrier = body[off..off + carrier_len].to_vec();

    if request.pool != pol.pool.to_bytes() {
        return Err("request pool program mismatch".into());
    }
    if request.verifier_profile != pol.profile || request.verifier_release != pol.release {
        return Err("verifier profile or release mismatch".into());
    }
    let nf = request.payment.nullifier();
    let derived_lane = pair_forest_output_lane_24(&nf).map_err(|_| "invalid nullifier")?;
    if request.output_lane != derived_lane {
        return Err("request output_lane mismatch".into());
    }
    let nullifier_bytes = encode_digest24_canonical(&nf);

    let (
        withdrawal,
        expected_fee,
        actual_fee,
        actual_payout,
        actual_asset,
        p_pool,
        p_dom,
        d_digest,
    ) = match request.payment {
        PaymentPublic24::PrivateTransfer(t) => (
            false,
            pol.transfer_fee,
            t.fee_amount,
            t.fee_payout_token_account,
            t.asset_id.0,
            t.pool,
            t.deployment_domain,
            t.delivery_digest,
        ),
        PaymentPublic24::Withdrawal(w) => (
            true,
            pol.withdrawal_fee,
            w.fee_amount,
            w.fee_payout_token_account,
            w.asset_id.0,
            w.pool,
            w.deployment_domain,
            w.delivery_digest,
        ),
    };
    if p_pool != pol.master.to_bytes() || p_dom != pol.domain {
        return Err("payment master pool or deployment domain mismatch".into());
    }
    if actual_asset != pol.asset_id
        || actual_fee != expected_fee
        || (actual_fee > 0 && actual_payout != pol.payout_account.to_bytes())
        || (actual_fee == 0 && actual_payout != [0u8; 32])
    {
        return Err("fee or payout mismatch".into());
    }
    // Finding F4 parity: zero-fee transfers must carry zero vault hints.
    if !withdrawal && actual_fee == 0 && (hints[2] != 0 || hints[3] != 0) {
        return Err("non-zero vault hints on zero-fee transfer".into());
    }
    if pol.is_native && hints[2] != 0 {
        return Err("non-zero vault_auth_bump on native SOL pool".into());
    }
    validate_carrier_v2(&carrier, withdrawal, &d_digest)?;

    Ok(ParsedSubmission {
        request,
        request_bytes,
        afterstate,
        afterstate_bytes,
        proof,
        hints,
        carrier,
        nullifier_bytes,
    })
}

enum PreflightError {
    AlreadySpent(String),
    StaleLane(String),
    BadState(String),
}

struct PreflightContext {
    master: Pubkey,
    ckpt_pk: Pubkey,
    lane_pk: Pubkey,
    cur_page_pk: Pubkey,
    next_page_pk: Pubkey,
    is_rollover: bool,
    marker_pk: Pubkey,
    need_lamports: u64,
    proof_rent: u64,
    vcheck_rent: u64,
    funding_lamports: u64,
}

/// Pure helper validating withdrawal destination and vault bump hints (`W3`).
#[allow(clippy::too_many_arguments)]
fn check_vault_hints_and_dest_aliases(
    is_native: bool,
    withdrawal: bool,
    fee: u32,
    hints: [u8; W24_BUMP_HINTS_BYTES],
    expected_vault_auth_bump: u8,
    expected_vault_bump: u8,
    dest_pk: Option<Pubkey>,
    forbidden: &[Pubkey],
) -> Result<(), String> {
    if withdrawal || fee > 0 {
        if is_native {
            if hints[2] != 0 || hints[3] != expected_vault_bump {
                return Err("native vault bump hint does not match canonical PDA".into());
            }
        } else if hints[2] != expected_vault_auth_bump || hints[3] != expected_vault_bump {
            return Err("SPL vault bump hints do not match canonical PDAs".into());
        }
    }
    if let Some(dest) = dest_pk {
        if dest == Pubkey::default() {
            return Err("withdrawal destination cannot be zero pubkey".into());
        }
        if forbidden.contains(&dest) {
            return Err("withdrawal destination aliases a pool, vault, PDA, or payout account".into());
        }
    }
    Ok(())
}

/// Pure helper checking on-chain withdrawal destination account layout and vault balance (`W3`,
/// matching `programs/aspis-pool/src/vault.rs:505-601, 997-1042`).
fn check_custody_accounts_state(
    is_native: bool,
    expected_mint: Pubkey,
    unit: u64,
    withdrawal_amount: Option<u32>,
    fee_amount: u32,
    dest_val: Option<&Value>,
    vault_val: &Value,
    rent_min_0: u64,
) -> Result<(), String> {
    let wd_units = withdrawal_amount.unwrap_or(0);
    let total_raw = u64::from(wd_units)
        .checked_add(u64::from(fee_amount))
        .and_then(|u| u.checked_mul(unit))
        .ok_or("custody amount overflow")?;
    if is_native {
        if vault_val.is_null() {
            return Err("native vault account missing".into());
        }
        let vault_lamports = vault_val["lamports"].as_u64().unwrap_or(0);
        if vault_lamports < total_raw.saturating_add(rent_min_0) {
            return Err("insufficient native vault funds".into());
        }
        if let Some(d_amt) = withdrawal_amount {
            let wd_raw = u64::from(d_amt)
                .checked_mul(unit)
                .ok_or("withdrawal amount overflow")?;
            let dv = dest_val.ok_or("missing native destination state")?;
            let existing = if dv.is_null() {
                0u64
            } else {
                let owner_ok = dv["owner"].as_str() == Some(&Pubkey::default().to_string());
                let exec = dv["executable"].as_bool().unwrap_or(false);
                let data_len = dv["data"][0]
                    .as_str()
                    .and_then(|s| STANDARD.decode(s).ok())
                    .map(|b| b.len())
                    .unwrap_or(usize::MAX);
                if !owner_ok || exec || data_len != 0 {
                    return Err("native withdrawal destination is not a plain system account".into());
                }
                dv["lamports"].as_u64().unwrap_or(0)
            };
            if existing.saturating_add(wd_raw) < rent_min_0 {
                return Err("native withdrawal destination would remain below rent-exempt minimum".into());
            }
        }
    } else {
        if vault_val.is_null()
            || vault_val["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
        {
            return Err("SPL vault token account missing or wrong owner".into());
        }
        let v_raw = vault_val["data"][0]
            .as_str()
            .and_then(|s| STANDARD.decode(s).ok())
            .filter(|b| b.len() == 165)
            .ok_or("SPL vault token account layout invalid")?;
        let v_amount = u64::from_le_bytes(v_raw[64..72].try_into().unwrap());
        if v_amount < total_raw {
            return Err("insufficient SPL vault token balance".into());
        }
        if withdrawal_amount.is_some() {
            let dv = dest_val.ok_or("missing SPL destination state")?;
            if dv.is_null()
                || dv["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
            {
                return Err("SPL withdrawal destination missing or wrong owner".into());
            }
            let d_raw = dv["data"][0]
                .as_str()
                .and_then(|s| STANDARD.decode(s).ok())
                .filter(|b| b.len() == 165)
                .ok_or("SPL withdrawal destination layout invalid")?;
            let d_mint = &d_raw[0..32];
            let d_state = d_raw[108];
            let d_is_native = u32::from_le_bytes(d_raw[109..113].try_into().unwrap());
            if d_mint != expected_mint.as_ref() || d_state != 1 || d_is_native != 0 {
                return Err("SPL withdrawal destination mint, state, or native flag invalid".into());
            }
        }
    }
    Ok(())
}

/// Pre-funding on-chain validation and host proof verification (`D4` + `W3`):
/// verifies B1 marker absent, live lane matches `afterstate.next_pair_index - 1`,
/// checkpoint matches `anchor_root`, canonical page and vault bump hints match PDAs,
/// withdrawal destination and vault funds satisfy Pool custody checks, and
/// `f5w24_one_tx::verify_unobserved` accepts the proof against the live snapshot.
fn preflight_submission(
    cfg: &Config,
    sub: &ParsedSubmission,
) -> Result<PreflightContext, PreflightError> {
    let is_native = cfg.mint == NATIVE_SOL_ASSET_MINT;
    let master = pool_v1_pair_forest_master_address(&cfg.pool, &cfg.mint).0;
    let ckpt_pk =
        pool_v1_pair_forest_checkpoint_address(&cfg.pool, &master, sub.request.checkpoint_sequence)
            .0;
    let lane_pk = pool_v1_pair_forest_lane_address(&cfg.pool, &master, sub.request.output_lane)
        .map_err(|e| PreflightError::BadState(format!("lane pda: {e:?}")))?
        .0;
    let (marker_pk, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&cfg.pool, &master, &sub.nullifier_bytes)
            .map_err(|e| PreflightError::BadState(format!("marker pda: {e:?}")))?;

    let (withdrawal_amount, fee_amount, dest_pk) = match sub.request.payment {
        PaymentPublic24::PrivateTransfer(t) => (None, t.fee_amount, None),
        PaymentPublic24::Withdrawal(w) => (
            Some(w.amount),
            w.fee_amount,
            Some(Pubkey::new_from_array(w.destination_token_account)),
        ),
    };
    let withdrawal = withdrawal_amount.is_some();

    let (vault_pk, vault_auth_pk, vault_auth_bump, vault_bump) = if is_native {
        let (vpk, vb) = pool_v1_native_vault_address(&cfg.pool, &master);
        (vpk, Pubkey::default(), 0u8, vb)
    } else {
        let (apk, ab) = pool_v1_vault_authority_address(&cfg.pool, &master);
        let (vpk, vb) = pool_v1_vault_token_account_address(&cfg.pool, &master);
        (vpk, apk, ab, vb)
    };

    // Build batch RPC account list: [marker, lane, ckpt, funding_pk, (vault), (dest)].
    let funding_pk = pk_of(&cfg.funding);
    let mut query_keys = vec![
        marker_pk.to_string(),
        lane_pk.to_string(),
        ckpt_pk.to_string(),
        funding_pk.to_string(),
    ];
    let funding_idx = 3usize;
    let vault_idx = if withdrawal || fee_amount > 0 {
        let i = query_keys.len();
        query_keys.push(vault_pk.to_string());
        Some(i)
    } else {
        None
    };
    let dest_idx = if let Some(d) = dest_pk {
        let i = query_keys.len();
        query_keys.push(d.to_string());
        Some(i)
    } else {
        None
    };

    let multi = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([query_keys, {"encoding":"base64","commitment":"confirmed"}]),
    )
    .map_err(PreflightError::BadState)?;
    let vals = multi["value"]
        .as_array()
        .filter(|a| a.len() == query_keys.len())
        .ok_or_else(|| PreflightError::BadState("getMultipleAccounts bad response".into()))?;
    let funding_lamports = if vals[funding_idx].is_null() {
        0
    } else {
        vals[funding_idx]["lamports"].as_u64().unwrap_or(0)
    };

    // 1. Nullifier marker must NOT already be consumed on chain.
    if !vals[0].is_null() {
        let owner_is_pool = vals[0]["owner"].as_str() == Some(&cfg.pool.to_string());
        let data = vals[0]["data"][0]
            .as_str()
            .and_then(|b64| STANDARD.decode(b64).ok())
            .unwrap_or_default();
        if owner_is_pool
            && data.len() >= NULLIFIER_MARKER_24_BYTES
            && data.starts_with(NULLIFIER_MARKER_24_MAGIC)
        {
            return Err(PreflightError::AlreadySpent(
                "nullifier marker already exists on chain".into(),
            ));
        }
    }

    // 2. Live output lane sequence must match `afterstate.next_pair_index - 1`.
    if vals[1].is_null() || vals[1]["owner"].as_str() != Some(&cfg.pool.to_string()) {
        return Err(PreflightError::BadState(
            "output lane account missing".into(),
        ));
    }
    let lane_raw = vals[1]["data"][0]
        .as_str()
        .ok_or_else(|| PreflightError::BadState("lane data missing".into()))
        .and_then(|s| STANDARD.decode(s).map_err(|e| PreflightError::BadState(format!("{e}"))))?;
    let lane_state = PairForestLaneState24::decode(&lane_raw)
        .map_err(|_| PreflightError::BadState("lane decode failed".into()))?;
    if lane_state.master != master.to_bytes() || lane_state.lane_id != sub.request.output_lane {
        return Err(PreflightError::BadState("lane master/id mismatch".into()));
    }
    let expected_live_seq = sub
        .afterstate
        .next_pair_index
        .checked_sub(1)
        .ok_or_else(|| PreflightError::BadState("afterstate index 0".into()))?;
    if lane_state.tree.next_leaf_index != expected_live_seq {
        return Err(PreflightError::StaleLane(format!(
            "stale output lane {}: live_seq={} != expected={}",
            sub.request.output_lane, lane_state.tree.next_leaf_index, expected_live_seq
        )));
    }

    // 3. Checkpoint account must exist and match `anchor_root`.
    if vals[2].is_null() || vals[2]["owner"].as_str() != Some(&cfg.pool.to_string()) {
        return Err(PreflightError::StaleLane(
            "checkpoint account missing".into(),
        ));
    }
    let ckpt_raw = vals[2]["data"][0]
        .as_str()
        .ok_or_else(|| PreflightError::BadState("checkpoint data missing".into()))
        .and_then(|s| STANDARD.decode(s).map_err(|e| PreflightError::BadState(format!("{e}"))))?;
    let ckpt = PairForestCheckpoint24::decode(&ckpt_raw)
        .map_err(|_| PreflightError::BadState("checkpoint decode failed".into()))?;
    let anchor_root = match sub.request.payment {
        PaymentPublic24::PrivateTransfer(t) => t.anchor_root,
        PaymentPublic24::Withdrawal(w) => w.anchor_root,
    };
    if ckpt.sequence != sub.request.checkpoint_sequence || ckpt.global_root != anchor_root {
        return Err(PreflightError::StaleLane(
            "checkpoint root or sequence mismatch".into(),
        ));
    }

    // 4. Root history pages and bump hints must match live lane sequence.
    let cur_page_num = lane_state.tree.next_leaf_index / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = (lane_state.tree.next_leaf_index + 1) / (ROOT_PAGE_24_CAPACITY as u64);
    let (cur_page_pk, cur_page_bump) =
        pool_v1_root_page_address(&cfg.pool, &lane_pk, cur_page_num);
    let (next_page_pk, next_page_bump) =
        pool_v1_root_page_address(&cfg.pool, &lane_pk, next_page_num);
    let is_rollover = next_page_num != cur_page_num;
    let expected_next_bump = if is_rollover { next_page_bump } else { 0 };
    if sub.hints[0] != cur_page_bump || sub.hints[1] != expected_next_bump {
        return Err(PreflightError::StaleLane(
            "page bump hints do not match live lane".into(),
        ));
    }

    // 5. W3: Validate canonical vault bump hints and reject forbidden withdrawal destinations.
    let mut forbidden = vec![
        master,
        ckpt_pk,
        lane_pk,
        cur_page_pk,
        next_page_pk,
        marker_pk,
        vault_pk,
        cfg.pool,
        cfg.registry,
        cfg.verifier,
        cfg.upload,
    ];
    if !is_native {
        forbidden.push(vault_auth_pk);
    }
    if fee_amount > 0 {
        forbidden.push(cfg.payout_account);
    }
    check_vault_hints_and_dest_aliases(
        is_native,
        withdrawal,
        fee_amount,
        sub.hints,
        vault_auth_bump,
        vault_bump,
        dest_pk,
        &forbidden,
    )
    .map_err(PreflightError::BadState)?;

    // 6. W3: Validate withdrawal destination account layout/rent and vault balance before funding.
    if let Some(vi) = vault_idx {
        let rent_min_0 = if is_native {
            cached_rent_min(&cfg.rpc_url, 0).map_err(PreflightError::BadState)?
        } else {
            0
        };
        let dv = dest_idx.map(|di| &vals[di]);
        check_custody_accounts_state(
            is_native,
            cfg.mint,
            cfg.unit,
            withdrawal_amount,
            fee_amount,
            dv,
            &vals[vi],
            rent_min_0,
        )
        .map_err(PreflightError::BadState)?;
    }

    // 7. W3: Host-verify the STARK proof against the live snapshot BEFORE spending a single lamport.
    let live_snapshot = PairLiveSnapshot24 {
        pool: master.to_bytes(),
        deployment_domain: cfg.domain,
        sequence: lane_state.tree.next_leaf_index,
        next_pair_index: lane_state.tree.next_leaf_index,
        current_root: lane_state.tree.root,
        frontier: lane_state.tree.frontier,
    };
    let stmt = PairForestTerminalStatement24 {
        payment: sub.request.payment,
        transition: PairLatePublicStatement24 {
            live_snapshot,
            candidate_afterstate: sub.afterstate,
            output_lane: sub.request.output_lane,
            checkpoint_sequence: sub.request.checkpoint_sequence,
        },
    };
    verify_unobserved(&stmt, &sub.proof, Sha256Digest32)
        .map_err(|e| PreflightError::BadState(format!("host proof verification failed: {e:?}")))?;

    let blob_len = (TREE_STATE_24_BYTES + PROOF_BYTES) as u64;
    let proof_rent = cached_rent_min(&cfg.rpc_url, blob_len).map_err(PreflightError::BadState)?;
    let vcheck_rent = cached_rent_min(&cfg.rpc_url, 1768).map_err(PreflightError::BadState)?;
    let marker_rent = cached_rent_min(&cfg.rpc_url, 48).map_err(PreflightError::BadState)?;
    let page_rent = if is_rollover {
        cached_rent_min(&cfg.rpc_url, 5184).map_err(PreflightError::BadState)?
    } else {
        0
    };
    let need_lamports = proof_rent + vcheck_rent + marker_rent + page_rent + 2_000_000;

    Ok(PreflightContext {
        master,
        ckpt_pk,
        lane_pk,
        cur_page_pk,
        next_page_pk,
        is_rollover,
        marker_pk,
        need_lamports,
        proof_rent,
        vcheck_rent,
        funding_lamports,
    })
}

// ============================================================================
// Staging Upload, Atomic Settlement, Stage-4 Cleanup & Startup Sweep (D4 / W2)
// ============================================================================

fn upload_write_ix(
    upload: Pubkey,
    target: Pubkey,
    base: Pubkey,
    seed: &str,
    offset: u32,
    chunk: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len() + 4 + chunk.len());
    data.push(1u8); // WRITE_TAG
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    Instruction {
        program_id: upload,
        accounts: vec![rw(target), signer(base, false)],
        data,
    }
}

#[derive(Clone, Copy, Debug)]
struct ParallelUploadOptions {
    max_concurrency: usize,
    max_rounds: usize,
    confirm_timeout: Duration,
    poll_interval: Duration,
    retry_backoff: Duration,
    readback_retries: usize,
    readback_retry_delay: Duration,
}

impl Default for ParallelUploadOptions {
    fn default() -> Self {
        Self {
            max_concurrency: UPLOAD_MAX_CONCURRENCY,
            max_rounds: UPLOAD_MAX_ROUNDS,
            confirm_timeout: UPLOAD_ROUND_CONFIRM_TIMEOUT,
            poll_interval: UPLOAD_POLL_INTERVAL,
            retry_backoff: UPLOAD_RETRY_BACKOFF,
            readback_retries: UPLOAD_READBACK_RETRIES,
            readback_retry_delay: UPLOAD_READBACK_RETRY_DELAY,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ChunkReceipt {
    chunk_idx: usize,
    offset: u32,
    len: usize,
    sig: String,
    attempt: usize,
}

struct PreparedChunk {
    idx: usize,
    offset: u32,
    len: usize,
    expected_sig: String,
    encoded: String,
}

trait UploadRpc: Sync {
    fn get_blockhash(&self) -> Result<[u8; 32], String>;
    fn get_blockhash_for_round(&self, _round: usize) -> Result<[u8; 32], String> {
        self.get_blockhash()
    }
    fn send_tx(&self, encoded_b64: &str) -> Result<String, String>;
    fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String>;
    fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String>;
}

struct EndpointUploadRpc<'a> {
    endpoint: &'a str,
}

impl UploadRpc for EndpointUploadRpc<'_> {
    fn get_blockhash(&self) -> Result<[u8; 32], String> {
        get_blockhash_cached(self.endpoint, true)
    }

    fn get_blockhash_for_round(&self, round: usize) -> Result<[u8; 32], String> {
        // Reuse cached blockhash on round 1; always fetch fresh on retry rounds.
        get_blockhash_cached(self.endpoint, round > 1)
    }

    fn send_tx(&self, encoded_b64: &str) -> Result<String, String> {
        rpc_call(
            self.endpoint,
            "sendTransaction",
            json!([encoded_b64, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
        )?
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| "sendTransaction returned non-string signature".to_string())
    }

    fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String> {
        let st = rpc_call(
            self.endpoint,
            "getSignatureStatuses",
            json!([sigs, {"searchTransactionHistory": true}]),
        )?;
        let rows = st["value"]
            .as_array()
            .ok_or_else(|| "getSignatureStatuses missing value array".to_string())?;
        if rows.len() != sigs.len() {
            return Err(format!(
                "getSignatureStatuses length mismatch: got {} for {} signatures",
                rows.len(),
                sigs.len()
            ));
        }
        Ok(rows.clone())
    }

    fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String> {
        rpc_call(
            self.endpoint,
            "getAccountInfo",
            json!([pk.to_string(), {"encoding":"base64","commitment":"confirmed"}]),
        )
    }
}

fn record_confirmed_chunks(board: &Board, job_id: &str, batch: &[ChunkReceipt]) {
    if batch.is_empty() {
        return;
    }
    board.update(job_id, |p| {
        for r in batch {
            p.txs.push(json!({
                "stage": "upload",
                "sig": r.sig,
                "state": "confirmed",
                "cu": Value::Null,
                "chunk": r.chunk_idx,
                "offset": r.offset,
                "attempt": r.attempt,
            }));
        }
    });
}

fn verify_staged_account(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    expected_blob: &[u8],
    opts: ParallelUploadOptions,
) -> Result<(), String> {
    let expected_owner = upload_prog.to_string();
    let mut last_err = String::new();
    for attempt in 0..=opts.readback_retries {
        match rpc.get_account_info(&proof_pk) {
            Ok(resp) => {
                let val = &resp["value"];
                if val.is_null() {
                    last_err = format!("staging read-back failed: account {proof_pk} missing");
                } else if val["owner"].as_str() != Some(expected_owner.as_str()) {
                    last_err = format!(
                        "staging read-back failed: account {proof_pk} owner {:?} != {expected_owner}",
                        val["owner"].as_str()
                    );
                } else if let Some(b64) = val["data"][0].as_str() {
                    match STANDARD.decode(b64) {
                        Ok(actual) => {
                            if actual.len() == expected_blob.len() && actual == expected_blob {
                                return Ok(());
                            }
                            let diff_off = actual
                                .iter()
                                .zip(expected_blob.iter())
                                .position(|(a, b)| a != b)
                                .unwrap_or_else(|| actual.len().min(expected_blob.len()));
                            let exp_sha = hex_encode(&Sha256::digest(expected_blob));
                            let act_sha = hex_encode(&Sha256::digest(&actual));
                            last_err = format!(
                                "staging read-back mismatch at offset {diff_off} (len {} vs {}, actual_sha256={}, expected_sha256={})",
                                actual.len(),
                                expected_blob.len(),
                                &act_sha[..16],
                                &exp_sha[..16]
                            );
                        }
                        Err(e) => {
                            last_err = format!("staging read-back base64 decode failed: {e}");
                        }
                    }
                } else {
                    last_err = "staging read-back missing base64 data field".into();
                }
            }
            Err(e) => {
                last_err = format!("staging read-back RPC failed: {e}");
            }
        }
        if attempt < opts.readback_retries {
            thread::sleep(opts.readback_retry_delay);
        }
    }
    Err(last_err)
}

/// Stage `blob` into `proof_pk` in parallel:
/// 1. Build and sign all pending upload write transactions against ONE recent blockhash.
/// 2. Send all pending transactions concurrently (bounded by `opts.max_concurrency`).
/// 3. Batch-poll `getSignatureStatuses` until all sent transactions confirm or the round times out;
///    invoke `on_confirm` for each newly confirmed chunk so durable progress entries stay exact
///    under out-of-order confirmation.
/// 4. Resend ONLY failed or unconfirmed chunks against a fresh blockhash, up to `opts.max_rounds`.
/// 5. Read back `proof_pk` via `getAccountInfo` and require byte-for-byte equality with `blob`
///    before returning `Ok`.
#[allow(clippy::too_many_arguments)]
fn stage_proof_parallel<F>(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    base_kp: &SigningKey,
    seed_str: &str,
    blob: &[u8],
    opts: ParallelUploadOptions,
    mut on_confirm: F,
) -> Result<Vec<ChunkReceipt>, String>
where
    F: FnMut(&[ChunkReceipt]),
{
    if blob.is_empty() {
        return Err("empty upload blob".into());
    }
    let base_pk = pk_of(base_kp);
    let chunks: Vec<(u32, &[u8])> = blob
        .chunks(UPLOAD_WRITE_CHUNK)
        .enumerate()
        .map(|(i, c)| ((i * UPLOAD_WRITE_CHUNK) as u32, c))
        .collect();
    let total = chunks.len();
    let max_rounds = opts.max_rounds.max(1);
    let mut confirmed: Vec<Option<ChunkReceipt>> = vec![None; total];
    let mut last_err = String::new();

    for round in 1..=max_rounds {
        let pending_indices: Vec<usize> = (0..total).filter(|&i| confirmed[i].is_none()).collect();
        if pending_indices.is_empty() {
            break;
        }
        let bh = match rpc.get_blockhash_for_round(round) {
            Ok(bh) => bh,
            Err(e) => {
                last_err = format!("round {round} blockhash failed: {e}");
                if round < max_rounds {
                    thread::sleep(opts.retry_backoff);
                }
                continue;
            }
        };

        let mut prepared = Vec::with_capacity(pending_indices.len());
        for &idx in &pending_indices {
            let (offset, chunk) = chunks[idx];
            let wix = upload_write_ix(upload_prog, proof_pk, base_pk, seed_str, offset, chunk);
            let msg = aspis_wallet::transaction_v1::message(&[wix], base_pk, bh)
                .map_err(|e| format!("v1 message chunk {idx}: {e:?}"))?;
            let raw_msg = msg.serialize();
            let sig_bytes = base_kp.sign(&raw_msg).to_bytes();
            let expected_sig = encode_base58(&sig_bytes);
            let wire = aspis_wallet::transaction_v1::wire(msg, vec![sig_bytes])
                .map_err(|e| format!("v1 wire chunk {idx}: {e:?}"))?;
            let encoded = STANDARD.encode(&wire);
            prepared.push(PreparedChunk {
                idx,
                offset,
                len: chunk.len(),
                expected_sig,
                encoded,
            });
        }

        let workers = opts.max_concurrency.max(1).min(prepared.len());
        let cursor = AtomicUsize::new(0);
        let send_results: Vec<Mutex<Option<Result<(), String>>>> = (0..prepared.len())
            .map(|_| Mutex::new(None))
            .collect();
        let prepared_ref = &prepared;
        let send_results_ref = &send_results;
        let cursor_ref = &cursor;

        thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(move || loop {
                    let pos = cursor_ref.fetch_add(1, Ordering::Relaxed);
                    if pos >= prepared_ref.len() {
                        break;
                    }
                    let item = &prepared_ref[pos];
                    let res = match rpc.send_tx(&item.encoded) {
                        Ok(returned) if returned == item.expected_sig => Ok(()),
                        Ok(returned) => Err(format!(
                            "chunk {} broadcast signature mismatch: {} != {}",
                            item.idx, returned, item.expected_sig
                        )),
                        Err(e) => Err(format!("chunk {} sendTransaction failed: {e}", item.idx)),
                    };
                    if let Ok(mut slot) = send_results_ref[pos].lock() {
                        *slot = Some(res);
                    }
                });
            }
        });

        let mut in_flight = Vec::with_capacity(prepared.len());
        for (item, slot) in prepared.into_iter().zip(send_results.into_iter()) {
            match slot.into_inner().ok().flatten() {
                Some(Ok(())) => in_flight.push(item),
                Some(Err(e)) => last_err = format!("round {round} {e}"),
                None => last_err = format!("round {round} chunk {} send worker aborted", item.idx),
            }
        }

        let round_deadline = Instant::now() + opts.confirm_timeout;
        while !in_flight.is_empty() {
            let sigs: Vec<String> = in_flight.iter().map(|c| c.expected_sig.clone()).collect();
            match rpc.get_signature_statuses(&sigs) {
                Ok(rows) => {
                    let mut newly_confirmed = Vec::new();
                    let mut still_pending = Vec::with_capacity(in_flight.len());
                    for (item, row) in in_flight.into_iter().zip(rows.into_iter()) {
                        if !row.is_null() {
                            if !row["err"].is_null() {
                                last_err = format!(
                                    "round {round} chunk {} tx {} failed: {}",
                                    item.idx, item.expected_sig, row["err"]
                                );
                                continue;
                            }
                            let cs = row["confirmationStatus"].as_str().unwrap_or("");
                            if cs == "confirmed" || cs == "finalized" {
                                let receipt = ChunkReceipt {
                                    chunk_idx: item.idx,
                                    offset: item.offset,
                                    len: item.len,
                                    sig: item.expected_sig,
                                    attempt: round,
                                };
                                if confirmed[item.idx].is_none() {
                                    confirmed[item.idx] = Some(receipt.clone());
                                    newly_confirmed.push(receipt);
                                }
                                continue;
                            }
                        }
                        still_pending.push(item);
                    }
                    if !newly_confirmed.is_empty() {
                        on_confirm(&newly_confirmed);
                    }
                    in_flight = still_pending;
                }
                Err(e) => {
                    last_err = format!("round {round} getSignatureStatuses failed: {e}");
                }
            }
            if in_flight.is_empty() {
                break;
            }
            if Instant::now() >= round_deadline {
                let missing_idxs: Vec<usize> = in_flight.iter().map(|c| c.idx).collect();
                last_err = format!(
                    "round {round} timed out waiting for {} chunk(s): {:?}",
                    missing_idxs.len(),
                    missing_idxs
                );
                break;
            }
            thread::sleep(opts.poll_interval);
        }

        if confirmed.iter().all(Option::is_some) {
            break;
        }
        if round < max_rounds {
            thread::sleep(opts.retry_backoff);
        }
    }

    let missing = confirmed.iter().filter(|c| c.is_none()).count();
    if missing > 0 {
        return Err(format!(
            "parallel upload failed after {max_rounds} rounds: {missing}/{total} chunks unconfirmed ({last_err})"
        ));
    }

    verify_staged_account(rpc, upload_prog, proof_pk, blob, opts)?;
    Ok(confirmed.into_iter().map(|c| c.unwrap()).collect())
}

fn upload_close_ix(upload: Pubkey, target: Pubkey, base: Pubkey, seed: &str) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len());
    data.push(2u8); // CLOSE_TAG
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    Instruction {
        program_id: upload,
        accounts: vec![rw(target), signer(base, true)],
        data,
    }
}

fn verifier_close_checkpoint_ix(
    verifier: Pubkey,
    vcheck: Pubkey,
    base: Pubkey,
    seed: &str,
) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len());
    data.push(7u8);
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    Instruction {
        program_id: verifier,
        accounts: vec![rw(vcheck), signer(base, true)],
        data,
    }
}

/// Guaranteed Stage-4 account closure and lamport sweep back to `funding_pk`.
/// Deletes `base_recovery_file` only once both staging accounts are confirmed closed
/// and `base_pk` holds `<= 5000` lamports (`D4` + `W2`).
fn cleanup_staging(
    cfg: &Config,
    base_kp: &SigningKey,
    seed_str: &str,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
    upload_prog: Pubkey,
    verifier_prog: Pubkey,
    base_recovery_file: &Path,
) -> (Option<String>, u64, bool) {
    let base_pk = pk_of(base_kp);
    let funding_pk = pk_of(&cfg.funding);
    let mut close_ixs = Vec::new();
    let multi = match rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[proof_pk.to_string(), vcheck_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        Ok(m) => m,
        Err(_) => {
            // R2: Fail fast on RPC outage so startup/background sweep does not stall on 3 serial timeouts.
            return (None, 0, false);
        }
    };
    if let Some(vals) = multi["value"].as_array() {
        if vals.len() == 2 {
            if !vals[0].is_null()
                && vals[0]["owner"].as_str() == Some(&upload_prog.to_string())
            {
                close_ixs.push(upload_close_ix(upload_prog, proof_pk, base_pk, seed_str));
            }
            if !vals[1].is_null()
                && vals[1]["owner"].as_str() == Some(&verifier_prog.to_string())
            {
                close_ixs.push(verifier_close_checkpoint_ix(
                    verifier_prog,
                    vcheck_pk,
                    base_pk,
                    seed_str,
                ));
            }
        }
    }
    let mut close_sig = None;
    if !close_ixs.is_empty() {
        if let Ok((sig, _, _)) = send_v1_tx(&cfg.rpc_url, &close_ixs, &[base_kp], false) {
            close_sig = Some(sig);
        }
    }
    let mut swept = 0u64;
    if let Ok(bal_v) = rpc_call(
        &cfg.rpc_url,
        "getBalance",
        json!([base_pk.to_string(), {"commitment":"confirmed"}]),
    ) {
        let rem = bal_v["value"].as_u64().unwrap_or(0);
        if rem > 5000 {
            let amount = rem - 5000;
            #[allow(deprecated)]
            let sweep_ix =
                solana_program::system_instruction::transfer(&base_pk, &funding_pk, amount);
            if send_v1_tx(&cfg.rpc_url, &[sweep_ix], &[base_kp], false).is_ok() {
                swept = amount;
            }
        }
    }
    // Verify BOTH staging accounts are absent/closed AND base_pk is drained before removing recovery record.
    let mut staging_closed = false;
    let mut base_drained = false;
    if let Ok(check) = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[proof_pk.to_string(), vcheck_pk.to_string(), base_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        if let Some(vals) = check["value"].as_array() {
            if vals.len() == 3 {
                let proof_open = !vals[0].is_null()
                    && vals[0]["owner"].as_str() == Some(&upload_prog.to_string());
                let vcheck_open = !vals[1].is_null()
                    && vals[1]["owner"].as_str() == Some(&verifier_prog.to_string());
                let base_bal = if vals[2].is_null() {
                    0
                } else {
                    vals[2]["lamports"].as_u64().unwrap_or(u64::MAX)
                };
                staging_closed = !proof_open && !vcheck_open;
                base_drained = base_bal <= 5000;
            }
        }
    }
    let fully_cleaned = staging_closed && base_drained;
    if fully_cleaned {
        let _ = fs::remove_file(base_recovery_file);
    }
    (close_sig, swept, fully_cleaned)
}

/// Update a recovered job's persisted status without clobbering a Stage-3 finalised settlement (`R3`).
fn apply_sweep_status(p: &mut Progress, close_sig: Option<&str>, swept: u64, cleaned: bool) {
    let already_settled = p.outcome.as_deref() == Some("settled") || has_finalized_verify(&p.txs);
    if already_settled {
        p.outcome = Some("settled".into());
        if p.verify_cu.is_none() {
            p.verify_cu = finalized_verify_cu(&p.txs).flatten();
        }
        p.error = None;
        p.closed_on_failure = false;
    } else if close_sig.is_some() || swept > 0 || cleaned {
        p.closed_on_failure = true;
    }
    if swept > 0 {
        p.swept_lamports = Some(swept);
    }
}

/// Startup & background orphan sweep (`W2`/`R2`/`R3`): iterates every `*.base` recovery record in
/// `cfg.recovery_dir`, closes any open `proof_pk` / `vcheck_pk` staging accounts, and sweeps
/// residual lamports back to `funding_pk`. Returns the number of retained `.base` files that still
/// need a retry (excluding records belonging to actively in-flight jobs if any).
fn sweep_orphan_staging(
    cfg: &Config,
    board: &Board,
    limiter: &Limiter,
    prepared: Option<&Arc<PreparedSessionStore>>,
) -> usize {
    let entries = match fs::read_dir(&cfg.recovery_dir) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("relayer_v2 orphan sweep: read_dir failed: {e}");
            return 0;
        }
    };
    let funding_pk = pk_of(&cfg.funding);
    let mut retained = 0usize;
    for ent in entries.flatten() {
        let path = ent.path();
        if path.extension().and_then(|s| s.to_str()) != Some("base") {
            continue;
        }
        let raw = match fs::read(&path) {
            Ok(b) => b,
            Err(e) => {
                if e.kind() != std::io::ErrorKind::NotFound {
                    eprintln!("relayer_v2 orphan sweep: failed to read {:?}: {e}", path);
                    retained += 1;
                }
                continue;
            }
        };
        if raw.len() == 32 {
            // Legacy raw 32-byte base_seed file lacking seed_str: sweep base_pk if possible and warn.
            let seed: [u8; 32] = raw.try_into().unwrap();
            let base_kp = SigningKey::from_bytes(&seed);
            let base_pk = pk_of(&base_kp);
            eprintln!(
                "relayer_v2 orphan sweep: legacy 32-byte recovery record for {base_pk} lacks seed_str"
            );
            if let Ok(bal_v) = rpc_call(
                &cfg.rpc_url,
                "getBalance",
                json!([base_pk.to_string(), {"commitment":"confirmed"}]),
            ) {
                let rem = bal_v["value"].as_u64().unwrap_or(0);
                if rem > 5000 {
                    #[allow(deprecated)]
                    let sweep_ix = solana_program::system_instruction::transfer(
                        &base_pk,
                        &funding_pk,
                        rem - 5000,
                    );
                    let _ = send_v1_tx(&cfg.rpc_url, &[sweep_ix], &[&base_kp], false);
                }
            }
            retained += 1;
            continue;
        }
        let rec = match RecoveryRecord::decode_json(&raw) {
            Ok(r) => r,
            Err(e) => {
                eprintln!(
                    "relayer_v2 orphan sweep: invalid recovery record {:?}: {e}",
                    path
                );
                retained += 1;
                continue;
            }
        };
        // Never race a currently active in-flight job or live prepared session owned by this process.
        if let Some(ps) = prepared {
            if ps.contains_base_pk(&rec.base_pk) {
                continue;
            }
        }
        if let Some(ref jid) = rec.job_id {
            if limiter
                .flights
                .lock()
                .map(|fs| fs.iter().any(|f| f.id == *jid))
                .unwrap_or(true)
            {
                continue;
            }
        }
        let base_kp = SigningKey::from_bytes(&rec.base_seed);
        let (close_sig, swept, cleaned) = cleanup_staging(
            cfg,
            &base_kp,
            &rec.seed_str,
            rec.proof_pk,
            rec.vcheck_pk,
            rec.upload,
            rec.verifier,
            &path,
        );
        eprintln!(
            "relayer_v2 orphan sweep: base={} close_sig={:?} swept={} cleaned={}",
            rec.base_pk, close_sig, swept, cleaned
        );
        if !cleaned {
            retained += 1;
        }
        if let Some(ref jid) = rec.job_id {
            board.update(jid, |p| {
                apply_sweep_status(p, close_sig.as_deref(), swept, cleaned);
            });
        }
    }
    retained
}

/// Periodic background orphan reconciliation loop (`R2`, matching V1 `reconcile_loop`).
/// Retries retained `.base` files on bounded exponential backoff (1 s .. 30 s) so staging
/// rent left stranded by an RPC outage at boot is recovered automatically once RPC returns.
fn orphan_sweep_loop(
    cfg: Config,
    board: Board,
    limiter: Arc<Limiter>,
    retained_orphans: Arc<AtomicUsize>,
    prepared: Arc<PreparedSessionStore>,
) {
    let mut backoff = Duration::from_secs(1);
    let max_backoff = Duration::from_secs(30);
    loop {
        thread::sleep(backoff);
        let prev = retained_orphans.load(Ordering::Acquire);
        let now = sweep_orphan_staging(&cfg, &board, &limiter, Some(&prepared));
        retained_orphans.store(now, Ordering::Release);
        if now == 0 {
            backoff = Duration::from_secs(2);
        } else if now < prev {
            backoff = Duration::from_secs(1);
        } else {
            eprintln!("relayer_v2 orphan sweep: {now} retained .base record(s) awaiting retry");
            backoff = (backoff * 2).min(max_backoff);
        }
    }
}

/// Classify a Stage-3 failure accurately using both the RPC error string and live on-chain
/// lane/marker state (Defect D4: stale lane -> `"reprove"`, spent marker -> `"already_spent"`).
fn classify_stage3_failure(
    cfg: &Config,
    pf: &PreflightContext,
    sub: &ParsedSubmission,
    err: &str,
) -> &'static str {
    if err.contains("StateHistoryMismatch") || err.contains(ERR_STATE_HISTORY_MISMATCH) {
        return "reprove";
    }
    if err.contains("NullifierAlreadyConsumed") || err.contains(ERR_NULLIFIER_ALREADY_CONSUMED) {
        return "already_spent";
    }
    if let Ok(multi) = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[pf.marker_pk.to_string(), pf.lane_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        if let Some(vals) = multi["value"].as_array() {
            if vals.len() == 2 {
                if !vals[0].is_null() && vals[0]["owner"].as_str() == Some(&cfg.pool.to_string()) {
                    return "already_spent";
                }
                if let Some(raw_b64) = vals[1]["data"][0].as_str() {
                    if let Ok(raw) = STANDARD.decode(raw_b64) {
                        if let Ok(lane) = PairForestLaneState24::decode(&raw) {
                            if lane.tree.next_leaf_index + 1 != sub.afterstate.next_pair_index {
                                return "reprove";
                            }
                        }
                    }
                }
            }
        }
    }
    "unknown"
}

fn process_payment(
    cfg: Config,
    board: Board,
    limiter: Arc<Limiter>,
    id: String,
    sub: ParsedSubmission,
    pf: PreflightContext,
    prepared_sess: Option<PreparedLease>,
) {
    let set_plan = |stage: &str, n: usize| {
        board.update(&id, |p| p.plan.push((stage.to_string(), n)));
    };
    let note_tx = |stage: &str, sig: &str, state: &str, cu: Option<u64>| {
        board.update(&id, |p| {
            p.txs
                .push(json!({"stage": stage, "sig": sig, "state": state, "cu": cu}));
        });
    };

    let funding_pk = pk_of(&cfg.funding);
    let is_native = cfg.mint == NATIVE_SOL_ASSET_MINT;
    let (reg_pk, entry_pk) = if cfg.use_registry_v1 {
        (
            aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0,
            aspis_pool::registry::pool_v1_verifier_entry_address(
                &cfg.registry,
                &pf.master,
                &sub.request.verifier_profile,
                &sub.request.verifier_release,
            )
            .0,
        )
    } else {
        (
            aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0,
            aspis_pool::registry::pool_v1_verifier_entry_v2_address(
                &cfg.registry,
                &pf.master,
                &sub.request.verifier_profile,
                &sub.request.verifier_release,
            )
            .0,
        )
    };

    // If the client called `POST /prepare` before proving, try to reuse the already-funded
    // staging session (Stage 1 overlapped with proving). Keep `_prepared_lease` alive across
    // Stages 1-4 so `sweep_orphan_staging` can never touch this `base_pk` while in flight.
    let mut reused_open_sig: Option<String> = None;
    let mut _prepared_lease: Option<PreparedLease> = None;
    let (base_seed, base_kp, base_pk, seed_str, proof_pk, vcheck_pk, base_recovery_file) =
        if let Some(lease) = prepared_sess {
            match lease.wait_stage1(Duration::from_secs(30)) {
                Ok(open_sig) => {
                    reused_open_sig = Some(open_sig);
                    let rec = RecoveryRecord {
                        base_pk: lease.base_pk,
                        base_seed: lease.base_seed,
                        seed_str: lease.seed_str.clone(),
                        proof_pk: lease.proof_pk,
                        vcheck_pk: lease.vcheck_pk,
                        upload: cfg.upload,
                        verifier: cfg.verifier,
                        job_id: Some(id.clone()),
                    };
                    let _ = durable_write(&lease.recovery_file, &rec.encode_json());
                    let kp = SigningKey::from_bytes(&lease.base_seed);
                    let tuple = (
                        lease.base_seed,
                        kp,
                        lease.base_pk,
                        lease.seed_str.clone(),
                        lease.proof_pk,
                        lease.vcheck_pk,
                        lease.recovery_file.clone(),
                    );
                    _prepared_lease = Some(lease);
                    tuple
                }
                Err(e) => {
                    eprintln!("relayer_v2 prepared session {} Stage 1 failed ({e}); falling back inline", lease.session_id);
                    let cfg_c = cfg.clone();
                    thread::spawn(move || {
                        let _ = cleanup_prepared_session(&cfg_c, &lease);
                    });
                    let mut bs = [0u8; 32];
                    getrandom::fill(&mut bs).unwrap();
                    let kp = SigningKey::from_bytes(&bs);
                    let bpk = pk_of(&kp);
                    let mut sr = [0u8; 16];
                    getrandom::fill(&mut sr).unwrap();
                    let ss = hex_encode(&sr);
                    let ppk = Pubkey::create_with_seed(&bpk, &ss, &cfg.upload).unwrap();
                    let vpk = Pubkey::create_with_seed(&bpk, &ss, &cfg.verifier).unwrap();
                    let rf = cfg.recovery_dir.join(format!("{bpk}.base"));
                    (bs, kp, bpk, ss, ppk, vpk, rf)
                }
            }
        } else {
            let mut bs = [0u8; 32];
            getrandom::fill(&mut bs).unwrap();
            let kp = SigningKey::from_bytes(&bs);
            let bpk = pk_of(&kp);
            let mut sr = [0u8; 16];
            getrandom::fill(&mut sr).unwrap();
            let ss = hex_encode(&sr);
            let ppk = Pubkey::create_with_seed(&bpk, &ss, &cfg.upload).unwrap();
            let vpk = Pubkey::create_with_seed(&bpk, &ss, &cfg.verifier).unwrap();
            let rf = cfg.recovery_dir.join(format!("{bpk}.base"));
            (bs, kp, bpk, ss, ppk, vpk, rf)
        };

    if reused_open_sig.is_none() {
        // W2: Durably persist complete recovery record (including seed_str, proof_pk, vcheck_pk,
        // upload, verifier, job_id) with mode 0o600 + file/dir fsync BEFORE Stage 1 funding.
        let rec = RecoveryRecord {
            base_pk,
            base_seed,
            seed_str: seed_str.clone(),
            proof_pk,
            vcheck_pk,
            upload: cfg.upload,
            verifier: cfg.verifier,
            job_id: Some(id.clone()),
        };
        if let Err(e) = durable_write(&base_recovery_file, &rec.encode_json()) {
            board.update(&id, |p| {
                p.outcome = Some("unknown".into());
                p.error = Some(format!("base recovery retention failed: {e}"));
            });
            limiter.release_flight(&id);
            return;
        }
    }
    limiter.set_flight_accounts(&id, [base_pk, proof_pk, vcheck_pk]);

    let mut funded = reused_open_sig.is_some();
    let mut stage3_entered = false;
    let stage1_to_3 = (|| -> Result<(u64, String), String> {
        let mut blob = Vec::with_capacity(TREE_STATE_24_BYTES + PROOF_BYTES);
        blob.extend_from_slice(&sub.afterstate_bytes);
        blob.extend_from_slice(&sub.proof);

        let stage_started = Instant::now();
        // Stage 1: fund base + create proof_acct (66,220 B) + create vcheck (1,768 B)
        set_plan("fund", 1);
        if let Some(open_sig) = reused_open_sig {
            note_tx("fund", &open_sig, "confirmed", None);
        } else {
            #[allow(deprecated)]
            let open_ixs = vec![
                solana_program::system_instruction::transfer(&funding_pk, &base_pk, pf.need_lamports),
                solana_program::system_instruction::create_account_with_seed(
                    &base_pk,
                    &proof_pk,
                    &base_pk,
                    &seed_str,
                    pf.proof_rent,
                    blob.len() as u64,
                    &cfg.upload,
                ),
                solana_program::system_instruction::create_account_with_seed(
                    &base_pk,
                    &vcheck_pk,
                    &base_pk,
                    &seed_str,
                    pf.vcheck_rent,
                    1768,
                    &cfg.verifier,
                ),
            ];
            funded = true;
            let (open_sig, _, _) =
                send_v1_tx(&cfg.rpc_url, &open_ixs, &[&cfg.funding, &base_kp], false)?;
            note_tx("fund", &open_sig, "confirmed", None);
        }

        // Stage 2: upload 66,220 B in 3,600 B chunks (19 txs) concurrently against one blockhash,
        // resend only failed/unconfirmed chunks with fresh blockhashes, and read back full account.
        let upload_started = Instant::now();
        let chunk_count = blob.len().div_ceil(UPLOAD_WRITE_CHUNK);
        set_plan("upload", chunk_count);
        if cfg.test_upload_delay_ms > 0 {
            thread::sleep(Duration::from_millis(cfg.test_upload_delay_ms));
        }
        let upload_rpc = EndpointUploadRpc {
            endpoint: &cfg.rpc_url,
        };
        stage_proof_parallel(
            &upload_rpc,
            cfg.upload,
            proof_pk,
            &base_kp,
            &seed_str,
            &blob,
            ParallelUploadOptions::default(),
            |batch| record_confirmed_chunks(&board, &id, batch),
        )?;
        let upload_secs = upload_started.elapsed().as_secs_f64();
        let staging_secs = stage_started.elapsed().as_secs_f64();
        board.update(&id, |p| {
            p.staging_seconds = Some(staging_secs);
            p.upload_seconds = Some(upload_secs);
        });

        // Stage 3: ONE atomic [ASC8, ASQ2] verification + settlement transaction under 1,299,999 CU.
        stage3_entered = true;
        set_plan("verify", 1);
        let (withdrawal, fee, dest_bytes) = match sub.request.payment {
            PaymentPublic24::PrivateTransfer(t) => (false, t.fee_amount, None),
            PaymentPublic24::Withdrawal(w) => {
                (true, w.fee_amount, Some(w.destination_token_account))
            }
        };
        let mut accounts = vec![ro(pf.master), ro(pf.ckpt_pk), rw(pf.lane_pk)];
        if pf.is_rollover {
            accounts.push(ro(pf.cur_page_pk));
            accounts.push(rw(pf.next_page_pk));
        } else {
            accounts.push(rw(pf.cur_page_pk));
        }
        accounts.extend([
            rw(pf.marker_pk),
            signer(base_pk, true),
            ro(Pubkey::default()),
            ro(reg_pk),
            ro(entry_pk),
            ro(cfg.verifier),
            ro(proof_pk),
        ]);
        if is_native {
            let vault_pk = pool_v1_native_vault_address(&cfg.pool, &pf.master).0;
            if withdrawal {
                accounts.extend([rw(vault_pk), rw(Pubkey::new_from_array(dest_bytes.unwrap()))]);
            } else if fee > 0 {
                accounts.push(rw(vault_pk));
            }
            if fee > 0 {
                accounts.push(rw(cfg.payout_account));
            }
        } else {
            let vault_pk = pool_v1_vault_token_account_address(&cfg.pool, &pf.master).0;
            let auth_pk = pool_v1_vault_authority_address(&cfg.pool, &pf.master).0;
            if withdrawal {
                accounts.extend([
                    ro(cfg.mint),
                    rw(vault_pk),
                    rw(Pubkey::new_from_array(dest_bytes.unwrap())),
                    ro(auth_pk),
                    ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                ]);
                if fee > 0 {
                    accounts.push(rw(cfg.payout_account));
                }
            } else if fee > 0 {
                accounts.extend([
                    ro(cfg.mint),
                    rw(vault_pk),
                    ro(auth_pk),
                    ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                    rw(cfg.payout_account),
                ]);
            }
        }
        accounts.push(ro(vcheck_pk));
        accounts.push(ro(sysvar::instructions::ID));

        let mut pool_data = Vec::with_capacity(TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES);
        pool_data.extend_from_slice(&sub.request_bytes);
        pool_data.extend_from_slice(&sub.hints);

        let carrier_ix = Instruction {
            program_id: Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM),
            accounts: vec![signer(base_pk, false)],
            data: sub.carrier.clone(),
        };
        let pool_ix = Instruction {
            program_id: cfg.pool,
            accounts,
            data: pool_data,
        };
        let mut terminal_ixs = cu_budget_ixs(STRICT_CU_LIMIT);
        terminal_ixs.push(carrier_ix);
        terminal_ixs.push(pool_ix);

        let (verify_sig, verify_cu, ret_data_opt, verify_slot) =
            send_v1_tx_confirmed_with_meta(&cfg.rpc_url, &terminal_ixs, &[&base_kp])?;
        let ret_data = ret_data_opt.ok_or("missing ASR24V01 return data")?;
        if PairForestTerminalResult24::decode(&ret_data).is_err() {
            return Err(format!(
                "invalid ASR24V01 return data ({} bytes)",
                ret_data.len()
            ));
        }
        let ret_sha = hex_encode(&Sha256::digest(&ret_data));
        // R3: Persist settled outcome immediately after Stage-3 confirmation before entering Stage 4.
        board.update(&id, |p| {
            p.txs.push(json!({
                "stage": "verify",
                "sig": verify_sig,
                "state": "confirmed",
                "cu": verify_cu,
                "slot": verify_slot,
            }));
            p.outcome = Some("settled".into());
            p.verify_cu = Some(verify_cu);
            p.return_data_sha256 = Some(ret_sha.clone());
            p.closed_on_failure = false;
            p.error = None;
        });
        Ok((verify_cu, ret_sha))
    })();

    // Stage 4: ALWAYS close proof_acct & vcheck and sweep base_pk back to funding on EVERY path.
    let (close_sig, swept, _cleaned) = if funded {
        set_plan("close", 1);
        let res = cleanup_staging(
            &cfg,
            &base_kp,
            &seed_str,
            proof_pk,
            vcheck_pk,
            cfg.upload,
            cfg.verifier,
            &base_recovery_file,
        );
        if let Some(ref sig) = res.0 {
            note_tx("close", sig, "confirmed", None);
        }
        res
    } else {
        let _ = fs::remove_file(&base_recovery_file);
        (None, 0, true)
    };

    match stage1_to_3 {
        Ok((cu, ret_sha)) => {
            board.update(&id, |p| {
                p.outcome = Some("settled".into());
                p.verify_cu = Some(cu);
                p.return_data_sha256 = Some(ret_sha);
                p.swept_lamports = Some(swept);
            });
        }
        Err(e) => {
            eprintln!("relayer_v2 payment {id} failed: {e} (swept={swept})");
            let outcome = if stage3_entered {
                classify_stage3_failure(&cfg, &pf, &sub, &e)
            } else {
                "failed"
            };
            board.update(&id, |p| {
                p.outcome = Some(outcome.into());
                p.error = Some(e);
                p.closed_on_failure = close_sig.is_some() || swept > 0;
                p.swept_lamports = Some(swept);
            });
        }
    }
    limiter.release_flight(&id);
}

// ============================================================================
// HTTP Server
// ============================================================================

fn parse_query_param<'a>(query: &'a str, key: &str) -> Option<&'a str> {
    for part in query.split('&') {
        if let Some((k, v)) = part.split_once('=') {
            if k == key && !v.is_empty() {
                return Some(v);
            }
        }
    }
    None
}

fn handle_client(
    mut stream: TcpStream,
    cfg: Config,
    board: Board,
    limiter: Arc<Limiter>,
    retained_orphans: Arc<AtomicUsize>,
    prepared: Arc<PreparedSessionStore>,
    cosign_state: Option<(CosignConfig, Arc<CosignLimiter>)>,
) {
    let Some((method, raw_path, body)) = read_http_request(&mut stream, 75_000) else {
        return;
    };
    let (path, query) = match raw_path.split_once('?') {
        Some((p, q)) => (p, q),
        None => (raw_path.as_str(), ""),
    };
    let cors = cfg.cors_allow_origin.as_deref();
    let reply = |s: &mut TcpStream, status: u16, ctype: &str, body: &[u8]| {
        respond_with_cors(s, status, ctype, body, cors);
    };
    if method == "OPTIONS" {
        if cors.is_some() {
            reply(&mut stream, 204, "text/plain", b"");
        } else {
            reply(&mut stream, 404, "application/json", br#"{"error":"not found"}"#);
        }
        return;
    }

    if method == "GET" && path == "/health" {
        let resp = json!({
            "status": "ok",
            "retained_orphans": retained_orphans.load(Ordering::Acquire),
            "prepared_sessions": prepared.len(),
        })
        .to_string();
        reply(&mut stream, 200, "application/json", resp.as_bytes());
        return;
    }

    if method == "GET" && path == "/fees" {
        let mut resp = json!({
            "payout_account": cfg.payout_account.to_string(),
            "fee_table": [[cfg.asset_id, cfg.transfer_fee, cfg.withdrawal_fee]],
        });
        if cfg.allow_colocated_cosign && cfg.mint != NATIVE_SOL_ASSET_MINT {
            if let Some(sp) = &cfg.deposit_sponsor {
                resp["deposit_sponsor"] = json!(pk_of(sp).to_string());
            }
        }
        let body_str = resp.to_string();
        reply(&mut stream, 200, "application/json", body_str.as_bytes());
        return;
    }

    if method == "POST" && path == "/prepare" {
        if body.len() > 256 {
            reply(&mut stream, 400, "application/json", br#"{"error":"request too large"}"#);
            return;
        }
        match start_prepared_session(&cfg, &limiter, &prepared) {
            Ok((session_id, base_pk)) => {
                let resp = json!({
                    "session_id": session_id,
                    "base_pk": base_pk.to_string(),
                })
                .to_string();
                reply(&mut stream, 200, "application/json", resp.as_bytes());
            }
            Err((code, why)) => {
                let resp = json!({"error": why}).to_string();
                reply(&mut stream, code, "application/json", resp.as_bytes());
            }
        }
        return;
    }

    if method == "POST" && path == "/cosign-deposit" {
        if let Some((ccfg, clim)) = &cosign_state {
            handle_cosign_deposit(&mut stream, ccfg, clim, &body);
        } else {
            respond(
                &mut stream,
                404,
                "application/json",
                br#"{"error":"cosign-deposit disabled; run standalone cosigner_v2"}"#,
            );
        }
        return;
    }

    if method == "POST" && path == "/account-facts" {
        // BEGIN account-facts (RELAYDEST.md; no logging in this region, guarded by a unit test)
        // Destination account facts for the wallet, read from the relayer's own RPC so the
        // wallet's RPC provider never sees the withdrawal destination. The address arrives in
        // the POST body (not the URL), is used for one upstream read, and is neither stored
        // nor logged. Rate limit and concurrency cap are global.
        let (code, out) = if body.len() > FACTS_MAX_BODY_BYTES {
            (400, json!({"error": "request too large"}))
        } else {
            let rpc_url = cfg.rpc_url.clone();
            serve_account_facts(&limiter.facts, unix_time_ms(), &body, &move |m, pr| {
                if m == "getMinimumBalanceForRentExemption" {
                    if let Some(len) = pr.as_array().and_then(|a| a.first()).and_then(Value::as_u64) {
                        return cached_rent_min(&rpc_url, len).map(|v| json!(v));
                    }
                }
                rpc_call(&rpc_url, m, pr)
            })
        };
        reply(&mut stream, code, "application/json", out.to_string().as_bytes());
        return;
        // END account-facts
    }

    if method == "GET" && path.starts_with("/status/") {
        let id = &path["/status/".len()..];
        let wait_ms = parse_query_param(query, "wait_ms")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0)
            .min(STATUS_LONG_POLL_MAX_MS);
        let after_txs = parse_query_param(query, "after_txs")
            .and_then(|s| s.parse::<usize>().ok());
        let prog = if wait_ms > 0 {
            board.wait_for_update(id, after_txs, Duration::from_millis(wait_ms))
        } else {
            board.get(id)
        };
        if let Some(p) = prog {
            let resp = p.to_json().to_string();
            reply(&mut stream, 200, "application/json", resp.as_bytes());
        } else {
            respond(
                &mut stream,
                404,
                "application/json",
                br#"{"error":"unknown id"}"#,
            );
        }
        return;
    }

    if method == "POST" && (path == "/submit/async" || path == "/submit") {
        let session_opt = parse_query_param(query, "session").map(str::to_string);
        let drop_prepared = |sid_opt: &Option<String>| {
            if let Some(sid) = sid_opt {
                if let Some(sess) = prepared.take(sid) {
                    let cfg_c = cfg.clone();
                    thread::spawn(move || {
                        let _ = cleanup_prepared_session(&cfg_c, &sess);
                    });
                }
            }
        };
        // R4: Enforce rate limit, in-flight limit, and bounded preflight concurrency BEFORE
        // parsing, RPC queries, or host STARK verification (`verify_unobserved`).
        let _pf_guard = match limiter.enter_preflight() {
            Ok(g) => g,
            Err((code, why)) => {
                drop_prepared(&session_opt);
                let body = json!({"error": why}).to_string();
                reply(&mut stream, code, "application/json", body.as_bytes());
                return;
            }
        };

        let pol = SubmissionPolicy::from_config(&cfg);
        let sub = match parse_and_validate_submission(&body, &pol) {
            Ok(s) => s,
            Err(e) => {
                drop_prepared(&session_opt);
                let body = json!({"error": e}).to_string();
                reply(&mut stream, 400, "application/json", body.as_bytes());
                return;
            }
        };

        // Pre-funding on-chain check + host proof verification (`D4` + `W3`): 0 lamports spent on refusal.
        let pf = match preflight_submission(&cfg, &sub) {
            Ok(p) => p,
            Err(PreflightError::AlreadySpent(e)) => {
                drop_prepared(&session_opt);
                let body = json!({"outcome": "already_spent", "error": e}).to_string();
                reply(&mut stream, 409, "application/json", body.as_bytes());
                return;
            }
            Err(PreflightError::StaleLane(e)) => {
                drop_prepared(&session_opt);
                let body = json!({"outcome": "reprove", "error": e}).to_string();
                reply(&mut stream, 409, "application/json", body.as_bytes());
                return;
            }
            Err(PreflightError::BadState(e)) => {
                drop_prepared(&session_opt);
                let body = json!({"error": e}).to_string();
                reply(&mut stream, 400, "application/json", body.as_bytes());
                return;
            }
        };

        let mut id_bytes = [0u8; 8];
        getrandom::fill(&mut id_bytes).unwrap();
        let id = hex_encode(&id_bytes);

        let claimed_sess = session_opt.as_deref().and_then(|sid| prepared.take(sid));
        // If reusing a prepared session, its Stage 1 lamports are already deducted from funding_pk;
        // credit `pf.need_lamports` as already funded so `admit_submit` does not double-count it.
        let effective_need = if claimed_sess.is_some() { 0 } else { pf.need_lamports };
        if let Err((code, outcome_opt, why)) = limiter.admit_submit(
            &cfg.rpc_url,
            pk_of(&cfg.funding),
            &id,
            sub.nullifier_bytes,
            sub.request.output_lane,
            effective_need,
            Some(pf.funding_lamports),
        ) {
            if let Some(sess) = claimed_sess {
                let cfg_c = cfg.clone();
                thread::spawn(move || {
                    let _ = cleanup_prepared_session(&cfg_c, &sess);
                });
            }
            let body = if let Some(outcome) = outcome_opt {
                json!({"outcome": outcome, "error": why}).to_string()
            } else {
                json!({"error": why}).to_string()
            };
            reply(&mut stream, code, "application/json", body.as_bytes());
            return;
        }

        board.insert(&id, Progress::default());
        let cfg2 = cfg.clone();
        let board2 = board.clone();
        let lim2 = limiter.clone();
        let id2 = id.clone();
        thread::spawn(move || process_payment(cfg2, board2, lim2, id2, sub, pf, claimed_sess));
        let resp = json!({"id": id}).to_string();
        reply(&mut stream, 200, "application/json", resp.as_bytes());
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
        .expect("usage: relayer_v2 <config.json>");
    let v: Value =
        serde_json::from_str(&fs::read_to_string(&cfg_path).expect("read cfg")).expect("parse cfg");
    let row = v["fee_table"][0].as_array().expect("fee_table[0]");
    let mint = v
        .get("mint")
        .and_then(Value::as_str)
        .map(p)
        .unwrap_or(NATIVE_SOL_ASSET_MINT);
    let is_native = mint == NATIVE_SOL_ASSET_MINT;
    let domain = v
        .get("domain")
        .and_then(Value::as_str)
        .and_then(|s| hex_decode_fixed::<32>(s).ok())
        .unwrap_or(DEFAULT_DOMAIN);
    let profile = v
        .get("profile")
        .and_then(Value::as_str)
        .and_then(|s| hex_decode_fixed::<32>(s).ok())
        .unwrap_or(DEFAULT_PROFILE);
    let release = v
        .get("release")
        .and_then(Value::as_str)
        .and_then(|s| hex_decode_fixed::<32>(s).ok())
        .unwrap_or(DEFAULT_RELEASE);
    let unit = v
        .get("unit")
        .and_then(Value::as_u64)
        .unwrap_or(if is_native { 1_000_000 } else { 1_000 });
    let recovery_dir = v
        .get("recovery_directory")
        .and_then(Value::as_str)
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(&cfg_path)
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .join(format!(
                    "recovery-{}",
                    Path::new(&cfg_path)
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("relayer")
                ))
        });
    // R6: Create and enforce owner-only 0o700 permissions on recovery_dir.
    ensure_private_dir(&recovery_dir).expect("create private recovery dir (0o700)");
    let lim_v = v.get("limits");
    let lim_u64 = |k: &str, default: u64| -> u64 {
        lim_v
            .and_then(|m| m.get(k))
            .and_then(Value::as_u64)
            .unwrap_or(default)
    };
    let test_upload_delay_ms = std::env::var("RELAYER_V2_TEST_UPLOAD_DELAY_MS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    let allow_colocated_cosign = v
        .get("allow_colocated_cosign")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let deposit_sponsor_key_path = if allow_colocated_cosign {
        v.get("deposit_sponsor_key_path")
            .and_then(Value::as_str)
            .map(PathBuf::from)
    } else {
        if v.get("deposit_sponsor_key_path").is_some() {
            eprintln!("relayer_v2: ignoring deposit_sponsor_key_path because allow_colocated_cosign is false (run cosigner_v2 separately)");
        }
        None
    };
    let deposit_sponsor = deposit_sponsor_key_path.as_deref().map(load_key);

    let cfg = Config {
        listen: v["listen"].as_str().unwrap().to_string(),
        rpc_url: v2_wallet_service::validate_service_rpc_url(
            v["rpc_url"].as_str().unwrap(),
            v.get("allow_loopback_http").and_then(Value::as_bool).unwrap_or(false),
        ).expect("validate relayer rpc_url").as_str().to_string(),
        funding: load_key(Path::new(v["funding_key_path"].as_str().unwrap())),
        deposit_sponsor,
        allow_colocated_cosign,
        pool: p(v["pool"].as_str().unwrap()),
        mint,
        registry: p(v["registry_program"].as_str().unwrap()),
        verifier: p(v["verifier"].as_str().unwrap()),
        upload: p(v["upload_program"].as_str().unwrap()),
        payout_account: p(v["payout_account"].as_str().unwrap()),
        asset_id: row[0].as_u64().unwrap() as u32,
        transfer_fee: row[1].as_u64().unwrap() as u32,
        withdrawal_fee: row[2].as_u64().unwrap() as u32,
        domain,
        profile,
        release,
        unit,
        recovery_dir: recovery_dir.clone(),
        max_in_flight: lim_u64("max_in_flight", 4).clamp(1, 16) as usize,
        submit_per_hour: lim_u64("submit_per_hour", 500) as u32,
        spend_lamports_per_hour: lim_u64("spend_lamports_per_hour", 10_000_000_000),
        facts_per_minute: lim_u64("facts_per_minute", u64::from(FACTS_PER_MINUTE_DEFAULT)).min(u64::from(u32::MAX)) as u32,
        test_upload_delay_ms,
        prepared_session_ttl: Duration::from_millis(
            v.get("prepared_session_ttl_ms")
                .and_then(Value::as_u64)
                .unwrap_or(PREPARED_SESSION_TTL_DEFAULT.as_millis() as u64),
        ),
        use_registry_v1: {
            let reg_mode = v.get("registry_version").and_then(Value::as_str).unwrap_or("auto");
            match reg_mode {
                "v1" | "V1" => true,
                "v2" | "V2" => false,
                _ => {
                    let pool_pk = p(v["pool"].as_str().unwrap());
                    let reg_prog = p(v["registry_program"].as_str().unwrap());
                    let master_pk = pool_v1_pair_forest_master_address(&pool_pk, &mint).0;
                    let v2_pda = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&reg_prog, &master_pk).0;
                    let rpc_u = v2_wallet_service::validate_service_rpc_url(
                        v["rpc_url"].as_str().unwrap(),
                        v.get("allow_loopback_http").and_then(Value::as_bool).unwrap_or(false),
                    ).expect("validate relayer rpc_url").as_str().to_string();
                    match rpc_call(&rpc_u, "getAccountInfo", json!([v2_pda.to_string(), {"encoding":"base64","commitment":"confirmed"}])) {
                        Ok(info) => info["value"].is_null(),
                        Err(_) => false,
                    }
                }
            }
        },
        cors_allow_origin: v
            .get("cors_allow_origin")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty()),
    };

    let cosign_state = cfg.deposit_sponsor.clone().map(|sp| {
        let sp_pk = pk_of(&sp);
        let state_path = v
            .get("cosign_state_path")
            .and_then(Value::as_str)
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                let kp = deposit_sponsor_key_path
                    .as_deref()
                    .unwrap_or_else(|| Path::new("."));
                CosignLimiter::default_state_path(kp, &sp_pk)
            });
        (
            CosignConfig {
                rpc_url: cfg.rpc_url.clone(),
                sponsor: sp,
                pool: cfg.pool,
                mint: cfg.mint,
                asset_id: cfg.asset_id,
                unit: cfg.unit,
                deposit_limits_mode: v
                    .get("deposit_limits")
                    .and_then(Value::as_str)
                    .map(v2_wallet_service::deposit_limits::DepositLimitsMode::parse)
                    .transpose()
                    .expect("invalid deposit_limits mode")
                    .unwrap_or(v2_wallet_service::deposit_limits::DepositLimitsMode::Auto),
            },
            Arc::new(
                CosignLimiter::new_persistent(
                    lim_u64("cosign_per_hour", 200) as u32,
                    lim_u64("cosign_spend_lamports_per_hour", 500_000_000),
                    state_path,
                )
                .expect("init persistent cosign limiter"),
            ),
        )
    });

    let board: Board = Arc::new(BoardStore::load(&recovery_dir));
    let submit_state_path = v
        .get("submit_state_path")
        .and_then(Value::as_str)
        .map(PathBuf::from)
        .unwrap_or_else(|| recovery_dir.join("submit-window.json"));
    let limiter = Arc::new(
        Limiter::new_persistent(&cfg, submit_state_path).expect("init persistent submit limiter"),
    );
    let prepared = PreparedSessionStore::new(cfg.prepared_session_ttl);
    // W2/R2: Close and sweep any orphaned staging accounts persisted before a crash/SIGKILL,
    // then retry any retained .base records in the background after RPC outages.
    let initial_orphans = sweep_orphan_staging(&cfg, &board, &limiter, Some(&prepared));
    let retained_orphans = Arc::new(AtomicUsize::new(initial_orphans));
    {
        let cfg_bg = cfg.clone();
        let board_bg = board.clone();
        let lim_bg = limiter.clone();
        let ret_bg = retained_orphans.clone();
        let prep_bg = prepared.clone();
        thread::spawn(move || orphan_sweep_loop(cfg_bg, board_bg, lim_bg, ret_bg, prep_bg));
    }
    {
        let cfg_bg = cfg.clone();
        let prep_bg = prepared.clone();
        thread::spawn(move || prepared_reaper_loop(cfg_bg, prep_bg));
    }
    {
        // Best-effort warm-up of fixed rent minima and blockhash cache at startup.
        let rpc_warm = cfg.rpc_url.clone();
        thread::spawn(move || {
            let blob_len = (TREE_STATE_24_BYTES + PROOF_BYTES) as u64;
            for sz in [0u64, 48, 1768, 5184, blob_len] {
                let _ = cached_rent_min(&rpc_warm, sz);
            }
            let _ = get_blockhash_cached(&rpc_warm, true);
        });
    }

    let listener = TcpListener::bind(&cfg.listen).expect("bind");
    println!("relayer_v2 listening on {}", cfg.listen);
    for stream in listener.incoming().flatten() {
        let c = cfg.clone();
        let b = board.clone();
        let l = limiter.clone();
        let r = retained_orphans.clone();
        let p_store = prepared.clone();
        let cs = cosign_state.clone();
        thread::spawn(move || handle_client(stream, c, b, l, r, p_store, cs));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_pool::pair_forest_w24::encode_pair_forest_deposit_w24_instruction_with_payload;
    use aspis_statement::pool_v1::f5w24_types::{PrivateTransferPublic24, WithdrawalPublic24};
    use aspis_statement::poseidon24::derive_deposit_salt_24;
    use solana_program::{
        hash::Hash,
        message::{v0, VersionedMessage},
    };
    use v2_wallet_service::{
        validate_cosign_against_lane, validate_cosign_structural, CosignPolicy,
        ENVELOPE_KIND_CHANGE_24, ENVELOPE_KIND_RECIPIENT_24, HKDF_SHA256_KDF_ID,
        MAX_SPONSOR_PRIORITY_LAMPORTS, NOTE_AEAD_CIPHERTEXT_24_BYTES, NOTE_ENVELOPE_24_MAGIC,
        NOTE_ENVELOPE_24_VERSION, SYMMETRIC_KEM_ID_NONE, XWING_HPKE_KEM_ID,
        CHACHA20_POLY1305_AEAD_ID,
    };

    fn test_policy() -> CosignPolicy {
        CosignPolicy {
            sponsor_pk: Pubkey::new_from_array([0x10; 32]),
            pool: Pubkey::new_from_array([0x41; 32]),
            mint: Pubkey::new_from_array([0x22; 32]),
            asset_id: 77,
            max_priority_lamports: MAX_SPONSOR_PRIORITY_LAMPORTS,
            include_deposit_limits: false,
        }
    }

    fn valid_asne_change_payload(tag: u8) -> Vec<u8> {
        let mut p = vec![tag; CHANGE_ENVELOPE_24_BYTES];
        p[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
        p[4] = NOTE_ENVELOPE_24_VERSION;
        p[5] = ENVELOPE_KIND_CHANGE_24;
        p[6..8].copy_from_slice(&SYMMETRIC_KEM_ID_NONE.to_be_bytes());
        p[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
        p[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
        p[12..14].copy_from_slice(&NOTE_AEAD_CIPHERTEXT_24_BYTES.to_be_bytes());
        p[14] = 0;
        p
    }

    fn build_valid_spl_deposit_msg_custom(
        pol: &CosignPolicy,
        user: Pubkey,
        src_tok: Pubkey,
        lane_id: u8,
        expected_leaf_index: u64,
        live_seq: u64,
        cu_limit_opt: Option<u32>,
        cu_price_micro: Option<u64>,
        payload: &[u8],
    ) -> Vec<u8> {
        let owner_key = [M31(3); 10];
        let amount = 500u32;
        let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_key,
            amount,
            lane_id,
            expected_leaf_index,
            payload,
        )
        .unwrap();
        let master = pool_v1_pair_forest_master_address(&pol.pool, &pol.mint).0;
        let lane_pk = pool_v1_pair_forest_lane_address(&pol.pool, &master, lane_id)
            .unwrap()
            .0;
        let vault_pk = pool_v1_vault_token_account_address(&pol.pool, &master).0;
        let cur_page_num = live_seq / (ROOT_PAGE_24_CAPACITY as u64);
        let next_page_num = (live_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
        let is_genesis = live_seq == 0;
        let is_rollover = next_page_num != cur_page_num;
        let cur_page_pk = pool_v1_root_page_address(&pol.pool, &lane_pk, cur_page_num).0;
        let next_page_pk = pool_v1_root_page_address(&pol.pool, &lane_pk, next_page_num).0;

        let mut accs = vec![ro(master), rw(lane_pk)];
        if is_rollover {
            accs.push(ro(cur_page_pk));
            accs.push(rw(next_page_pk));
        } else {
            accs.push(rw(cur_page_pk));
        }
        accs.extend([
            ro(pol.mint),
            rw(src_tok),
            signer(user, false),
            rw(vault_pk),
            ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
        ]);
        if is_genesis || is_rollover {
            accs.push(signer(pol.sponsor_pk, true));
            accs.push(ro(Pubkey::default()));
        }
        if pol.include_deposit_limits {
            let limits_pda =
                v2_wallet_service::deposit_limits::pool_v24_deposit_limits_address(&pol.pool, &master).0;
            accs.push(ro(limits_pda));
        }
        let dep_ix = Instruction {
            program_id: pol.pool,
            accounts: accs,
            data: ix_data,
        };
        let mut ixs = Vec::new();
        if let Some(lim) = cu_limit_opt {
            let mut cu_lim = vec![2u8];
            cu_lim.extend_from_slice(&lim.to_le_bytes());
            ixs.push(Instruction {
                program_id: p(COMPUTE_BUDGET),
                accounts: vec![],
                data: cu_lim,
            });
        }
        if let Some(micro) = cu_price_micro {
            let mut price = vec![3u8];
            price.extend_from_slice(&micro.to_le_bytes());
            ixs.push(Instruction {
                program_id: p(COMPUTE_BUDGET),
                accounts: vec![],
                data: price,
            });
        }
        ixs.push(dep_ix);
        let m = VersionedMessage::V0(
            v0::Message::try_compile(&pol.sponsor_pk, &ixs, &[], Hash::new_from_array([7u8; 32]))
                .unwrap(),
        );
        m.serialize()
    }

    #[test]
    fn cosign_deposit_limits_enforced_by_pool_mode() {
        let mut pol_cap = test_policy();
        pol_cap.include_deposit_limits = true;
        let pol_old = test_policy();
        let user = Pubkey::new_from_array([0x33; 32]);
        let src_tok = Pubkey::new_from_array([0x44; 32]);
        let payload = valid_asne_change_payload(7);

        for seq in [0u64, 5, 127] {
            let cap_raw = build_valid_spl_deposit_msg_custom(
                &pol_cap,
                user,
                src_tok,
                0,
                seq,
                seq,
                Some(STRICT_CU_LIMIT),
                None,
                &payload,
            );
            // Accepted under POOLCAP policy
            let st_cap = validate_cosign_structural(&cap_raw, &pol_cap).expect("structural ok");
            assert!(validate_cosign_against_lane(&st_cap, &pol_cap, seq).is_ok());
            // Rejected under PIN-9 policy (extra trailing account)
            let st_old_view = validate_cosign_structural(&cap_raw, &pol_old).expect("structural ok");
            assert!(validate_cosign_against_lane(&st_old_view, &pol_old, seq).is_err());

            // Old PIN-9 deposit list rejected under POOLCAP policy (missing trailing limits PDA)
            let old_raw = build_valid_spl_deposit_msg_custom(
                &pol_old,
                user,
                src_tok,
                0,
                seq,
                seq,
                Some(STRICT_CU_LIMIT),
                None,
                &payload,
            );
            let st_cap_view = validate_cosign_structural(&old_raw, &pol_cap).expect("structural ok");
            assert!(validate_cosign_against_lane(&st_cap_view, &pol_cap, seq).is_err());
        }
    }

    #[test]
    fn d1_d8_cosign_validator_rejects_drain_and_accepts_valid_spl() {
        let pol = test_policy();
        let user = Pubkey::new_from_array([0x33; 32]);
        let src_tok = Pubkey::new_from_array([0x44; 32]);
        let attacker = Pubkey::new_from_array([0x99; 32]);
        let payload = valid_asne_change_payload(1);

        for (seq, price) in [(0u64, None), (5, None), (127, None), (5, Some(50_000))] {
            let raw = build_valid_spl_deposit_msg_custom(
                &pol,
                user,
                src_tok,
                0,
                seq,
                seq,
                Some(STRICT_CU_LIMIT),
                price,
                &payload,
            );
            let st = validate_cosign_structural(&raw, &pol).expect("structural ok");
            let val = validate_cosign_against_lane(&st, &pol, seq).expect("lane ok");
            assert_eq!(val.amount, 500);
            assert_eq!(val.user_authority, user);
            assert_eq!(val.source_token_account, src_tok);
            assert_eq!(val.is_genesis_or_rollover, seq == 0 || seq == 127);
        }

        // V2-PIN-4 (Pool f1eb3289): stale expected_leaf_index rejected by validate_cosign_against_lane.
        let stale_raw = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            4,
            5,
            Some(STRICT_CU_LIMIT),
            None,
            &payload,
        );
        let st_stale = validate_cosign_structural(&stale_raw, &pol).expect("structural ok");
        assert!(validate_cosign_against_lane(&st_stale, &pol, 5).is_err());

        // V2-PIN-5 Option B3 (Pool 48502802): zero-lane-9 deposit commitment is ACCEPTED unconditionally.
        let mut zero_st = st_stale.clone();
        zero_st.owner_key = [
            M31(2), M31(11), M31(22), M31(33), M31(44),
            M31(55), M31(66), M31(77), M31(88), M31(99),
        ];
        zero_st.amount = 89_520_956;
        zero_st.lane_id = 0;
        zero_st.expected_leaf_index = 0;
        let _ = derive_deposit_salt_24(0, 0);
        let zero_raw = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            0,
            0,
            Some(STRICT_CU_LIMIT),
            None,
            &payload,
        );
        let mut zero_st_valid = validate_cosign_structural(&zero_raw, &pol).expect("structural ok");
        zero_st_valid.owner_key = zero_st.owner_key;
        zero_st_valid.amount = 89_520_956;
        assert!(validate_cosign_against_lane(&zero_st_valid, &pol, 0).is_ok());

        // V2-PIN-4 (Pool f1eb3289): legacy AS2D v1 (96-byte, version=1) and lane_id=8 rejected.
        let mut v1_ix_data = vec![0u8; 96 + payload.len()];
        v1_ix_data[0..4].copy_from_slice(b"AS2D");
        v1_ix_data[4] = 1;
        v1_ix_data[6] = 24;
        v1_ix_data[88..92].copy_from_slice(&500u32.to_le_bytes());
        v1_ix_data[92..94].copy_from_slice(&(payload.len() as u16).to_le_bytes());
        v1_ix_data[96..].copy_from_slice(&payload);
        let master = pool_v1_pair_forest_master_address(&pol.pool, &pol.mint).0;
        let lane_pk = pool_v1_pair_forest_lane_address(&pol.pool, &master, 0).unwrap().0;
        let page0 = pool_v1_root_page_address(&pol.pool, &lane_pk, 0).0;
        let vault_pk = pool_v1_vault_token_account_address(&pol.pool, &master).0;
        let v1_msg = VersionedMessage::V0(
            v0::Message::try_compile(
                &pol.sponsor_pk,
                &[
                    Instruction {
                        program_id: p(COMPUTE_BUDGET),
                        accounts: vec![],
                        data: {
                            let mut d = vec![2u8];
                            d.extend_from_slice(&STRICT_CU_LIMIT.to_le_bytes());
                            d
                        },
                    },
                    Instruction {
                        program_id: pol.pool,
                        accounts: vec![
                            ro(master),
                            rw(lane_pk),
                            rw(page0),
                            ro(pol.mint),
                            rw(src_tok),
                            signer(user, false),
                            rw(vault_pk),
                            ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                        ],
                        data: v1_ix_data,
                    },
                ],
                &[],
                Hash::new_from_array([7u8; 32]),
            )
            .unwrap(),
        )
        .serialize();
        assert!(validate_cosign_structural(&v1_msg, &pol).is_err());
        assert!(encode_pair_forest_deposit_w24_instruction_with_payload(&[M31(3); 10], 500, 8, 0, &payload).is_err());

        // Exact ADV-7c exploit
        #[allow(deprecated)]
        let drain_ix =
            solana_program::system_instruction::transfer(&pol.sponsor_pk, &attacker, 10_000_000_000);
        let mut decoy_data = Vec::new();
        decoy_data.extend_from_slice(pol.pool.as_ref());
        decoy_data.extend_from_slice(b"AS2D");
        let decoy_ix = Instruction {
            program_id: Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM),
            accounts: vec![signer(attacker, false)],
            data: decoy_data,
        };
        let drain_msg = VersionedMessage::V0(
            v0::Message::try_compile(
                &pol.sponsor_pk,
                &[drain_ix, decoy_ix],
                &[],
                Hash::new_from_array([1u8; 32]),
            )
            .unwrap(),
        )
        .serialize();
        assert!(validate_cosign_structural(&drain_msg, &pol).is_err());

        // Excess priority fee (> 100,000 lamports)
        let high_fee_raw = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            5,
            5,
            Some(STRICT_CU_LIMIT),
            Some(500_000),
            &payload,
        );
        assert!(validate_cosign_structural(&high_fee_raw, &pol).is_err());

        // Native SOL policy rejected
        let mut native_pol = pol.clone();
        native_pol.mint = NATIVE_SOL_ASSET_MINT;
        let raw_normal = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            5,
            5,
            Some(STRICT_CU_LIMIT),
            None,
            &payload,
        );
        assert!(validate_cosign_structural(&raw_normal, &native_pol).is_err());

        // Wrong lane sequence
        let genesis_raw = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            0,
            0,
            Some(STRICT_CU_LIMIT),
            None,
            &payload,
        );
        let st_gen = validate_cosign_structural(&genesis_raw, &pol).unwrap();
        assert!(validate_cosign_against_lane(&st_gen, &pol, 5).is_err());
    }

    #[test]
    fn w1_explicit_cu_limit_and_atomic_reserve_then_commit() {
        let pol = test_policy();
        let user = Pubkey::new_from_array([0x33; 32]);
        let src_tok = Pubkey::new_from_array([0x44; 32]);
        let tiny_ata = Pubkey::new_from_array([0x45; 32]);
        let payload = valid_asne_change_payload(2);

        // Omitting SetComputeUnitLimit (A12) MUST be rejected even with no or bounded price.
        let no_lim_500k = build_valid_spl_deposit_msg_custom(
            &pol,
            user,
            src_tok,
            0,
            5,
            5,
            None,
            Some(500_000),
            &payload,
        );
        assert!(validate_cosign_structural(&no_lim_500k, &pol).is_err());
        let no_lim_none =
            build_valid_spl_deposit_msg_custom(&pol, user, src_tok, 0, 5, 5, None, None, &payload);
        assert!(validate_cosign_structural(&no_lim_none, &pol).is_err());

        // Reserve-then-commit prevents burst TOCTOU (A18): cap = 200,000, each tx = 110,000.
        let lim = CosignLimiter::new(50, 200_000);
        let r1 = lim
            .reserve_for_test(10_000_000, src_tok, 10_000, 1_000, 110_000)
            .expect("first reservation admitted");
        // Second concurrent request sees the unlanded reservation and is refused with 429.
        let err = lim.reserve_for_test(10_000_000, src_tok, 10_000, 1_000, 110_000);
        assert_eq!(err.err(), Some((429, "sponsor spend limit")));
        // Dropping r1 without commit rolls back the reservation.
        drop(r1);
        let r2 = lim
            .reserve_for_test(10_000_000, src_tok, 10_000, 1_000, 110_000)
            .expect("rolled-back budget available again");
        r2.commit("sig1".into());
        // After commit, even with unchanged on-chain balance, 2nd request is blocked!
        let err2 = lim.reserve_for_test(10_000_000, src_tok, 10_000, 1_000, 110_000);
        assert_eq!(err2.err(), Some((429, "sponsor spend limit")));

        // Per-source-ATA reservation blocks double-cosigning a 1-unit ATA even under a huge cap.
        let big_lim = CosignLimiter::new(50, 10_000_000);
        let rt = big_lim
            .reserve_for_test(10_000_000, tiny_ata, 1_000, 1_000, 110_000)
            .expect("first tiny_ata deposit admitted");
        rt.commit("sigt".into());
        let err_tiny = big_lim.reserve_for_test(10_000_000, tiny_ata, 1_000, 1_000, 110_000);
        assert_eq!(
            err_tiny.err(),
            Some((429, "pending sponsored deposit consumes source token balance"))
        );
    }

    #[test]
    fn w4_rejects_writable_program_id_and_malformed_payloads() {
        let pol = test_policy();
        let user = Pubkey::new_from_array([0x33; 32]);
        let src_tok = Pubkey::new_from_array([0x44; 32]);
        let good_payload = valid_asne_change_payload(7);

        // A17: 0-byte, 512-byte 0xFF garbage, and 152-byte BAD! poison payloads MUST be rejected.
        for bad in [
            vec![],
            vec![0xff; 512],
            {
                let mut b = valid_asne_change_payload(7);
                b[0..4].copy_from_slice(b"BAD!");
                b
            },
            {
                let mut b = valid_asne_change_payload(7);
                b[5] = ENVELOPE_KIND_RECIPIENT_24;
                b
            },
        ] {
            let raw = build_valid_spl_deposit_msg_custom(
                &pol,
                user,
                src_tok,
                0,
                5,
                5,
                Some(STRICT_CU_LIMIT),
                None,
                &bad,
            );
            assert!(validate_cosign_structural(&raw, &pol).is_err());
        }

        // A11: Build raw v0 message marking pool_id and ComputeBudget writable (num_ro_u = 3).
        let master = pool_v1_pair_forest_master_address(&pol.pool, &pol.mint).0;
        let owner_key = [M31(3); 10];
        let lane_id = 0u8;
        let lane_pk = pool_v1_pair_forest_lane_address(&pol.pool, &master, lane_id)
            .unwrap()
            .0;
        let page0 = pool_v1_root_page_address(&pol.pool, &lane_pk, 0).0;
        let vault_pk = pool_v1_vault_token_account_address(&pol.pool, &master).0;
        let cb_pk = p(COMPUTE_BUDGET);
        let keys = [
            pol.sponsor_pk,
            user,
            lane_pk,
            page0,
            src_tok,
            vault_pk,
            pol.pool, // index 6 -> writable!
            cb_pk,    // index 7 -> writable!
            master,
            pol.mint,
            LEGACY_SPL_TOKEN_PROGRAM_ID,
        ];
        let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_key,
            500,
            lane_id,
            5,
            &good_payload,
        )
        .unwrap();
        let mut msg = Vec::new();
        msg.extend_from_slice(&[0x80, 2, 1, 3, keys.len() as u8]);
        for k in &keys {
            msg.extend_from_slice(k.as_ref());
        }
        msg.extend_from_slice(&[9u8; 32]); // blockhash
        msg.push(2); // 2 instructions
        // ix 0: ComputeBudget::SetComputeUnitLimit
        msg.extend_from_slice(&[7, 0, 5, 2]);
        msg.extend_from_slice(&STRICT_CU_LIMIT.to_le_bytes());
        // ix 1: Pool AS2D
        msg.extend_from_slice(&[6, 8, 8, 2, 3, 9, 4, 1, 5, 10]);
        msg.push(0x80 | ((ix_data.len() & 0x7f) as u8));
        msg.push((ix_data.len() >> 7) as u8);
        msg.extend_from_slice(&ix_data);
        msg.push(0); // 0 ALTs
        assert!(validate_cosign_structural(&msg, &pol).is_err());
    }

    #[test]
    fn w2_recovery_record_roundtrip_and_tamper_rejection() {
        let base_seed = [0x42u8; 32];
        let base_pk = pk_of(&SigningKey::from_bytes(&base_seed));
        let seed_str = "0102030405060708090a0b0c0d0e0f10".to_string();
        let upload = Pubkey::new_from_array([0x11; 32]);
        let verifier = Pubkey::new_from_array([0x22; 32]);
        let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload).unwrap();
        let vcheck_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &verifier).unwrap();
        let rec = RecoveryRecord {
            base_pk,
            base_seed,
            seed_str: seed_str.clone(),
            proof_pk,
            vcheck_pk,
            upload,
            verifier,
            job_id: Some("abcdef0123456789".into()),
        };
        let encoded = rec.encode_json();
        assert!(encoded.len() > 32);
        let decoded = RecoveryRecord::decode_json(&encoded).expect("roundtrip");
        assert_eq!(decoded, rec);
        assert_eq!(decoded.seed_str, seed_str);

        // Tampered proof_pk rejected.
        let mut bad: Value = serde_json::from_slice(&encoded).unwrap();
        bad["proof_pk"] = json!(Pubkey::new_from_array([0x99; 32]).to_string());
        assert!(RecoveryRecord::decode_json(bad.to_string().as_bytes()).is_err());
    }

    #[test]
    fn w3_vault_hints_dest_checks_and_inflight_dedup() {
        let vault_pk = Pubkey::new_from_array([0x11; 32]);
        let payout_pk = Pubkey::new_from_array([0x22; 32]);
        let dest_pk = Pubkey::new_from_array([0x33; 32]);
        let forbidden = [vault_pk, payout_pk];

        // Valid native hints
        check_vault_hints_and_dest_aliases(
            true,
            true,
            37,
            [255, 0, 0, 250],
            0,
            250,
            Some(dest_pk),
            &forbidden,
        )
        .expect("valid native");
        // Flipped vault_bump rejected
        assert!(check_vault_hints_and_dest_aliases(
            true,
            true,
            37,
            [255, 0, 0, 251],
            0,
            250,
            Some(dest_pk),
            &forbidden
        )
        .is_err());
        // Vault alias destination rejected
        assert!(check_vault_hints_and_dest_aliases(
            true,
            true,
            37,
            [255, 0, 0, 250],
            0,
            250,
            Some(vault_pk),
            &forbidden
        )
        .is_err());
        // Payout alias destination rejected
        assert!(check_vault_hints_and_dest_aliases(
            true,
            true,
            37,
            [255, 0, 0, 250],
            0,
            250,
            Some(payout_pk),
            &forbidden
        )
        .is_err());

        // Non-plain native SOL dest rejected; below-rent empty dest rejected; valid dest accepted.
        let vault_ok = json!({"lamports": 10_000_000_000u64});
        let bad_owner = json!({"lamports": 1_000_000u64, "owner": vault_pk.to_string(), "executable": false, "data": ["", "base64"]});
        assert!(check_custody_accounts_state(
            true,
            NATIVE_SOL_ASSET_MINT,
            1_000_000,
            Some(1),
            37,
            Some(&bad_owner),
            &vault_ok,
            890_880
        )
        .is_err());
        let empty_dest = json!(null);
        assert!(check_custody_accounts_state(
            true,
            NATIVE_SOL_ASSET_MINT,
            1_000,
            Some(1),
            0,
            Some(&empty_dest),
            &vault_ok,
            890_880
        )
        .is_err());
        assert!(check_custody_accounts_state(
            true,
            NATIVE_SOL_ASSET_MINT,
            1_000_000,
            Some(1),
            37,
            Some(&empty_dest),
            &vault_ok,
            890_880
        )
        .is_ok());

        // SPL wrong-mint / is_native / insufficient vault rejected.
        let mint = Pubkey::new_from_array([0x55; 32]);
        let wrong_mint = Pubkey::new_from_array([0x66; 32]);
        let mk_tok = |m: Pubkey, amt: u64, state: u8, is_nat: u32| {
            let mut d = vec![0u8; 165];
            d[0..32].copy_from_slice(m.as_ref());
            d[64..72].copy_from_slice(&amt.to_le_bytes());
            d[108] = state;
            d[109..113].copy_from_slice(&is_nat.to_le_bytes());
            json!({"owner": LEGACY_SPL_TOKEN_PROGRAM_ID.to_string(), "data": [STANDARD.encode(&d), "base64"]})
        };
        let v_spl = mk_tok(mint, 1_000_000, 1, 0);
        assert!(check_custody_accounts_state(
            false,
            mint,
            1_000,
            Some(10),
            37,
            Some(&mk_tok(wrong_mint, 0, 1, 0)),
            &v_spl,
            0
        )
        .is_err());
        assert!(check_custody_accounts_state(
            false,
            mint,
            1_000,
            Some(10),
            37,
            Some(&mk_tok(mint, 0, 1, 1)),
            &v_spl,
            0
        )
        .is_err());
        assert!(check_custody_accounts_state(
            false,
            mint,
            1_000,
            Some(10),
            37,
            Some(&mk_tok(mint, 0, 1, 0)),
            &v_spl,
            0
        )
        .is_ok());

        // In-flight deduplication on nullifier and output_lane.
        let cfg = Config {
            listen: "127.0.0.1:0".into(),
            rpc_url: "http://127.0.0.1:1".into(),
            funding: SigningKey::from_bytes(&[1u8; 32]),
            deposit_sponsor: None,
            allow_colocated_cosign: false,
            pool: Pubkey::new_from_array([1; 32]),
            mint: NATIVE_SOL_ASSET_MINT,
            registry: Pubkey::new_from_array([2; 32]),
            verifier: Pubkey::new_from_array([3; 32]),
            upload: Pubkey::new_from_array([4; 32]),
            payout_account: payout_pk,
            asset_id: 1,
            transfer_fee: 37,
            withdrawal_fee: 37,
            domain: DEFAULT_DOMAIN,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
            unit: 1_000_000,
            recovery_dir: PathBuf::from("/tmp"),
            max_in_flight: 4,
            submit_per_hour: 500,
            spend_lamports_per_hour: 10_000_000_000,
            facts_per_minute: FACTS_PER_MINUTE_DEFAULT,
            test_upload_delay_ms: 0,
            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,
            use_registry_v1: false,
            cors_allow_origin: None,
        };
        let lim = Limiter::new(&cfg);
        assert!(lim.check_dedup_for_test("j1", [1u8; 40], 2).is_ok());
        assert_eq!(
            lim.check_dedup_for_test("j2", [1u8; 40], 3).err(),
            Some((409, Some("already_spent"), "duplicate in-flight nullifier"))
        );
        assert_eq!(
            lim.check_dedup_for_test("j3", [2u8; 40], 2).err(),
            Some((
                409,
                Some("reprove"),
                "output lane already has an in-flight payment"
            ))
        );
        assert!(lim.check_dedup_for_test("j4", [3u8; 40], 3).is_ok());
        lim.release_flight("j1");
        assert!(lim.check_dedup_for_test("j5", [1u8; 40], 2).is_ok());
    }

    #[test]
    fn d4_submission_validator_rejects_bad_pool_carrier_and_hints() {
        let pool = Pubkey::new_from_array([0x41; 32]);
        let payout = Pubkey::new_from_array([0x55; 32]);
        let master = pool_v1_pair_forest_master_address(&pool, &NATIVE_SOL_ASSET_MINT).0;
        let pol = SubmissionPolicy {
            pool,
            master,
            is_native: true,
            domain: DEFAULT_DOMAIN,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
            asset_id: 1,
            transfer_fee: 37,
            withdrawal_fee: 37,
            payout_account: payout,
        };

        let mut carrier = vec![0u8; ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES];
        carrier[0..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
        carrier[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
        carrier[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = 2;
        carrier[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = ASC8_V2_SCHEME_W24_XWING;
        let chg = &mut carrier[ASC8_V2_HEADER_BYTES..];
        chg[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
        chg[4] = NOTE_ENVELOPE_24_VERSION;
        chg[5] = ENVELOPE_KIND_CHANGE_24;
        chg[6..8].copy_from_slice(&SYMMETRIC_KEM_ID_NONE.to_be_bytes());
        chg[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
        chg[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
        chg[12..14].copy_from_slice(&NOTE_AEAD_CIPHERTEXT_24_BYTES.to_be_bytes());
        let mut dh = Sha256::new();
        dh.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
        dh.update(&carrier[ASC8_V2_HEADER_BYTES..]);
        let digest: [u8; 32] = dh.finalize().into();

        let nf = [M31(7); 10];
        let ol = pair_forest_output_lane_24(&nf).unwrap();
        let (valid_tree, _) =
            aspis_statement::pool_v1::f5w24_types::IncrementalMerkleTree24::empty()
                .append_one([M31(1); 10])
                .expect("append");
        let make_body = |req: &PairForestTerminalRequest24, car: &[u8], hints: [u8; 4]| -> Vec<u8> {
            let after = PairVerifiedAfterstate24 {
                next_pair_index: valid_tree.next_leaf_index,
                next_root: valid_tree.root,
                next_frontier: valid_tree.frontier,
            };
            let mut b = Vec::new();
            b.extend_from_slice(V2_RELAY_MAGIC);
            b.extend_from_slice(&req.encode().unwrap());
            b.extend_from_slice(&after.encode());
            b.extend_from_slice(&vec![0u8; PROOF_BYTES]);
            b.extend_from_slice(&hints);
            b.extend_from_slice(&(car.len() as u16).to_le_bytes());
            b.extend_from_slice(car);
            b
        };

        let good_req = PairForestTerminalRequest24 {
            verifier_profile: DEFAULT_PROFILE,
            verifier_release: DEFAULT_RELEASE,
            pool: pool.to_bytes(),
            output_lane: ol,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 { expiry_slot: u32::MAX,
                pool: master.to_bytes(),
                deployment_domain: DEFAULT_DOMAIN,
                anchor_sequence: 0,
                anchor_root: [M31(2); 10],
                nullifier: nf,
                asset_id: M31(1),
                amount: 100,
                destination_token_account: [0x77; 32],
                change_commitment: [M31(3); 10],
                fee_amount: 37,
                fee_payout_token_account: payout.to_bytes(),
                delivery_digest: digest,
            }),
        };
        let body = make_body(&good_req, &carrier, [255, 0, 0, 254]);
        parse_and_validate_submission(&body, &pol).expect("valid withdrawal submission");

        let mut bad_car = carrier.clone();
        bad_car[ASC8_V2_HEADER_BYTES + 20] ^= 1;
        assert!(parse_and_validate_submission(&make_body(&good_req, &bad_car, [255, 0, 0, 254]), &pol).is_err());

        let mut bad_pool_req = good_req.clone();
        bad_pool_req.pool = [0x99; 32];
        assert!(parse_and_validate_submission(&make_body(&bad_pool_req, &carrier, [255, 0, 0, 254]), &pol).is_err());

        let mut pol0 = SubmissionPolicy {
            transfer_fee: 0,
            withdrawal_fee: 0,
            ..pol
        };
        pol0.transfer_fee = 0;
        let mut tcar = vec![0u8; ASC8_V2_TRANSFER_CARRIER_24_BYTES];
        tcar[0..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
        tcar[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
        tcar[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = 1;
        tcar[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = ASC8_V2_SCHEME_W24_XWING;
        let r_env =
            &mut tcar[ASC8_V2_HEADER_BYTES..ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES];
        r_env[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
        r_env[4] = NOTE_ENVELOPE_24_VERSION;
        r_env[5] = ENVELOPE_KIND_RECIPIENT_24;
        r_env[6..8].copy_from_slice(&XWING_HPKE_KEM_ID.to_be_bytes());
        r_env[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
        r_env[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
        r_env[12..14].copy_from_slice(&NOTE_AEAD_CIPHERTEXT_24_BYTES.to_be_bytes());
        tcar[ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES..]
            .copy_from_slice(&carrier[ASC8_V2_HEADER_BYTES..]);
        let mut th = Sha256::new();
        th.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
        th.update(&tcar[ASC8_V2_HEADER_BYTES..]);
        let tdig: [u8; 32] = th.finalize().into();
        let treq = PairForestTerminalRequest24 {
            verifier_profile: DEFAULT_PROFILE,
            verifier_release: DEFAULT_RELEASE,
            pool: pool.to_bytes(),
            output_lane: ol,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::PrivateTransfer(PrivateTransferPublic24 { expiry_slot: u32::MAX,
                pool: master.to_bytes(),
                deployment_domain: DEFAULT_DOMAIN,
                anchor_sequence: 0,
                anchor_root: [M31(2); 10],
                nullifier: nf,
                asset_id: M31(1),
                recipient_commitment: [M31(4); 10],
                change_commitment: [M31(5); 10],
                fee_amount: 0,
                fee_payout_token_account: [0u8; 32],
                delivery_digest: tdig,
            }),
        };
        assert!(parse_and_validate_submission(&make_body(&treq, &tcar, [255, 0, 0, 1]), &pol0).is_err());
        parse_and_validate_submission(&make_body(&treq, &tcar, [255, 0, 0, 0]), &pol0)
            .expect("valid zero-fee transfer submission");
    }

    fn unique_temp_dir(label: &str) -> PathBuf {
        let mut nonce = [0u8; 8];
        getrandom::fill(&mut nonce).unwrap();
        let d = std::env::temp_dir().join(format!(
            "aspis-v2-{label}-{}-{}",
            std::process::id(),
            hex_encode(&nonce)
        ));
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn r1_persistent_cosign_limiter_survives_restart_and_corrupt_state() {
        let tmp = unique_temp_dir("r1");
        let state_path = tmp.join("cosign-state").join("sponsor.json");
        let ata = Pubkey::new_from_array([0x44; 32]);
        let tiny_ata = Pubkey::new_from_array([0x45; 32]);

        // First process reserves and commits 110,000 under cap 200,000.
        let lim1 = CosignLimiter::new_persistent(50, 200_000, state_path.clone()).unwrap();
        let r1 = lim1
            .reserve_for_test(10_000_000, ata, 100_000, 1_000, 110_000)
            .expect("first reservation ok");
        r1.commit("sig_r1_1".into()).expect("commit ok");
        drop(lim1);

        // R6: state directory is 0o700 and state file is 0o600.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dm = fs::metadata(state_path.parent().unwrap())
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            let fm = fs::metadata(&state_path).unwrap().permissions().mode() & 0o777;
            assert_eq!(dm, 0o700, "cosign-state dir must be 0o700");
            assert_eq!(fm, 0o600, "cosign-state file must be 0o600");
        }

        // Second process (restart) reloads state and MUST block a second 110,000 request.
        let lim2 = CosignLimiter::new_persistent(50, 200_000, state_path.clone()).unwrap();
        assert_eq!(
            lim2.reserve_for_test(10_000_000, ata, 100_000, 1_000, 110_000)
                .err(),
            Some((429, "sponsor spend limit"))
        );

        // Tiny ATA reservation also persists across restart even under a huge cap.
        let tiny_path = tmp.join("cosign-state").join("tiny.json");
        let t1 = CosignLimiter::new_persistent(50, 10_000_000, tiny_path.clone()).unwrap();
        let rt = t1
            .reserve_for_test(10_000_000, tiny_ata, 1_000, 1_000, 110_000)
            .expect("tiny first ok");
        rt.commit("sig_tiny_1".into()).expect("tiny commit ok");
        drop(t1);
        let t2 = CosignLimiter::new_persistent(50, 10_000_000, tiny_path.clone()).unwrap();
        assert_eq!(
            t2.reserve_for_test(10_000_000, tiny_ata, 1_000, 1_000, 110_000)
                .err(),
            Some((429, "pending sponsored deposit consumes source token balance"))
        );

        // Uncommitted reservation rollback persists cleanly across restart.
        let rb_path = tmp.join("cosign-state").join("rb.json");
        let rb1 = CosignLimiter::new_persistent(50, 200_000, rb_path.clone()).unwrap();
        let r_uncommitted = rb1
            .reserve_for_test(10_000_000, ata, 100_000, 1_000, 110_000)
            .expect("uncommitted reserve ok");
        drop(r_uncommitted);
        drop(rb1);
        let rb2 = CosignLimiter::new_persistent(50, 200_000, rb_path).unwrap();
        let r_after = rb2
            .reserve_for_test(10_000_000, ata, 100_000, 1_000, 110_000)
            .expect("rolled-back budget available after restart");
        r_after.commit("sig_rb".into()).unwrap();

        // Corrupt state file fails closed.
        let bad_path = tmp.join("cosign-state").join("bad.json");
        fs::write(&bad_path, b"{corrupt").unwrap();
        assert!(CosignLimiter::new_persistent(50, 200_000, bad_path).is_err());

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r1_persistent_cosign_limiter_blocks_concurrent_replicas() {
        let tmp = unique_temp_dir("r1-conc");
        let state_path = tmp.join("cosign-state").join("shared.json");
        let ata = Pubkey::new_from_array([0x46; 32]);
        let n = 6usize;
        let barrier = Arc::new(std::sync::Barrier::new(n));
        let mut handles = Vec::new();
        for i in 0..n {
            let sp = state_path.clone();
            let b = barrier.clone();
            handles.push(thread::spawn(move || {
                let lim = CosignLimiter::new_persistent(50, 200_000, sp).unwrap();
                b.wait();
                let code = match lim.reserve_for_test(10_000_000, ata, 100_000, 1_000, 110_000) {
                    Ok(res) => {
                        res.commit(format!("sig_{i}")).unwrap();
                        200u16
                    }
                    Err((code, _)) => code,
                };
                code
            }));
        }
        let mut codes: Vec<u16> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        codes.sort();
        assert_eq!(codes, vec![200, 429, 429, 429, 429, 429]);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r2_orphan_sweep_retains_uncleaned_record_on_rpc_failure() {
        let tmp = unique_temp_dir("r2");
        let base_seed = [0x42u8; 32];
        let base_pk = pk_of(&SigningKey::from_bytes(&base_seed));
        let seed_str = "0102030405060708090a0b0c0d0e0f10".to_string();
        let upload = Pubkey::new_from_array([0x11; 32]);
        let verifier = Pubkey::new_from_array([0x22; 32]);
        let rec = RecoveryRecord {
            base_pk,
            base_seed,
            seed_str: seed_str.clone(),
            proof_pk: Pubkey::create_with_seed(&base_pk, &seed_str, &upload).unwrap(),
            vcheck_pk: Pubkey::create_with_seed(&base_pk, &seed_str, &verifier).unwrap(),
            upload,
            verifier,
            job_id: Some("r2job".into()),
        };
        let rec_file = tmp.join(format!("{base_pk}.base"));
        durable_write(&rec_file, &rec.encode_json()).unwrap();
        let cfg = Config {
            listen: "127.0.0.1:0".into(),
            rpc_url: "http://127.0.0.1:1".into(),
            funding: SigningKey::from_bytes(&[1u8; 32]),
            deposit_sponsor: None,
            allow_colocated_cosign: false,
            pool: Pubkey::new_from_array([1; 32]),
            mint: NATIVE_SOL_ASSET_MINT,
            registry: Pubkey::new_from_array([2; 32]),
            verifier,
            upload,
            payout_account: Pubkey::new_from_array([5; 32]),
            asset_id: 1,
            transfer_fee: 37,
            withdrawal_fee: 37,
            domain: DEFAULT_DOMAIN,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
            unit: 1_000_000,
            recovery_dir: tmp.clone(),
            max_in_flight: 4,
            submit_per_hour: 500,
            spend_lamports_per_hour: 10_000_000_000,
            facts_per_minute: FACTS_PER_MINUTE_DEFAULT,
            test_upload_delay_ms: 0,
            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,
            use_registry_v1: false,
            cors_allow_origin: None,
        };
        let board: Board = Arc::new(BoardStore::load(&tmp));
        let lim = Limiter::new(&cfg);
        let retained = sweep_orphan_staging(&cfg, &board, &lim, None);
        assert_eq!(retained, 1);
        assert!(rec_file.exists());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r3_post_finalization_crash_classified_settled() {
        let tmp = unique_temp_dir("r3");
        let status_dir = tmp.join("status");
        ensure_private_dir(&status_dir).unwrap();

        // Simulate SIGKILL right after Stage-3 verify finalised (before outcome written).
        let settled_crash = json!({
            "plan": [{"stage": "fund", "n": 1}, {"stage": "upload", "n": 19}, {"stage": "verify", "n": 1}],
            "txs": [{"stage": "verify", "sig": "abc", "state": "finalized", "cu": 1249338}],
            "outcome": null,
            "verify_cu": null,
            "return_data_sha256": null,
            "error": null,
            "closed_on_failure": false,
            "swept_lamports": null
        });
        durable_write(
            &status_dir.join("settled_job.json"),
            settled_crash.to_string().as_bytes(),
        )
        .unwrap();

        // Simulate SIGKILL mid-Stage-2 (no finalised verify tx).
        let upload_crash = json!({
            "plan": [{"stage": "fund", "n": 1}, {"stage": "upload", "n": 19}],
            "txs": [{"stage": "fund", "sig": "def", "state": "confirmed", "cu": null}],
            "outcome": null,
            "verify_cu": null,
            "return_data_sha256": null,
            "error": null,
            "closed_on_failure": false,
            "swept_lamports": null
        });
        durable_write(
            &status_dir.join("upload_job.json"),
            upload_crash.to_string().as_bytes(),
        )
        .unwrap();

        let board = BoardStore::load(&tmp);
        let mut s = board.get("settled_job").unwrap();
        assert_eq!(s.outcome.as_deref(), Some("settled"));
        assert_eq!(s.verify_cu, Some(1_249_338));
        assert!(!s.closed_on_failure);
        assert!(s.error.is_none());
        // Orphan sweep MUST preserve settled status and closed_on_failure = false.
        apply_sweep_status(&mut s, Some("close_sig"), 476_868_240, true);
        assert_eq!(s.outcome.as_deref(), Some("settled"));
        assert!(!s.closed_on_failure);
        assert_eq!(s.swept_lamports, Some(476_868_240));

        let mut u = board.get("upload_job").unwrap();
        assert_eq!(u.outcome.as_deref(), Some("unknown"));
        apply_sweep_status(&mut u, Some("close_sig"), 478_168_200, true);
        assert_eq!(u.outcome.as_deref(), Some("unknown"));
        assert!(u.closed_on_failure);
        assert_eq!(u.swept_lamports, Some(478_168_200));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r4_rate_limit_before_preflight_and_concurrency_cap() {
        let cfg = Config {
            listen: "127.0.0.1:0".into(),
            rpc_url: "http://127.0.0.1:1".into(),
            funding: SigningKey::from_bytes(&[1u8; 32]),
            deposit_sponsor: None,
            allow_colocated_cosign: false,
            pool: Pubkey::new_from_array([1; 32]),
            mint: NATIVE_SOL_ASSET_MINT,
            registry: Pubkey::new_from_array([2; 32]),
            verifier: Pubkey::new_from_array([3; 32]),
            upload: Pubkey::new_from_array([4; 32]),
            payout_account: Pubkey::new_from_array([5; 32]),
            asset_id: 1,
            transfer_fee: 37,
            withdrawal_fee: 37,
            domain: DEFAULT_DOMAIN,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
            unit: 1_000_000,
            recovery_dir: PathBuf::from("/tmp"),
            max_in_flight: 1,
            submit_per_hour: 1,
            spend_lamports_per_hour: 10_000_000_000,
            facts_per_minute: FACTS_PER_MINUTE_DEFAULT,
            test_upload_delay_ms: 0,
            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,
            use_registry_v1: false,
            cors_allow_origin: None,
        };
        let lim = Limiter::new(&cfg);
        // Preflight cap is max(2, max_in_flight * 2) = 2.
        let g1 = lim.enter_preflight().expect("first preflight admitted");
        let g2 = lim.enter_preflight().expect("second preflight admitted");
        assert_eq!(lim.enter_preflight().err(), Some((503, "busy")));
        drop(g1);
        drop(g2);
        let _g3 = lim.enter_preflight().expect("slot freed after drop");
        drop(_g3);

        // Once submit_per_hour is exhausted, enter_preflight rejects immediately with 429.
        lim.window.lock().unwrap().submits = 1;
        assert_eq!(lim.enter_preflight().err(), Some((429, "rate limit")));
    }

    #[cfg(unix)]
    #[test]
    fn r6_recovery_dir_and_status_dir_enforced_0700() {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let tmp = unique_temp_dir("r6");
        let rec = tmp.join("recovery");
        let st = rec.join("status");
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o775)
            .create(&st)
            .unwrap();
        fs::set_permissions(&rec, fs::Permissions::from_mode(0o775)).unwrap();
        fs::set_permissions(&st, fs::Permissions::from_mode(0o775)).unwrap();

        ensure_private_dir(&rec).unwrap();
        let _board = BoardStore::load(&rec);

        let rec_mode = fs::metadata(&rec).unwrap().permissions().mode() & 0o777;
        let st_mode = fs::metadata(&st).unwrap().permissions().mode() & 0o777;
        assert_eq!(rec_mode, 0o700, "recovery_dir must be 0o700");
        assert_eq!(st_mode, 0o700, "recovery_dir/status must be 0o700");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn f2_lane_leaf_reservation_blocks_concurrent_race_and_releases_on_drop_expiry_or_done() {
        use v2_wallet_service::{unix_time_ms, PENDING_SOURCE_TTL};
        let tmp = unique_temp_dir("f2");
        let state_path = tmp.join("cosign-state").join("f2.json");
        let ata1 = Pubkey::new_from_array([0x51; 32]);
        let ata2 = Pubkey::new_from_array([0x52; 32]);
        let ata3 = Pubkey::new_from_array([0x53; 32]);
        let t0 = unix_time_ms();
        let ttl_ms = PENDING_SOURCE_TTL.as_millis() as u64;
        let empty = std::collections::BTreeSet::new();

        // 1. Distinct ATAs competing for same (lane=0, leaf=1): first gets Ok, second gets 409.
        let lim1 = CosignLimiter::new_persistent(50, 50_000_000, state_path.clone()).unwrap();
        let r1 = lim1
            .reserve_with_lane_at_ms_for_test(10_000_000, ata1, 0, 1, 100_000, 1_000, 110_000, t0, &empty)
            .expect("first lane-leaf reservation admitted");
        assert_eq!(
            lim1.reserve_with_lane_at_ms_for_test(10_000_000, ata2, 0, 1, 100_000, 1_000, 110_000, t0, &empty)
                .err(),
            Some((409, "lane leaf index already has a pending sponsored deposit; retry"))
        );
        // Different lane (lane=1, leaf=1) and different leaf (lane=0, leaf=2) succeed concurrently.
        let r_other_lane = lim1
            .reserve_with_lane_at_ms_for_test(10_000_000, ata2, 1, 1, 100_000, 1_000, 110_000, t0, &empty)
            .expect("distinct lane admitted");
        let r_other_leaf = lim1
            .reserve_with_lane_at_ms_for_test(10_000_000, ata3, 0, 2, 100_000, 1_000, 110_000, t0, &empty)
            .expect("distinct leaf admitted");
        // Drop rolls back uncommitted slot immediately.
        drop(r_other_leaf);
        let r_reclaim = lim1
            .reserve_with_lane_at_ms_for_test(10_000_000, ata3, 0, 2, 100_000, 1_000, 110_000, t0, &empty)
            .expect("rolled-back slot re-reservable");
        r1.commit("sig_lane0_leaf1".into()).unwrap();
        r_other_lane.commit("sig_lane1_leaf1".into()).unwrap();
        r_reclaim.commit("sig_lane0_leaf2".into()).unwrap();
        drop(lim1);

        // 2. Restart persists (lane=0, leaf=1) reservation and blocks before expiry.
        let lim2 = CosignLimiter::new_persistent(50, 50_000_000, state_path.clone()).unwrap();
        assert_eq!(
            lim2.reserve_with_lane_at_ms_for_test(10_000_000, ata2, 0, 1, 100_000, 1_000, 110_000, t0 + ttl_ms - 1, &empty)
                .err(),
            Some((409, "lane leaf index already has a pending sponsored deposit; retry"))
        );
        // 3. Finalised/failed signature releases the slot immediately before TTL.
        let mut done = std::collections::BTreeSet::new();
        done.insert("sig_lane0_leaf1".to_string());
        let r_after_done = lim2
            .reserve_with_lane_at_ms_for_test(10_000_000, ata2, 0, 1, 100_000, 1_000, 110_000, t0 + 1000, &done)
            .expect("done sig releases lane leaf");
        r_after_done.commit("sig_lane0_leaf1_retry".into()).unwrap();

        // 4. Expiry past PENDING_SOURCE_TTL releases the slot.
        let r_after_ttl = lim2
            .reserve_with_lane_at_ms_for_test(10_000_000, ata3, 0, 1, 100_000, 1_000, 110_000, t0 + 1000 + ttl_ms, &empty)
            .expect("expired slot released");
        r_after_ttl.commit("sig_lane0_leaf1_ttl".into()).unwrap();
        drop(lim2);

        // 5. Concurrent barrier across 6 distinct ATAs racing for (lane=3, leaf=7): exactly [200, 409 x 5].
        let conc_path = tmp.join("cosign-state").join("f2-conc.json");
        let n = 6usize;
        let barrier = Arc::new(std::sync::Barrier::new(n));
        let mut handles = Vec::new();
        for i in 0..n {
            let sp = conc_path.clone();
            let b = barrier.clone();
            handles.push(thread::spawn(move || {
                let lim = CosignLimiter::new_persistent(50, 50_000_000, sp).unwrap();
                let ata = Pubkey::new_from_array([0x60 + i as u8; 32]);
                let empty_local = std::collections::BTreeSet::new();
                b.wait();
                let code = match lim.reserve_with_lane_at_ms_for_test(10_000_000, ata, 3, 7, 100_000, 1_000, 110_000, unix_time_ms(), &empty_local) {
                    Ok(res) => {
                        res.commit(format!("sig_f2_{i}")).unwrap();
                        200u16
                    }
                    Err((code, _)) => code,
                };
                code
            }));
        }
        let mut codes: Vec<u16> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        codes.sort();
        assert_eq!(codes, vec![200, 409, 409, 409, 409, 409]);

        // 6. Backward compatibility: pre-F2 v1 JSON lacking pending_lane_leaves still loads cleanly.
        let legacy_path = tmp.join("cosign-state").join("legacy.json");
        fs::write(
            &legacy_path,
            json!({
                "version": 1,
                "window_start_ms": t0,
                "cosigns": 1,
                "start_sponsor_total": 10_000_000u64,
                "committed_lamports": 110_000u64,
                "pending_sources": {}
            })
            .to_string(),
        )
        .unwrap();
        let lim_legacy = CosignLimiter::new_persistent(50, 50_000_000, legacy_path).unwrap();
        let r_leg = lim_legacy
            .reserve_with_lane_at_ms_for_test(10_000_000, ata1, 0, 0, 100_000, 1_000, 110_000, t0, &empty)
            .expect("legacy state loads cleanly");
        r_leg.commit("sig_leg".into()).unwrap();

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn relayer_submit_window_persists_across_restart_and_fails_closed_on_corrupt() {
        let tmp = unique_temp_dir("submit-window");
        let rec = tmp.join("recovery");
        let state_path = rec.join("submit-window.json");
        let cfg = Config {
            listen: "127.0.0.1:0".into(),
            rpc_url: "http://127.0.0.1:1".into(),
            funding: SigningKey::from_bytes(&[9u8; 32]),
            deposit_sponsor: None,
            allow_colocated_cosign: false,
            pool: Pubkey::new_from_array([1; 32]),
            mint: NATIVE_SOL_ASSET_MINT,
            registry: Pubkey::new_from_array([2; 32]),
            verifier: Pubkey::new_from_array([3; 32]),
            upload: Pubkey::new_from_array([4; 32]),
            payout_account: Pubkey::new_from_array([5; 32]),
            asset_id: 1,
            transfer_fee: 37,
            withdrawal_fee: 37,
            domain: DEFAULT_DOMAIN,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
            unit: 1_000_000,
            recovery_dir: rec.clone(),
            max_in_flight: 1,
            submit_per_hour: 1,
            spend_lamports_per_hour: 10_000_000_000,
            facts_per_minute: FACTS_PER_MINUTE_DEFAULT,
            test_upload_delay_ms: 0,
            prepared_session_ttl: PREPARED_SESSION_TTL_DEFAULT,
            use_registry_v1: false,
            cors_allow_origin: None,
        };

        let lim1 = Limiter::new_persistent(&cfg, state_path.clone()).unwrap();
        let now = unix_time_ms();
        lim1.save_window_locked(&LimitWindow {
            window_start_ms: now,
            submits: 1,
            start_funding_total: Some(500_000_000),
        })
        .unwrap();
        drop(lim1);

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dir_mode = fs::metadata(&rec).unwrap().permissions().mode() & 0o777;
            let file_mode = fs::metadata(&state_path).unwrap().permissions().mode() & 0o777;
            assert_eq!(dir_mode, 0o700);
            assert_eq!(file_mode, 0o600);
        }

        // Restart reloads exhausted submit_per_hour=1 window and rejects immediately with 429.
        let lim2 = Limiter::new_persistent(&cfg, state_path.clone()).unwrap();
        assert_eq!(lim2.enter_preflight().err(), Some((429, "rate limit")));

        // Expired window resets cleanly.
        let reloaded = lim2
            .load_window_locked(now + SUBMIT_WINDOW_HOUR_MS)
            .unwrap();
        assert_eq!(reloaded.submits, 0);
        assert_eq!(reloaded.start_funding_total, None);
        drop(lim2);

        // Corrupt state fails closed at startup.
        fs::write(&state_path, b"{not json").unwrap();
        assert!(Limiter::new_persistent(&cfg, state_path.clone()).is_err());

        // Unsupported version fails closed at startup.
        fs::write(
            &state_path,
            json!({"version": 99, "window_start_ms": now, "submits": 0}).to_string(),
        )
        .unwrap();
        assert!(Limiter::new_persistent(&cfg, state_path).is_err());

        let _ = fs::remove_dir_all(&tmp);
    }

    mod parallel_upload_tests {
        use super::*;
        use ed25519_dalek::Verifier as _;
        use solana_transaction_v1::versioned::VersionedTransaction;
        use std::collections::{BTreeMap, BTreeSet};
        use std::sync::atomic::AtomicBool;

        struct DecodedWrite {
            sig: String,
            blockhash: [u8; 32],
            seed: String,
            offset: u32,
            bytes: Vec<u8>,
        }

        fn decode_and_verify_write(
            encoded_b64: &str,
            expected_base_pk: Pubkey,
            expected_proof_pk: Pubkey,
            expected_upload_prog: Pubkey,
        ) -> Result<DecodedWrite, String> {
            let raw = STANDARD
                .decode(encoded_b64)
                .map_err(|e| format!("b64: {e}"))?;
            let tx: VersionedTransaction =
                wincode::deserialize(&raw).map_err(|e| format!("wincode: {e}"))?;
            if tx.signatures.len() != 1 {
                return Err(format!("expected 1 signature, got {}", tx.signatures.len()));
            }
            let sig_bytes: [u8; 64] = tx.signatures[0]
                .as_ref()
                .try_into()
                .map_err(|_| "sig len")?;
            let msg_bytes = tx.message.serialize();
            let vk = ed25519_dalek::VerifyingKey::from_bytes(&expected_base_pk.to_bytes())
                .map_err(|e| format!("vk: {e}"))?;
            let ed_sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
            vk.verify(&msg_bytes, &ed_sig)
                .map_err(|e| format!("ed25519 verify: {e}"))?;

            let keys = tx.message.static_account_keys();
            let ixs = tx.message.instructions();
            if ixs.len() != 1 {
                return Err(format!("expected 1 ix, got {}", ixs.len()));
            }
            let ix = &ixs[0];
            if keys[ix.program_id_index as usize].to_bytes() != expected_upload_prog.to_bytes() {
                return Err("wrong upload program id".into());
            }
            if ix.accounts.len() != 2
                || keys[ix.accounts[0] as usize].to_bytes() != expected_proof_pk.to_bytes()
                || keys[ix.accounts[1] as usize].to_bytes() != expected_base_pk.to_bytes()
            {
                return Err("wrong upload accounts".into());
            }
            let d = &ix.data;
            if d.len() < 7 || d[0] != 1u8 {
                return Err("bad write tag".into());
            }
            let slen = d[1] as usize;
            if d.len() < 2 + slen + 4 + 1 {
                return Err("short write payload".into());
            }
            let seed = std::str::from_utf8(&d[2..2 + slen])
                .map_err(|_| "bad utf8 seed")?
                .to_string();
            let off_start = 2 + slen;
            let offset = u32::from_le_bytes(d[off_start..off_start + 4].try_into().unwrap());
            let bytes = d[off_start + 4..].to_vec();
            let blockhash = tx.message.recent_blockhash().to_bytes();
            Ok(DecodedWrite {
                sig: encode_base58(&sig_bytes),
                blockhash,
                seed,
                offset,
                bytes,
            })
        }

        struct MockUploadRpc {
            base_pk: Pubkey,
            proof_pk: Pubkey,
            upload_prog: Pubkey,
            seed_str: String,
            blockhashes: Vec<[u8; 32]>,
            bh_calls: AtomicUsize,
            send_calls: AtomicUsize,
            in_flight_sends: AtomicUsize,
            peak_concurrency: AtomicUsize,
            send_delay: Duration,
            poll_calls: AtomicUsize,
            /// For each chunk index, the poll wave (1-based) on which its status becomes confirmed.
            confirm_wave: BTreeMap<usize, usize>,
            /// Chunk index dropped silently (returns Ok(sig), never confirms, never writes) on round 1.
            drop_silent_chunk_round1: Option<usize>,
            /// Chunk index whose sendTransaction returns Err on round 1.
            fail_send_chunk_round1: Option<usize>,
            /// Chunk index dropped on EVERY round (for bounded-retry exhaustion test).
            drop_always_chunk: Option<usize>,
            /// Optional byte corruption `(offset, xor_mask)` injected into account read-back.
            corrupt_byte: Option<(usize, u8)>,
            state: Mutex<MockUploadState>,
        }

        struct MockUploadState {
            account: Vec<u8>,
            sent_by_sig: BTreeMap<String, (usize, usize, [u8; 32])>, // sig -> (chunk_idx, round_for_chunk, bh)
            chunk_attempts: BTreeMap<usize, usize>,
            written_chunks: BTreeSet<usize>,
            readback_calls: usize,
        }

        impl MockUploadRpc {
            fn new(
                base_pk: Pubkey,
                proof_pk: Pubkey,
                upload_prog: Pubkey,
                seed_str: String,
                blob_len: usize,
                blockhashes: Vec<[u8; 32]>,
            ) -> Self {
                Self {
                    base_pk,
                    proof_pk,
                    upload_prog,
                    seed_str,
                    blockhashes,
                    bh_calls: AtomicUsize::new(0),
                    send_calls: AtomicUsize::new(0),
                    in_flight_sends: AtomicUsize::new(0),
                    peak_concurrency: AtomicUsize::new(0),
                    send_delay: Duration::ZERO,
                    poll_calls: AtomicUsize::new(0),
                    confirm_wave: BTreeMap::new(),
                    drop_silent_chunk_round1: None,
                    fail_send_chunk_round1: None,
                    drop_always_chunk: None,
                    corrupt_byte: None,
                    state: Mutex::new(MockUploadState {
                        account: vec![0u8; blob_len],
                        sent_by_sig: BTreeMap::new(),
                        chunk_attempts: BTreeMap::new(),
                        written_chunks: BTreeSet::new(),
                        readback_calls: 0,
                    }),
                }
            }
        }

        impl UploadRpc for MockUploadRpc {
            fn get_blockhash(&self) -> Result<[u8; 32], String> {
                let n = self.bh_calls.fetch_add(1, Ordering::SeqCst);
                let idx = n.min(self.blockhashes.len() - 1);
                Ok(self.blockhashes[idx])
            }

            fn send_tx(&self, encoded_b64: &str) -> Result<String, String> {
                let now = self.in_flight_sends.fetch_add(1, Ordering::SeqCst) + 1;
                let mut prev = self.peak_concurrency.load(Ordering::SeqCst);
                while now > prev {
                    match self.peak_concurrency.compare_exchange(
                        prev,
                        now,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                    ) {
                        Ok(_) => break,
                        Err(actual) => prev = actual,
                    }
                }
                if !self.send_delay.is_zero() {
                    thread::sleep(self.send_delay);
                }
                self.in_flight_sends.fetch_sub(1, Ordering::SeqCst);
                self.send_calls.fetch_add(1, Ordering::SeqCst);

                let dw = decode_and_verify_write(
                    encoded_b64,
                    self.base_pk,
                    self.proof_pk,
                    self.upload_prog,
                )?;
                assert_eq!(dw.seed, self.seed_str);
                let chunk_idx = (dw.offset as usize) / UPLOAD_WRITE_CHUNK;
                assert_eq!((chunk_idx * UPLOAD_WRITE_CHUNK) as u32, dw.offset);

                let mut st = self.state.lock().unwrap();
                let attempt = {
                    let e = st.chunk_attempts.entry(chunk_idx).or_insert(0);
                    *e += 1;
                    *e
                };
                if self.fail_send_chunk_round1 == Some(chunk_idx) && attempt == 1 {
                    return Err("simulated HTTP 429 rate limit".into());
                }
                st.sent_by_sig
                    .insert(dw.sig.clone(), (chunk_idx, attempt, dw.blockhash));
                let dropped = self.drop_always_chunk == Some(chunk_idx)
                    || (self.drop_silent_chunk_round1 == Some(chunk_idx) && attempt == 1);
                if !dropped {
                    let start = dw.offset as usize;
                    let end = start + dw.bytes.len();
                    st.account[start..end].copy_from_slice(&dw.bytes);
                    st.written_chunks.insert(chunk_idx);
                }
                Ok(dw.sig)
            }

            fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String> {
                let wave = self.poll_calls.fetch_add(1, Ordering::SeqCst) + 1;
                let st = self.state.lock().unwrap();
                let mut out = Vec::with_capacity(sigs.len());
                for sig in sigs {
                    let Some(&(chunk_idx, attempt, _)) = st.sent_by_sig.get(sig) else {
                        out.push(Value::Null);
                        continue;
                    };
                    let dropped = self.drop_always_chunk == Some(chunk_idx)
                        || (self.drop_silent_chunk_round1 == Some(chunk_idx) && attempt == 1);
                    if dropped {
                        out.push(Value::Null);
                        continue;
                    }
                    let need_wave = self.confirm_wave.get(&chunk_idx).copied().unwrap_or(1);
                    if wave >= need_wave {
                        out.push(json!({
                            "slot": 100 + wave as u64,
                            "confirmations": null,
                            "err": null,
                            "confirmationStatus": "confirmed",
                        }));
                    } else {
                        out.push(Value::Null);
                    }
                }
                Ok(out)
            }

            fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String> {
                assert_eq!(*pk, self.proof_pk);
                let mut st = self.state.lock().unwrap();
                st.readback_calls += 1;
                let mut data = st.account.clone();
                if let Some((off, mask)) = self.corrupt_byte {
                    data[off] ^= mask;
                }
                Ok(json!({
                    "context": {"slot": 200},
                    "value": {
                        "owner": self.upload_prog.to_string(),
                        "lamports": 1_000_000,
                        "data": [STANDARD.encode(&data), "base64"],
                        "executable": false,
                    }
                }))
            }
        }

        fn sample_blob() -> Vec<u8> {
            let n = TREE_STATE_24_BYTES + PROOF_BYTES; // 66,220 B -> 19 chunks
            (0..n).map(|i| ((i * 131 + 17) & 0xff) as u8).collect()
        }

        fn test_opts() -> ParallelUploadOptions {
            ParallelUploadOptions {
                max_concurrency: 19,
                max_rounds: 3,
                confirm_timeout: Duration::from_millis(80),
                poll_interval: Duration::from_millis(10),
                retry_backoff: Duration::from_millis(10),
                readback_retries: 0,
                readback_retry_delay: Duration::ZERO,
            }
        }

        #[test]
        fn parallel_upload_out_of_order_confirmation_and_journal_entries() {
            let blob = sample_blob();
            assert_eq!(blob.len().div_ceil(UPLOAD_WRITE_CHUNK), 19);
            let base_kp = SigningKey::from_bytes(&[0x33; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x44; 32]);
            let seed_str = "aabbccddeeff00112233445566778899".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x11u8; 32];

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1],
            );
            rpc.send_delay = Duration::from_millis(15);
            // Deliberately confirm chunks out of order across 3 waves:
            // wave 1: [18, 12, 5, 0, 14]
            // wave 2: [17, 11, 3, 8, 1, 15, 6]
            // wave 3: [16, 10, 4, 9, 2, 13, 7]
            for &i in &[18, 12, 5, 0, 14] {
                rpc.confirm_wave.insert(i, 1);
            }
            for &i in &[17, 11, 3, 8, 1, 15, 6] {
                rpc.confirm_wave.insert(i, 2);
            }
            for &i in &[16, 10, 4, 9, 2, 13, 7] {
                rpc.confirm_wave.insert(i, 3);
            }

            let tmp = unique_temp_dir("parupload-ooo");
            let board: Board = Arc::new(BoardStore::load(&tmp));
            board.insert("job-ooo", Progress::default());

            let receipts = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |batch| record_confirmed_chunks(&board, "job-ooo", batch),
            )
            .expect("parallel upload should succeed");

            assert_eq!(receipts.len(), 19);
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 1, "one recent blockhash");
            assert_eq!(rpc.send_calls.load(Ordering::SeqCst), 19, "exactly 19 sends");
            assert!(
                rpc.peak_concurrency.load(Ordering::SeqCst) >= 4,
                "expected concurrent sends, peak was {}",
                rpc.peak_concurrency.load(Ordering::SeqCst)
            );
            assert_eq!(rpc.state.lock().unwrap().readback_calls, 1);

            // Reload durable journal from disk and verify every chunk entry under out-of-order confirmation.
            let reloaded = BoardStore::load(&tmp);
            let prog = reloaded.get("job-ooo").expect("reloaded progress");
            assert_eq!(prog.txs.len(), 19);
            let st = rpc.state.lock().unwrap();
            let mut seen_chunks = BTreeSet::new();
            let mut order = Vec::new();
            for row in &prog.txs {
                assert_eq!(row["stage"].as_str(), Some("upload"));
                assert_eq!(row["state"].as_str(), Some("confirmed"));
                let chunk = row["chunk"].as_u64().unwrap() as usize;
                let offset = row["offset"].as_u64().unwrap() as u32;
                let attempt = row["attempt"].as_u64().unwrap() as usize;
                let sig = row["sig"].as_str().unwrap();
                assert_eq!(offset, (chunk * UPLOAD_WRITE_CHUNK) as u32);
                assert_eq!(attempt, 1);
                let &(recorded_chunk, recorded_attempt, recorded_bh) =
                    st.sent_by_sig.get(sig).expect("sig recorded by mock");
                assert_eq!(recorded_chunk, chunk);
                assert_eq!(recorded_attempt, 1);
                assert_eq!(recorded_bh, bh1);
                assert!(seen_chunks.insert(chunk), "duplicate chunk {chunk} in journal");
                order.push(chunk);
            }
            assert_eq!(seen_chunks.len(), 19);
            // Wave 1 chunks (e.g. 18) must appear before wave 3 chunks (e.g. 7).
            let pos_18 = order.iter().position(|&c| c == 18).unwrap();
            let pos_7 = order.iter().position(|&c| c == 7).unwrap();
            assert!(pos_18 < pos_7, "expected out-of-order confirmation recorded: {order:?}");
            let _ = fs::remove_dir_all(&tmp);
        }

        #[test]
        fn parallel_upload_resends_only_dropped_chunk_with_fresh_blockhash() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x55; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x66; 32]);
            let seed_str = "0123456789abcdef0123456789abcdef".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x21u8; 32];
            let bh2 = [0x22u8; 32];

            // Subcase A: chunk 7 silently dropped after sendTransaction in round 1.
            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1, bh2],
            );
            rpc.drop_silent_chunk_round1 = Some(7);

            let tmp = unique_temp_dir("parupload-drop");
            let board: Board = Arc::new(BoardStore::load(&tmp));
            board.insert("job-drop", Progress::default());

            let receipts = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |batch| record_confirmed_chunks(&board, "job-drop", batch),
            )
            .expect("resend of dropped chunk should succeed");

            assert_eq!(receipts.len(), 19);
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 2, "fresh blockhash on retry");
            assert_eq!(
                rpc.send_calls.load(Ordering::SeqCst),
                20,
                "19 initial sends + 1 resend of dropped chunk only"
            );
            let st = rpc.state.lock().unwrap();
            assert_eq!(st.chunk_attempts.get(&7), Some(&2));
            for i in 0..19 {
                if i != 7 {
                    assert_eq!(st.chunk_attempts.get(&i), Some(&1), "chunk {i} resent unnecessarily");
                }
            }
            // Verify durable journal contains exactly 19 entries and chunk 7 has round-2 sig/bh2.
            let reloaded = BoardStore::load(&tmp);
            let prog = reloaded.get("job-drop").unwrap();
            assert_eq!(prog.txs.len(), 19);
            let row7 = prog
                .txs
                .iter()
                .find(|r| r["chunk"].as_u64() == Some(7))
                .expect("chunk 7 in journal");
            assert_eq!(row7["attempt"].as_u64(), Some(2));
            let sig7 = row7["sig"].as_str().unwrap();
            let &(_, att7, bh_used7) = st.sent_by_sig.get(sig7).unwrap();
            assert_eq!(att7, 2);
            assert_eq!(bh_used7, bh2);
            drop(st);
            let _ = fs::remove_dir_all(&tmp);

            // Subcase B: chunk 13 fails directly on sendTransaction (e.g. HTTP 429) in round 1.
            let mut rpc_err = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1, bh2],
            );
            rpc_err.fail_send_chunk_round1 = Some(13);
            let receipts_b = stage_proof_parallel(
                &rpc_err,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            )
            .expect("send error on one chunk should retry cleanly");
            assert_eq!(receipts_b.len(), 19);
            assert_eq!(rpc_err.bh_calls.load(Ordering::SeqCst), 2);
            assert_eq!(rpc_err.send_calls.load(Ordering::SeqCst), 20);
            assert_eq!(receipts_b[13].attempt, 2);
        }

        #[test]
        fn parallel_upload_catches_corrupted_chunk_on_readback_and_aborts() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x77; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x88; 32]);
            let seed_str = "fedcba9876543210fedcba9876543210".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x31u8; 32];

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1],
            );
            // Flip one byte inside chunk 11 (offset 11 * 3600 + 42 = 39,642).
            let corrupt_off = 11 * UPLOAD_WRITE_CHUNK + 42;
            rpc.corrupt_byte = Some((corrupt_off, 0x01));

            let verify_called = AtomicBool::new(false);
            let cleanup_called = AtomicBool::new(false);
            let stage_res = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            );
            if stage_res.is_ok() {
                verify_called.store(true, Ordering::SeqCst);
            } else {
                cleanup_called.store(true, Ordering::SeqCst);
            }
            let err = stage_res.expect_err("corrupted staging account must be rejected");
            assert!(
                err.contains("staging read-back mismatch") && err.contains(&format!("offset {corrupt_off}")),
                "unexpected read-back error: {err}"
            );
            assert!(!verify_called.load(Ordering::SeqCst), "verify must not run on mismatch");
            assert!(cleanup_called.load(Ordering::SeqCst), "cleanup must run on mismatch");
        }

        #[test]
        fn parallel_upload_bounded_retries_exhausted_fails_cleanly() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x99; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0xaa; 32]);
            let seed_str = "11223344556677889900aabbccddeeff".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![[0x41u8; 32], [0x42u8; 32], [0x43u8; 32]],
            );
            rpc.drop_always_chunk = Some(3);
            let err = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            )
            .expect_err("persistently dropped chunk must fail after max_rounds");
            assert!(err.contains("1/19 chunks unconfirmed"), "unexpected err: {err}");
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 3);
            assert_eq!(rpc.send_calls.load(Ordering::SeqCst), 21); // 19 + 1 + 1
            assert_eq!(rpc.state.lock().unwrap().readback_calls, 0);
        }
    }

    mod fastpay_tests {
        use super::*;

        #[test]
        fn status_long_poll_wakes_immediately_on_outcome() {
            let dir = unique_temp_dir("fastpay-longpoll");
            let board = Arc::new(BoardStore::load(&dir));
            board.insert("job-lp", Progress::default());
            let b2 = Arc::clone(&board);
            let handle = thread::spawn(move || {
                thread::sleep(Duration::from_millis(35));
                b2.update("job-lp", |p| {
                    p.txs.push(json!({"stage": "verify", "sig": "sig-lp", "state": "confirmed", "cu": 1240000}));
                    p.outcome = Some("settled".into());
                    p.verify_cu = Some(1240000);
                });
            });
            let t0 = Instant::now();
            let prog = board
                .wait_for_update("job-lp", Some(0), Duration::from_secs(5))
                .expect("job exists");
            let elapsed = t0.elapsed();
            handle.join().unwrap();
            assert_eq!(prog.outcome.as_deref(), Some("settled"));
            assert_eq!(prog.verify_cu, Some(1240000));
            assert!(elapsed < Duration::from_secs(1), "long-poll did not wake promptly: {elapsed:?}");
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn confirmed_verify_recovers_as_settled_after_restart() {
            let dir = unique_temp_dir("fastpay-r3-confirmed");
            {
                let board = BoardStore::load(&dir);
                board.insert("job-r3c", Progress::default());
                board.update("job-r3c", |p| {
                    p.txs.push(json!({"stage": "verify", "sig": "sig-c", "state": "confirmed", "cu": 1245678}));
                });
            }
            let reloaded = BoardStore::load(&dir);
            let p = reloaded.get("job-r3c").expect("reloaded job");
            assert_eq!(p.outcome.as_deref(), Some("settled"));
            assert_eq!(p.verify_cu, Some(1245678));
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn prepared_session_store_claim_and_ttl_expiry() {
            let dir = unique_temp_dir("fastpay-prep-store");
            let store = PreparedSessionStore::new(Duration::from_millis(40));
            let base_seed = [0x22u8; 32];
            let base_kp = SigningKey::from_bytes(&base_seed);
            let base_pk = pk_of(&base_kp);
            let s1 = Arc::new(PreparedSession {
                session_id: "sess1".into(),
                base_seed,
                base_pk,
                seed_str: "aabbccdd".into(),
                proof_pk: Pubkey::new_unique(),
                vcheck_pk: Pubkey::new_unique(),
                recovery_file: dir.join("sess1.base"),
                created_at: Instant::now(),
                claimed: AtomicBool::new(false),
                stage1: Mutex::new(PreparedStage1::Ready { open_sig: "open1".into() }),
                stage1_cv: Condvar::new(),
            });
            store.insert(Arc::clone(&s1));
            assert!(store.contains_base_pk(&base_pk));
            // Single-use claim succeeds once and refuses a second claim.
            // While the `PreparedLease` is alive, `contains_base_pk` remains true so
            // `sweep_orphan_staging` cannot race the in-flight payment or cleanup thread.
            let taken = store.take("sess1").expect("first claim");
            assert_eq!(taken.wait_stage1(Duration::from_millis(100)).unwrap(), "open1");
            assert!(store.take("sess1").is_none());
            assert!(store.contains_base_pk(&base_pk));
            drop(taken);
            assert!(!store.contains_base_pk(&base_pk));

            // Unclaimed session (simulating client crash between /prepare and /submit/async) expires cleanly.
            let base_pk2 = Pubkey::new_unique();
            let s2 = Arc::new(PreparedSession {
                session_id: "sess2".into(),
                base_seed: [0x33u8; 32],
                base_pk: base_pk2,
                seed_str: "eeff0011".into(),
                proof_pk: Pubkey::new_unique(),
                vcheck_pk: Pubkey::new_unique(),
                recovery_file: dir.join("sess2.base"),
                created_at: Instant::now(),
                claimed: AtomicBool::new(false),
                stage1: Mutex::new(PreparedStage1::Ready { open_sig: "open2".into() }),
                stage1_cv: Condvar::new(),
            });
            store.insert(s2);
            assert!(store.take_expired().is_empty());
            thread::sleep(Duration::from_millis(55));
            let exp = store.take_expired();
            assert_eq!(exp.len(), 1);
            assert_eq!(exp[0].session_id, "sess2");
            assert!(store.take("sess2").is_none());
            let _ = fs::remove_dir_all(&dir);
        }

        #[test]
        fn blockhash_cache_reuses_within_ttl_and_invalidates() {
            let ep = "http://mock-bh-cache.local";
            let bh1 = [0x77u8; 32];
            {
                let mut g = blockhash_cache().lock().unwrap();
                g.insert(ep.to_string(), (bh1, Instant::now()));
            }
            assert_eq!(get_blockhash_cached(ep, false).unwrap(), bh1);
            invalidate_blockhash(ep);
            assert!(!blockhash_cache().lock().unwrap().contains_key(ep));
        }

        #[test]
        fn parse_query_param_extracts_session_and_wait_ms() {
            assert_eq!(parse_query_param("session=abcd1234", "session"), Some("abcd1234"));
            assert_eq!(parse_query_param("wait_ms=5000&after_txs=3", "wait_ms"), Some("5000"));
            assert_eq!(parse_query_param("wait_ms=5000&after_txs=3", "after_txs"), Some("3"));
            assert_eq!(parse_query_param("session=", "session"), None);
            assert_eq!(parse_query_param("", "session"), None);
        }
    }
}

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

//! Aspis V2 width-24 Rust CLI wallet (`cli_wallet_v2`) with encrypted
//! identity (`identity.enc`, `ASID` v1) and witness/note store
//! (`witness-store.enc`, `ASW3` v1) plus browser-compatible two-phase
//! intent-logged durable nonce reservation (`nonces.v2.bin` + `nonces.pending`).
//!
//! Built as a standalone crate under `docs/v2-128/cli-wallet/` calling the
//! pinned `v2-browser-wallet`, `aspis-pool`, `aspis-pq-notes`, `aspis-prover`,
//! `aspis-r1-cost-probe`, `aspis-statement`, and `aspis-core` APIs directly.
//! No translated or pinned source file is modified.
//!
//! Commands:
//! - `init`         Create a `0o700` store with encrypted identity, witness store, and nonce logs.
//! - `address`      Verify encrypted stores offline and print public `aspis1...` PQ address.
//! - `balance`      Verify encrypted stores offline and print classified balance summary.
//! - `scan`         Incrementally scan finalized Pool transactions, authenticate all 8 lanes
//!                  and bulk B1 nullifier markers, decrypt X-Wing/symmetric notes, verify lane
//!                  counts and recomputed roots, and atomically rewrite `witness-store.enc`.
//! - `deposit`      Build, sign (optionally cosign for SPL), submit, and finalize `AS2D` v2.
//! - `transfer`     Prove a private X-Wing transfer (`ASQ2` + `ASC8` v2) via `relayer_v2`.
//! - `withdraw`     Prove a public withdrawal (`ASQ2`) via `relayer_v2`, verify delta, cache change.
//! - `nonce-status` Audit `nonces.v2.bin`, replay any complete `nonces.pending` intent, print counts.
//! - `rekey`        Re-encrypt `identity.enc` under a new passphrase or store-key file.
//!
//! Security rules:
//! - Never prints `rpc_url` (supports `--rpc @path`), passphrases, store keys, spending keys,
//!   `change_key`, `xwing_seed`, `change_salt`, proving `seed`, or `payer` key bytes.
//! - Reserves `(SHA-256(public_statement), seed)` in `nonces.v2.bin` via `nonces.pending`
//!   with `fsync` before every prover attempt and fails closed on any I/O, corruption,
//!   conflict, or duplicate-reservation error.
//! - Encrypts `identity.enc` and `witness-store.enc` at rest with the browser wallet's
//!   `opfs_seal_bytes` (`ChaCha20-Poly1305` + nonce-salted `HKDF-SHA256`), binding
//!   `(owner, pool, mint)` in AEAD associated data.

mod store;

use aspis_core::digest::LegacyHashFn;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_BYTES,
    NULLIFIER_MARKER_24_MAGIC, POOL_V24_DEPOSIT_HEADER_BYTES, POOL_V24_DEPOSIT_MAGIC,
    W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_pair_forest_lane_address, pool_v1_root_page_address, LEGACY_SPL_TOKEN_PROGRAM_ID,
    NATIVE_SOL_ASSET_MINT, NATIVE_SOL_TOKEN_PROGRAM_ID,
};
use aspis_pq_notes::{
    derive_change_key_from_account_seed, derive_xwing_key_from_account_seed, AccountSeed,
    ChangeNoteKey, XWingDecapsulationKey,
};
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_nonce_store;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestLaneState24, PairForestTerminalRequest24,
    PaymentPublic24, LANE_ACCOUNT_24_BYTES, MAGIC_REQUEST_24, PAIR_CAPACITY_24,
    ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, VersionedMessage},
    pubkey::Pubkey,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    sync::{Arc, Mutex},
    thread,
    time::{Duration, Instant},
};
use store::{
    ensure_private_dir, file_lock, load_identity_encrypted, load_witness_store,
    save_identity_encrypted, save_witness_store, DurableNonceStore, UnlockSecret,
    DEFAULT_PBKDF2_ROUNDS,
};
use v2_browser_wallet::{
    balance_summary_v2::summarize_balance_24_with_skipped,
    envelope_v2::{
        decode_carrier_24, encrypt_change_note_24, opfs_open_bytes, opfs_seal_bytes,
        scan_note_24_resilient, NoteContext24, ScanPayloadOutcome24,
    },
    local_payment_v2::{
        dg24, forest24, hex, prepare_24, read_all_8_lanes_24, root_and_path_24, unhex, unhex_fixed,
        verify_settlement_24, Deployment24, ReadRpc24, DEFAULT_DOMAIN,
    },
    note_format_v2::{
        compute_note_commitment_24, construct_transfer_outputs_24, construct_withdrawal_change_24,
        derive_deposit_salt_24, derive_identity_key_24, derive_note_nullifier_24,
        note_matches_spending_key_24, owner_key_from_nullifier_key_24, NoteOpening24,
        DIGEST24_BYTES,
    },
    pq_address_v2::PqAddressV2,
    received_v2::{ReceivedNoteBook24, ReceivedNoteEntry24},
};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

const IDENTITY_FILE: &str = "identity.enc";
const WITNESS_FILE: &str = "witness-store.enc";
const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";
const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
const NOOP_PROGRAM: &str = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV";
const STRICT_CU_LIMIT: u32 = 1_299_999;

// ============================================================================
// Wallet identity (zeroised on drop, encrypted on disk as ASID v1)
// ============================================================================

#[derive(Zeroize, ZeroizeOnDrop)]
struct WalletIdentity {
    nullifier_key_hex: String,
    change_key_hex: String,
    xwing_seed_hex: String,
    #[zeroize(skip)]
    owner_hex: String,
    #[zeroize(skip)]
    view_public_hex: String,
    #[zeroize(skip)]
    xwing_public_hex: String,
    #[zeroize(skip)]
    address: String,
    #[zeroize(skip)]
    fingerprint: String,
    #[zeroize(skip)]
    pool: String,
    #[zeroize(skip)]
    mint: String,
}

impl WalletIdentity {
    fn from_seed(seed: &[u8; 32], pool: &str, mint: &str) -> Result<Self, String> {
        let nk = derive_identity_key_24(seed);
        let owner = owner_key_from_nullifier_key_24(&nk);
        let nk_bytes = encode_digest24_canonical(&nk);
        let owner_bytes = encode_digest24_canonical(&owner);
        let acct_seed = AccountSeed::from_bytes(*seed);
        let ck = derive_change_key_from_account_seed(&acct_seed);
        let xw_sk = derive_xwing_key_from_account_seed(&acct_seed);
        let xw_pk = xw_sk.public_key();
        let pq_addr = PqAddressV2::new(owner_bytes, xw_pk).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            nullifier_key_hex: hex(&nk_bytes),
            change_key_hex: hex(ck.as_bytes()),
            xwing_seed_hex: hex(xw_sk.to_seed_bytes()),
            owner_hex: hex(&owner_bytes),
            view_public_hex: hex(xw_pk.as_bytes()),
            xwing_public_hex: hex(xw_pk.as_bytes()),
            address: pq_addr.encode(),
            fingerprint: pq_addr.fingerprint_grouped(),
            pool: pool.to_string(),
            mint: mint.to_string(),
        })
    }

    fn to_json_bytes(&self) -> Result<Zeroizing<Vec<u8>>, String> {
        let doc = json!({
            "version": 2,
            "note_format": "v2-pin5",
            "pool": self.pool,
            "mint": self.mint,
            "owner": self.owner_hex,
            "nullifier_key": self.nullifier_key_hex,
            "change_key": self.change_key_hex,
            "view_public": self.view_public_hex,
            "xwing_seed": self.xwing_seed_hex,
            "xwing_public": self.xwing_public_hex,
            "address": self.address,
            "fingerprint": self.fingerprint,
        });
        let vec = serde_json::to_vec(&doc).map_err(|e| e.to_string())?;
        Ok(Zeroizing::new(vec))
    }

    fn save_encrypted(&self, path: &Path, secret: &UnlockSecret, rounds: u32) -> Result<(), String> {
        let raw = self.to_json_bytes()?;
        save_identity_encrypted(path, &raw, secret, rounds)
    }

    fn load_encrypted(path: &Path, secret: &UnlockSecret) -> Result<Self, String> {
        let raw = load_identity_encrypted(path, secret)?;
        let v: Value =
            serde_json::from_slice(&raw).map_err(|_| "corrupt decrypted identity".to_string())?;
        let s = |k: &str| -> Result<String, String> {
            v.get(k)
                .and_then(Value::as_str)
                .map(|x| x.to_string())
                .ok_or_else(|| format!("missing {k}"))
        };
        if v.get("version").and_then(Value::as_u64) != Some(2) {
            return Err("unsupported identity payload version".into());
        }
        Ok(Self {
            pool: s("pool")?,
            mint: s("mint")?,
            owner_hex: s("owner")?,
            nullifier_key_hex: s("nullifier_key")?,
            change_key_hex: s("change_key")?,
            view_public_hex: s("view_public")?,
            xwing_seed_hex: s("xwing_seed")?,
            xwing_public_hex: s("xwing_public")?,
            address: s("address")?,
            fingerprint: s("fingerprint")?,
        })
    }

    fn public_json(&self) -> Value {
        json!({
            "note_format": "v2-pin5",
            "pool": self.pool,
            "mint": self.mint,
            "owner": self.owner_hex,
            "view_public": self.view_public_hex,
            "xwing_public": self.xwing_public_hex,
            "address": self.address,
            "fingerprint": self.fingerprint,
        })
    }

    fn change_key(&self) -> Result<ChangeNoteKey, String> {
        let b: [u8; 32] = unhex_fixed(&self.change_key_hex)?;
        Ok(ChangeNoteKey::from_bytes(b))
    }

    fn xwing_sk(&self) -> Result<XWingDecapsulationKey, String> {
        let b: [u8; 32] = unhex_fixed(&self.xwing_seed_hex)?;
        Ok(XWingDecapsulationKey::from_seed(b))
    }
}

fn load_unlock_secret(
    args: &[String],
    pw_file_flag: &str,
    pw_env_flag: &str,
    key_file_flag: &str,
) -> Result<UnlockSecret, String> {
    let pf = arg_val(args, pw_file_flag);
    let pe = arg_val(args, pw_env_flag);
    let kf = arg_val(args, key_file_flag);
    let count = usize::from(pf.is_some()) + usize::from(pe.is_some()) + usize::from(kf.is_some());
    if count != 1 {
        return Err(format!(
            "supply exactly one of {pw_file_flag}, {pw_env_flag}, or {key_file_flag}"
        ));
    }
    if let Some(p) = pf {
        UnlockSecret::load_passphrase_file(Path::new(p))
    } else if let Some(var) = pe {
        UnlockSecret::load_passphrase_env(var)
    } else {
        UnlockSecret::load_store_key_file(Path::new(kf.unwrap()))
    }
}

fn save_store(store_dir: &Path, id: &WalletIdentity, doc: &Value) -> Result<(), String> {
    let ck = id.change_key()?;
    save_witness_store(
        &store_dir.join(WITNESS_FILE),
        doc,
        &ck,
        &id.owner_hex,
        &id.pool,
        &id.mint,
    )
}

fn load_store(store_dir: &Path, id: &WalletIdentity) -> Result<Value, String> {
    let ck = id.change_key()?;
    load_witness_store(
        &store_dir.join(WITNESS_FILE),
        &ck,
        &id.owner_hex,
        &id.pool,
        &id.mint,
    )
}

fn deployment_from_store(store: &Value) -> Result<Value, String> {
    Ok(json!({
        "deployment": {
            "pool": store["pool"],
            "mint": store["mint"],
            "token_program": store["token_program"],
            "registry_program": store["registry"],
            "verifier": store["verifier"],
            "upload": store["upload"],
            "pool_account": store["pool_account"],
            "asset_id": store["asset_id"],
            "unit": store["unit"],
            "domain": store["domain"],
        }
    }))
}

// ============================================================================
// HTTP / JSON-RPC helpers (never print URLs)
// ============================================================================

fn resolve_rpc_arg(arg: &str) -> Result<String, String> {
    if let Some(p) = arg.strip_prefix('@') {
        Ok(fs::read_to_string(p)
            .map_err(|_| "failed to read rpc url file".to_string())?
            .trim()
            .to_string())
    } else {
        Ok(arg.trim().to_string())
    }
}

fn curl_json(
    url: &str,
    method: &str,
    content_type: Option<&str>,
    body: Option<&[u8]>,
    timeout_secs: u64,
) -> Result<(u16, Vec<u8>), String> {
    let mut cmd = Command::new("curl");
    cmd.args([
        "-sS",
        "--max-time",
        &timeout_secs.to_string(),
        "-X",
        method,
        "-w",
        "\n%{http_code}",
    ]);
    if let Some(ct) = content_type {
        cmd.args(["-H", &format!("Content-Type: {ct}")]);
    }
    if body.is_some() {
        cmd.args(["--data-binary", "@-"]);
    }
    cmd.arg(url)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| format!("curl spawn: {e}"))?;
    if let Some(b) = body {
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(b)
            .map_err(|e| format!("curl stdin: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("curl wait: {e}"))?;
    if !out.status.success() {
        return Err("HTTP transport failed".into());
    }
    let pos = out
        .stdout
        .iter()
        .rposition(|&b| b == b'\n')
        .ok_or("missing HTTP status trailer")?;
    let status_str = String::from_utf8_lossy(&out.stdout[pos + 1..]);
    let status: u16 = status_str.trim().parse().map_err(|_| "bad HTTP status")?;
    Ok((status, out.stdout[..pos].to_vec()))
}

struct CliRpc {
    endpoint: String,
}

impl CliRpc {
    fn new(endpoint: String) -> Self {
        Self { endpoint }
    }

    fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
            .to_string()
            .into_bytes();
        let (status, resp) =
            curl_json(&self.endpoint, "POST", Some("application/json"), Some(&body), 60)?;
        if status != 200 {
            return Err(format!("RPC {method} HTTP {status}"));
        }
        let v: Value =
            serde_json::from_slice(&resp).map_err(|_| format!("RPC {method} bad JSON"))?;
        if !v["error"].is_null() {
            return Err(format!("RPC {method} error: {}", v["error"]));
        }
        Ok(v["result"].clone())
    }
}

impl ReadRpc24 for CliRpc {
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, String> {
        let v = self.call(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
        )?;
        let val = &v["value"];
        if val.is_null() {
            return Err(format!("account {address} missing"));
        }
        if val["owner"].as_str() != Some(&owner.to_string()) {
            return Err(format!("account {address} owner mismatch"));
        }
        let b64 = val["data"][0].as_str().ok_or("account data missing")?;
        STANDARD.decode(b64).map_err(|e| e.to_string())
    }

    fn read_owned_many(
        &mut self,
        addresses: &[Pubkey],
        owner: Pubkey,
    ) -> Vec<Result<Vec<u8>, String>> {
        let keys: Vec<String> = addresses.iter().map(|a| a.to_string()).collect();
        let Ok(v) = self.call(
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": "finalized"}]),
        ) else {
            return addresses
                .iter()
                .map(|_| Err("getMultipleAccounts failed".into()))
                .collect();
        };
        let Some(arr) = v["value"].as_array() else {
            return addresses
                .iter()
                .map(|_| Err("bad getMultipleAccounts response".into()))
                .collect();
        };
        if arr.len() != addresses.len() {
            return addresses
                .iter()
                .map(|_| Err("mismatched getMultipleAccounts length".into()))
                .collect();
        }
        let owner_s = owner.to_string();
        arr.iter()
            .zip(addresses.iter())
            .map(|(val, addr)| {
                if val.is_null() {
                    return Err(format!("account {addr} missing"));
                }
                if val["owner"].as_str() != Some(&owner_s) {
                    return Err(format!("account {addr} owner mismatch"));
                }
                let b64 = val["data"][0].as_str().ok_or("account data missing")?;
                STANDARD.decode(b64).map_err(|e| e.to_string())
            })
            .collect()
    }

    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> Result<Vec<(Pubkey, Vec<u8>)>, String> {
        let v = self.call(
            "getProgramAccounts",
            json!([
                program.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "finalized",
                    "filters": [
                        {"dataSize": data_size},
                        {"memcmp": {"offset": memcmp_offset, "bytes": memcmp_b58}}
                    ]
                }
            ]),
        )?;
        let arr = v.as_array().ok_or("bad getProgramAccounts response")?;
        let mut out = Vec::with_capacity(arr.len());
        for row in arr {
            let pk = Pubkey::from_str(row["pubkey"].as_str().ok_or("pubkey")?)
                .map_err(|e| e.to_string())?;
            if row["account"]["owner"].as_str() != Some(&program.to_string()) {
                continue;
            }
            let b64 = row["account"]["data"][0].as_str().ok_or("data")?;
            let bytes = STANDARD.decode(b64).map_err(|e| e.to_string())?;
            out.push((pk, bytes));
        }
        Ok(out)
    }

    fn balance(&mut self, address: Pubkey) -> Result<u64, String> {
        let v = self.call(
            "getBalance",
            json!([address.to_string(), {"commitment": "finalized"}]),
        )?;
        v["value"].as_u64().ok_or_else(|| "missing balance".into())
    }
}

fn un58(s: &str) -> Result<Vec<u8>, String> {
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits = vec![0u32];
    for b in s.bytes() {
        let mut carry = alphabet
            .iter()
            .position(|x| *x == b)
            .ok_or("invalid base58 char")? as u32;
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

fn b58(input: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let zeros = input.iter().take_while(|&&b| b == 0).count();
    let mut digits = Vec::<u8>::new();
    for &byte in input {
        let mut carry = u32::from(byte);
        for d in digits.iter_mut() {
            carry += u32::from(*d) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let mut out = String::with_capacity(zeros + digits.len());
    for _ in 0..zeros {
        out.push('1');
    }
    for &d in digits.iter().rev() {
        out.push(ALPHABET[d as usize] as char);
    }
    out
}

fn load_keypair_seed(path: &Path) -> Result<SigningKey, String> {
    let raw = Zeroizing::new(fs::read(path).map_err(|e| format!("read key {}: {e}", path.display()))?);
    let mut seed: [u8; 32] = if raw.len() == 32 {
        raw[..32].try_into().unwrap()
    } else {
        let arr: Zeroizing<Vec<u8>> = Zeroizing::new(
            serde_json::from_slice(&raw).map_err(|_| "invalid key file".to_string())?,
        );
        if arr.len() < 32 {
            return Err("key file too short".into());
        }
        arr[..32].try_into().unwrap()
    };
    let sk = SigningKey::from_bytes(&seed);
    seed.zeroize();
    Ok(sk)
}

fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}

fn cu_limit_ix(limit: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&limit.to_le_bytes());
    Instruction {
        program_id: Pubkey::from_str(COMPUTE_BUDGET).unwrap(),
        accounts: vec![],
        data,
    }
}

fn frame_relay_body(
    req: &PairForestTerminalRequest24,
    afterstate_bytes: &[u8],
    proof: &[u8],
    bump_hints: &[u8; 4],
    carrier: &[u8],
) -> Result<Vec<u8>, String> {
    let req_bytes = req.encode().map_err(|e| format!("{e:?}"))?;
    let carrier_len = u16::try_from(carrier.len()).map_err(|_| "carrier too large")?;
    let mut body = Vec::with_capacity(
        8 + req_bytes.len() + afterstate_bytes.len() + proof.len() + 4 + 2 + carrier.len(),
    );
    body.extend_from_slice(V2_RELAY_MAGIC);
    body.extend_from_slice(&req_bytes);
    body.extend_from_slice(afterstate_bytes);
    body.extend_from_slice(proof);
    body.extend_from_slice(bump_hints);
    body.extend_from_slice(&carrier_len.to_le_bytes());
    body.extend_from_slice(carrier);
    Ok(body)
}

fn arg_val<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].as_str())
}

fn req_arg<'a>(args: &'a [String], flag: &str) -> Result<&'a str, String> {
    arg_val(args, flag).ok_or_else(|| format!("missing {flag}"))
}

fn verify_genesis(rpc: &CliRpc, store: &Value) -> Result<(), String> {
    if let Some(expected) = store.get("expected_genesis").and_then(Value::as_str) {
        if !expected.is_empty() {
            let actual = rpc.call("getGenesisHash", json!([]))?;
            if actual.as_str() != Some(expected) {
                return Err("genesis hash mismatch".into());
            }
        }
    }
    Ok(())
}

// ============================================================================
// Per-entry pending-change sealing (in addition to full ASW3 encryption)
// ============================================================================

fn save_pending_change(
    store: &mut Value,
    id: &WalletIdentity,
    input_cm: &str,
    value: u32,
    salt_hex: &str,
    asset_id: u32,
) -> Result<(), String> {
    let pt = Zeroizing::new(json!({"value": value, "salt": salt_hex, "asset": asset_id}).to_string());
    let ck = id.change_key()?;
    let ct = opfs_seal_bytes(&ck, &format!("chg:{input_cm}"), pt.as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    if !store.get("pending_changes").map(Value::is_object).unwrap_or(false) {
        store["pending_changes"] = json!({});
    }
    store["pending_changes"][input_cm] = json!(hex(&ct));
    Ok(())
}

fn load_pending_change(
    store: &Value,
    id: &WalletIdentity,
    input_cm: &str,
) -> Result<Option<(u32, String, u32)>, String> {
    let Some(ct_hex) = store
        .get("pending_changes")
        .and_then(|m| m.get(input_cm))
        .and_then(Value::as_str)
    else {
        return Ok(None);
    };
    let ck = id.change_key()?;
    let ct = unhex(ct_hex)?;
    let pt = Zeroizing::new(
        opfs_open_bytes(&ck, &format!("chg:{input_cm}"), &ct).map_err(|e| format!("{e:?}"))?,
    );
    let v: Value =
        serde_json::from_slice(&pt).map_err(|_| "corrupt pending change".to_string())?;
    Ok(Some((
        v["value"].as_u64().ok_or("pending value")? as u32,
        v["salt"].as_str().ok_or("pending salt")?.to_string(),
        v["asset"].as_u64().ok_or("pending asset")? as u32,
    )))
}

fn clear_pending_change(store: &mut Value, input_cm: &str) {
    if let Some(m) = store.get_mut("pending_changes").and_then(Value::as_object_mut) {
        m.remove(input_cm);
    }
}

// ============================================================================
// Core scan logic (incremental finalized cursor + bulk 8-lane + bulk markers)
// ============================================================================

fn cmd_scan_inner(
    store_dir: &Path,
    id: &WalletIdentity,
    store: &mut Value,
    rpc: &mut CliRpc,
) -> Result<Value, String> {
    verify_genesis(rpc, store)?;
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let token_program =
        Pubkey::from_str(store["token_program"].as_str().ok_or("token_program")?)
            .map_err(|e| e.to_string())?;
    let asset_id = store["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store["unit"].as_u64().ok_or("unit")?;
    let domain: [u8; 32] = unhex_fixed(store["domain"].as_str().ok_or("domain")?)?;
    let d = Deployment24 {
        pool,
        mint,
        token_program,
        registry_program: Pubkey::from_str(store["registry"].as_str().ok_or("registry")?)
            .map_err(|e| e.to_string())?,
        verifier: Pubkey::from_str(store["verifier"].as_str().ok_or("verifier")?)
            .map_err(|e| e.to_string())?,
        upload: Pubkey::from_str(store["upload"].as_str().ok_or("upload")?)
            .map_err(|e| e.to_string())?,
        domain,
        asset_id,
        unit,
        profile: v2_browser_wallet::local_payment_v2::DEFAULT_PROFILE,
        release: v2_browser_wallet::local_payment_v2::DEFAULT_RELEASE,
    };
    let master = d.master();

    // 1. Bulk fetch all 8 lanes + finalized context slot.
    let lanes_res = rpc.call(
        "getProgramAccounts",
        json!([
            d.pool.to_string(),
            {
                "encoding": "base64",
                "commitment": "finalized",
                "withContext": true,
                "filters": [
                    {"dataSize": LANE_ACCOUNT_24_BYTES},
                    {"memcmp": {"offset": 40, "bytes": master.to_string()}}
                ]
            }
        ]),
    )?;
    let through_slot = lanes_res["context"]["slot"].as_u64().ok_or("lanes slot")?;
    let mut live_lanes: BTreeMap<usize, PairForestLaneState24> = BTreeMap::new();
    for row in lanes_res["value"].as_array().ok_or("lanes value")? {
        if row["account"]["owner"].as_str() != Some(&d.pool.to_string()) {
            return Err("lane owner mismatch".into());
        }
        let raw = STANDARD
            .decode(row["account"]["data"][0].as_str().ok_or("lane data")?)
            .map_err(|e| e.to_string())?;
        let lane = PairForestLaneState24::decode(&raw).map_err(|e| format!("{e:?}"))?;
        let expected = pool_v1_pair_forest_lane_address(&d.pool, &master, lane.lane_id)
            .map_err(|_| "lane PDA")?
            .0;
        if row["pubkey"].as_str() != Some(&expected.to_string()) {
            return Err("lane PDA mismatch".into());
        }
        live_lanes.insert(usize::from(lane.lane_id), lane);
    }
    if live_lanes.len() != 8 {
        return Err(format!("expected 8 lanes, got {}", live_lanes.len()));
    }

    // 2. Bulk fetch all B1 nullifier markers (never single-account probes).
    let marker_b58 = b58(NULLIFIER_MARKER_24_MAGIC);
    let markers_res = rpc.call(
        "getProgramAccounts",
        json!([
            d.pool.to_string(),
            {
                "encoding": "base64",
                "commitment": "finalized",
                "withContext": true,
                "minContextSlot": through_slot,
                "filters": [
                    {"dataSize": NULLIFIER_MARKER_24_BYTES},
                    {"memcmp": {"offset": 0, "bytes": marker_b58}}
                ]
            }
        ]),
    )?;
    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = BTreeSet::new();
    for row in markers_res["value"].as_array().ok_or("markers value")? {
        if row["account"]["owner"].as_str() != Some(&d.pool.to_string()) {
            continue;
        }
        let raw = STANDARD
            .decode(row["account"]["data"][0].as_str().ok_or("marker data")?)
            .map_err(|e| e.to_string())?;
        if raw.len() == NULLIFIER_MARKER_24_BYTES && &raw[0..8] == NULLIFIER_MARKER_24_MAGIC {
            let nf: [u8; DIGEST24_BYTES] = raw[8..48].try_into().unwrap();
            if decode_digest24_canonical(&nf).is_err() {
                continue;
            }
            if let Ok((expected, _)) =
                pool_v1_pair_forest_nullifier_marker_24_address(&d.pool, &master, &nf)
            {
                if row["pubkey"].as_str() == Some(&expected.to_string()) {
                    spent.insert(nf);
                }
            }
        }
    }

    // 3. Incremental transaction history fetch since last_signature (ascending replay order).
    let last_sig = store
        .get("last_signature")
        .and_then(Value::as_str)
        .map(|s| s.to_string());
    let creation_slot = store
        .get("creation_slot")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mut new_sigs: Vec<String> = Vec::new();
    let mut before: Option<String> = None;
    loop {
        let mut opts = json!({"commitment": "finalized", "limit": 1000});
        if let Some(ref u) = last_sig {
            opts["until"] = json!(u);
        }
        if let Some(ref b) = before {
            opts["before"] = json!(b);
        }
        let page = rpc.call("getSignaturesForAddress", json!([master.to_string(), opts]))?;
        let arr = page.as_array().ok_or("bad getSignaturesForAddress")?;
        if arr.is_empty() {
            break;
        }
        for row in arr {
            let slot = row["slot"].as_u64().unwrap_or(0);
            if slot > through_slot || slot < creation_slot {
                continue;
            }
            if !row["err"].is_null() {
                continue;
            }
            if let Some(sig) = row["signature"].as_str() {
                new_sigs.push(sig.to_string());
            }
        }
        before = arr
            .last()
            .and_then(|r| r["signature"].as_str())
            .map(|s| s.to_string());
        if arr.len() < 1000 {
            break;
        }
    }
    let newest_sig = new_sigs.first().cloned().or_else(|| last_sig.clone());
    new_sigs.reverse();

    let mut events: Vec<String> = store["events"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(|s| s.to_string()))
        .collect();
    let mut counts = [0u64; 8];
    if let Some(arr) = store["lane_sequences"].as_array() {
        for (i, v) in arr.iter().take(8).enumerate() {
            counts[i] = v.as_u64().unwrap_or(0);
        }
    }
    let mut seen_sigs: BTreeSet<String> = store["seen_signatures"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(|s| s.to_string()))
        .collect();
    let mut stored_notes: Vec<Value> = store["recovered_notes"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let mut skipped_payloads: Vec<Value> = store["skipped_payloads"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let mut total_carriers = store["carriers"].as_u64().unwrap_or(0) as usize;
    let mut total_txs = store["transactions"].as_u64().unwrap_or(0) as usize;

    let xw_sk = id.xwing_sk()?;
    let change_key = id.change_key()?;
    let nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(&id.nullifier_key_hex)?;
    let nk_digest = decode_digest24_canonical(&nk_bytes).map_err(|_| "bad stored nk")?;
    let mut new_events_count = 0usize;

    for sig in &new_sigs {
        if !seen_sigs.insert(sig.clone()) {
            continue;
        }
        let tx = rpc.call(
            "getTransaction",
            json!([sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
        )?;
        if tx.is_null() || tx["meta"].is_null() || !tx["meta"]["err"].is_null() {
            continue;
        }
        total_txs += 1;
        let slot = tx["slot"].as_u64().unwrap_or(0);
        let msg = &tx["transaction"]["message"];
        let mut keys = msg["accountKeys"].as_array().ok_or("accountKeys")?.clone();
        for grp in ["writable", "readonly"] {
            if let Some(extra) = tx["meta"]["loadedAddresses"][grp].as_array() {
                keys.extend(extra.clone());
            }
        }
        let ixs = msg["instructions"].as_array().ok_or("instructions")?;
        for (pos, ix) in ixs.iter().enumerate() {
            let prog_idx = ix["programIdIndex"].as_u64().ok_or("progIdx")? as usize;
            if keys.get(prog_idx).and_then(Value::as_str) != Some(&d.pool.to_string()) {
                continue;
            }
            let data = un58(ix["data"].as_str().ok_or("ix data")?)?;
            let acct0_idx = ix["accounts"][0].as_u64().ok_or("acct0")? as usize;
            if keys.get(acct0_idx).and_then(Value::as_str) != Some(&master.to_string()) {
                continue;
            }
            let mut payloads: Vec<([u8; DIGEST24_BYTES], u64, Vec<u8>)> = Vec::new();
            let mut public_dep: Option<([u8; DIGEST24_BYTES], NoteOpening24)> = None;
            let lane: usize;

            if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
                let dep = decode_pair_forest_deposit_w24_instruction(&data)
                    .map_err(|e| format!("{e:?}"))?;
                lane = usize::from(dep.lane_id);
                let leaf_idx = counts[lane];
                if dep.expected_leaf_index != leaf_idx {
                    return Err("deposit expected_leaf_index mismatch during scan".into());
                }
                let dep_salt =
                    derive_deposit_salt_24(dep.lane_id, leaf_idx).map_err(|e| format!("{e:?}"))?;
                let cm = compute_note_commitment_24(&dep.owner_key, dep.amount, d.asset_id, &dep_salt);
                let cm_bytes = encode_digest24_canonical(&cm);
                let enc = &data[POOL_V24_DEPOSIT_HEADER_BYTES
                    ..POOL_V24_DEPOSIT_HEADER_BYTES + usize::from(dep.encrypted_note_payload_len)];
                if !enc.is_empty() {
                    payloads.push((cm_bytes, leaf_idx * 2, enc.to_vec()));
                }
                if let Ok(op) =
                    NoteOpening24::from_digests(&dep.owner_key, dep.amount, d.asset_id, &dep_salt)
                {
                    public_dep = Some((cm_bytes, op));
                }
            } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
                && data.starts_with(MAGIC_REQUEST_24)
            {
                let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                    .map_err(|e| format!("{e:?}"))?;
                if req.pool != d.pool.to_bytes() {
                    return Err("terminal pool mismatch".into());
                }
                lane = usize::from(
                    pair_forest_output_lane_24(&req.payment.nullifier())
                        .map_err(|e| format!("{e:?}"))?,
                );
                let (pmaster, domain_b, is_wd, deliv, rcm, ccm) = match req.payment {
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
                if pmaster != master.to_bytes() || domain_b != d.domain {
                    return Err("terminal master/domain mismatch".into());
                }
                if let Some(prev) = pos.checked_sub(1).and_then(|p| ixs.get(p)) {
                    let cp = prev["programIdIndex"].as_u64().ok_or("carrier prog")? as usize;
                    let raw = un58(prev["data"].as_str().ok_or("carrier data")?)?;
                    if raw.starts_with(b"ASC8")
                        && keys.get(cp).and_then(Value::as_str) == Some(NOOP_PROGRAM)
                    {
                        match decode_carrier_24(&raw, is_wd, &deliv) {
                            Ok((rec_ct, chg_ct)) => {
                                if let (Some(rcm_d), Some(rct)) = (rcm, rec_ct) {
                                    payloads.push((
                                        encode_digest24_canonical(&rcm_d),
                                        counts[lane] * 2,
                                        rct.to_vec(),
                                    ));
                                }
                                payloads.push((
                                    encode_digest24_canonical(&ccm),
                                    counts[lane] * 2 + u64::from(rcm.is_some()),
                                    chg_ct.to_vec(),
                                ));
                            }
                            Err(e) => {
                                skipped_payloads.push(json!({
                                    "signature": sig,
                                    "lane": lane,
                                    "reason": format!("Carrier:{e:?}")
                                }));
                            }
                        }
                    }
                }
            } else {
                continue;
            }

            events.push(hex(&data));
            counts[lane] += 1;
            new_events_count += 1;

            let mut found_from_payload = false;
            for (cm_bytes, note_index, payload) in payloads {
                total_carriers += 1;
                let ctx = NoteContext24::new(master.to_bytes(), d.domain, note_index, cm_bytes)
                    .map_err(|e| format!("{e:?}"))?;
                match scan_note_24_resilient(Some(&xw_sk), Some(&change_key), &ctx, &payload) {
                    ScanPayloadOutcome24::Recovered(opening) => {
                        if note_matches_spending_key_24(&opening, &nk_bytes).unwrap_or(false) {
                            let nf = derive_note_nullifier_24(&nk_digest, &opening.salt());
                            let nf_bytes = encode_digest24_canonical(&nf);
                            stored_notes.push(json!({
                                "owner": hex(opening.owner_key_bytes()),
                                "salt": hex(opening.salt_bytes()),
                                "value": opening.value(),
                                "asset": opening.asset_id(),
                                "commitment": hex(&cm_bytes),
                                "nullifier": hex(&nf_bytes),
                                "lane": lane,
                                "slot": slot,
                                "received_at": slot,
                            }));
                            found_from_payload = true;
                        }
                    }
                    ScanPayloadOutcome24::NotForKeys => {}
                    ScanPayloadOutcome24::SkippedMalformed(reason) => {
                        skipped_payloads.push(json!({
                            "signature": sig,
                            "lane": lane,
                            "reason": format!("{reason:?}")
                        }));
                    }
                }
            }
            if !found_from_payload {
                if let Some((cm_bytes, opening)) = public_dep {
                    if note_matches_spending_key_24(&opening, &nk_bytes).unwrap_or(false) {
                        let nf = derive_note_nullifier_24(&nk_digest, &opening.salt());
                        let nf_bytes = encode_digest24_canonical(&nf);
                        stored_notes.push(json!({
                            "owner": hex(opening.owner_key_bytes()),
                            "salt": hex(opening.salt_bytes()),
                            "value": opening.value(),
                            "asset": opening.asset_id(),
                            "commitment": hex(&cm_bytes),
                            "nullifier": hex(&nf_bytes),
                            "lane": lane,
                            "slot": slot,
                            "received_at": slot,
                        }));
                    }
                }
            }
        }
    }

    // 4. Reconstruct full width-24 forest and verify ALL 8 lane leaf counts and roots match snapshot.
    let ev_vals: Vec<Value> = events.iter().map(|s| json!(s)).collect();
    let forest = forest24(&ev_vals, asset_id)?;
    for lidx in 0..8usize {
        let live = &live_lanes[&lidx];
        let (recomputed_root, _) = root_and_path_24(&forest[lidx], 0);
        if counts[lidx] != live.tree.next_leaf_index {
            return Err(format!(
                "lane {lidx} count mismatch: scanned {} != live {}",
                counts[lidx], live.tree.next_leaf_index
            ));
        }
        if recomputed_root != live.tree.root {
            return Err(format!(
                "lane {lidx} root mismatch against finalized snapshot"
            ));
        }
    }

    // 5. Deduplicate & classify notes (Q6 A rule).
    let mut dedup_seen = BTreeSet::new();
    let mut entries = Vec::new();
    for n in &stored_notes {
        let cm_s = n["commitment"].as_str().unwrap_or("");
        let slot = n["slot"].as_u64().unwrap_or(0);
        if !dedup_seen.insert((cm_s.to_string(), slot)) {
            continue;
        }
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(cm_s)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n.clone(),
        });
    }
    let summary = summarize_balance_24_with_skipped(
        entries,
        spent.clone(),
        total_carriers,
        total_txs,
        skipped_payloads.clone(),
    )
    .map_err(|e| format!("{e}"))?;

    // 6. Atomically seal and persist encrypted ASW3 witness store.
    store["last_signature"] = json!(newest_sig);
    store["through_slot"] = json!(through_slot);
    store["lane_sequences"] = json!(counts.to_vec());
    store["events"] = json!(events);
    store["seen_signatures"] = json!(seen_sigs.into_iter().collect::<Vec<_>>());
    store["recovered_notes"] = json!(stored_notes);
    store["spent_nullifiers"] = json!(spent.iter().map(|nf| hex(nf)).collect::<Vec<_>>());
    store["skipped_payloads"] = json!(skipped_payloads);
    store["carriers"] = json!(total_carriers);
    store["transactions"] = json!(total_txs);
    store["last_display"] = summary["display"].clone();
    save_store(store_dir, id, store)?;

    let mut out = summary["display"].clone();
    out["through_slot"] = json!(through_slot);
    out["lane_sequences"] = json!(counts.to_vec());
    out["events_count"] = json!(store["events"].as_array().map(|a| a.len()).unwrap_or(0));
    out["new_events"] = json!(new_events_count);
    Ok(out)
}

fn pick_spendable_note(store: &Value, id: &WalletIdentity, min_value: u32) -> Result<Value, String> {
    let spent: BTreeSet<[u8; DIGEST24_BYTES]> = store["spent_nullifiers"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().and_then(|s| unhex_fixed(s).ok()))
        .collect();
    let mut entries = Vec::new();
    for n in store["recovered_notes"].as_array().cloned().unwrap_or_default() {
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["commitment"].as_str().ok_or("cm")?)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n,
        });
    }
    let book = ReceivedNoteBook24::from_history(entries, spent);
    let mut best: Option<Value> = None;
    for c in book.into_classified_notes() {
        if !c.spendable() {
            continue;
        }
        let val = c.entry.value;
        if val < min_value {
            continue;
        }
        let replace = match &best {
            None => true,
            Some(prev) => val > prev["value"].as_u64().unwrap_or(0) as u32,
        };
        if replace {
            let mut m = c.entry.meta;
            m["key"] = json!(id.nullifier_key_hex);
            best = Some(m);
        }
    }
    best.ok_or_else(|| format!("no unspent note with value >= {min_value}"))
}

fn relayer_submit_and_poll(relayer_url: &str, body: &[u8]) -> Result<(Option<u64>, Value), String> {
    let base = relayer_url.trim_end_matches('/');
    let (status, resp) = curl_json(
        &format!("{base}/submit/async"),
        "POST",
        Some("application/octet-stream"),
        Some(body),
        120,
    )?;
    if status == 409 {
        return Err("relayer conflict (409); retry".into());
    }
    if status == 429 {
        return Err("relayer rate limited (429)".into());
    }
    if status != 200 && status != 202 {
        return Err(format!("relayer HTTP {status}"));
    }
    let sub: Value =
        serde_json::from_slice(&resp).map_err(|_| "bad relayer submit JSON".to_string())?;
    let job_id = sub["id"].as_str().ok_or("missing relayer job id")?;
    let deadline = Instant::now() + Duration::from_secs(180);
    while Instant::now() < deadline {
        let (st, sresp) = curl_json(&format!("{base}/status/{job_id}"), "GET", None, None, 30)?;
        if st == 200 {
            let sv: Value =
                serde_json::from_slice(&sresp).map_err(|_| "bad status JSON".to_string())?;
            let state = sv["outcome"].as_str().or_else(|| sv["state"].as_str()).unwrap_or("");
            if state == "settled" {
                let verify_cu = sv["txs"]
                    .as_array()
                    .and_then(|arr| arr.iter().find(|t| t["stage"].as_str() == Some("verify")))
                    .and_then(|t| t["cu"].as_u64())
                    .or_else(|| sv["verify_cu"].as_u64());
                return Ok((verify_cu, sv));
            }
            if state == "reprove" || state == "already_spent" || state == "failed" {
                return Err(format!("relayer outcome: {state}"));
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err("relayer status poll timed out".into())
}

fn fetch_relayer_fees(
    relayer_url: &str,
    asset_id: u32,
) -> Result<(String, u32, u32, Option<String>), String> {
    let base = relayer_url.trim_end_matches('/');
    let (status, resp) = curl_json(&format!("{base}/fees"), "GET", None, None, 30)?;
    if status != 200 {
        return Err(format!("relayer /fees HTTP {status}"));
    }
    let f: Value = serde_json::from_slice(&resp).map_err(|_| "bad /fees JSON".to_string())?;
    let payout = f["payout_account"]
        .as_str()
        .ok_or("missing payout_account")?
        .to_string();
    let row = f["fee_table"]
        .as_array()
        .and_then(|a| a.iter().find(|r| r[0].as_u64() == Some(u64::from(asset_id))))
        .ok_or("asset not in relayer fee_table")?;
    let tr_fee = row[1].as_u64().ok_or("transfer fee")? as u32;
    let wd_fee = row[2].as_u64().ok_or("withdrawal fee")? as u32;
    let sponsor = f
        .get("deposit_sponsor")
        .and_then(Value::as_str)
        .map(|s| s.to_string());
    Ok((payout, tr_fee, wd_fee, sponsor))
}

fn maybe_checkpoint(store: &Value, rpc: &CliRpc, keeper_opt: Option<&str>) -> Result<u64, String> {
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    let mut keys = vec![master.to_string()];
    for i in 0..8u8 {
        keys.push(
            pool_v1_pair_forest_lane_address(&pool, &master, i)
                .map_err(|_| "lane")?
                .0
                .to_string(),
        );
    }
    let v = rpc.call(
        "getMultipleAccounts",
        json!([keys, {"encoding": "base64", "commitment": "finalized"}]),
    )?;
    let arr = v["value"].as_array().ok_or("master+lanes")?;
    let mraw = STANDARD
        .decode(arr[0]["data"][0].as_str().ok_or("master data")?)
        .map_err(|e| e.to_string())?;
    if mraw.len() != 384 || &mraw[0..4] != b"ASM8" || mraw[4] != 4 {
        return Err("invalid ASM8 v4 master".into());
    }
    let next_seq = u64::from_le_bytes(mraw[40..48].try_into().unwrap());
    let has_cp = mraw[49] == 1;
    let mut last_seqs = [0u64; 8];
    let mut live_seqs = [0u64; 8];
    for i in 0..8 {
        last_seqs[i] = u64::from_le_bytes(mraw[320 + i * 8..328 + i * 8].try_into().unwrap());
        let lraw = STANDARD
            .decode(arr[1 + i]["data"][0].as_str().ok_or("lane data")?)
            .map_err(|e| e.to_string())?;
        live_seqs[i] = u64::from_le_bytes(lraw[80..88].try_into().unwrap());
    }
    if has_cp && live_seqs == last_seqs {
        return Ok(next_seq - 1);
    }
    if let Some(cfg_path) = keeper_opt {
        let parts: Vec<&str> = cfg_path.splitn(2, ':').collect();
        if parts.len() != 2 {
            return Err("--keeper expects <keeper_binary>:<config_json>".into());
        }
        let out = Command::new(parts[0])
            .args(["once", parts[1]])
            .output()
            .map_err(|e| format!("keeper exec: {e}"))?;
        if !out.status.success() {
            return Err("keeper_v2 once failed".into());
        }
        let line = String::from_utf8_lossy(&out.stdout);
        let parsed: Value = serde_json::from_str(line.trim().lines().last().unwrap_or("{}"))
            .map_err(|_| "bad keeper_v2 JSON".to_string())?;
        return match parsed["outcome"].as_str() {
            Some("finalized") => parsed["sequence"].as_u64().ok_or("keeper seq".into()),
            Some("no_progress") => {
                let nxt = parsed["next_sequence"].as_u64().unwrap_or(0);
                if nxt == 0 {
                    Err("keeper no_progress at 0".into())
                } else {
                    Ok(nxt - 1)
                }
            }
            _ => Err("keeper returned non-final outcome".into()),
        };
    }
    Err("lanes have uncheckpointed deposits; run keeper_v2 or pass --keeper <bin>:<cfg>".into())
}

fn send_and_finalize(
    rpc: &CliRpc,
    ixs: &[Instruction],
    signers: &[&SigningKey],
) -> Result<(String, u64), String> {
    let payer_pk = pk_of(signers[0]);
    let bh_s = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?;
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer_pk, ixs, &[], bh).map_err(|e| format!("{e:?}"))?,
    );
    let raw_msg = msg.serialize();
    let mut wire = Vec::with_capacity(1 + signers.len() * 64 + raw_msg.len());
    wire.push(signers.len() as u8);
    for s in signers {
        wire.extend_from_slice(&s.sign(&raw_msg).to_bytes());
    }
    wire.extend_from_slice(&raw_msg);
    let sig = rpc
        .call(
            "sendTransaction",
            json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sig")?
        .to_string();
    wait_tx_finalized(rpc, &sig)
}

fn wait_tx_finalized(rpc: &CliRpc, sig: &str) -> Result<(String, u64), String> {
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc.call(
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        )?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("tx failed on chain: {}", row["err"]));
            }
            if row["confirmationStatus"].as_str() == Some("finalized") {
                let tx = rpc.call(
                    "getTransaction",
                    json!([sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
                )?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                return Ok((sig.to_string(), cu));
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err("transaction confirmation timed out".into())
}

#[cfg(feature = "test-crash-hooks")]
fn maybe_crash_at(point: &str) {
    if env::var("ASPIS_CLI_TEST_CRASH_POINT").ok().as_deref() == Some(point) {
        extern "C" {
            fn kill(pid: i32, sig: i32) -> i32;
            fn getpid() -> i32;
        }
        unsafe {
            let _ = kill(getpid(), 9);
        }
    }
}

// ============================================================================
// Commands
// ============================================================================

fn cmd_init(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let pool = Pubkey::from_str(req_arg(args, "--pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(req_arg(args, "--mint")?).map_err(|e| e.to_string())?;
    let registry = Pubkey::from_str(req_arg(args, "--registry")?).map_err(|e| e.to_string())?;
    let verifier = Pubkey::from_str(req_arg(args, "--verifier")?).map_err(|e| e.to_string())?;
    let upload = Pubkey::from_str(req_arg(args, "--upload")?).map_err(|e| e.to_string())?;
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let kdf_rounds: u32 = arg_val(args, "--kdf-rounds")
        .map(|s| s.parse().map_err(|_| "bad --kdf-rounds"))
        .transpose()?
        .unwrap_or(DEFAULT_PBKDF2_ROUNDS);
    let is_native = mint == NATIVE_SOL_ASSET_MINT;
    let token_program = match arg_val(args, "--token-program") {
        Some(s) => Pubkey::from_str(s).map_err(|e| e.to_string())?,
        None => {
            if is_native {
                NATIVE_SOL_TOKEN_PROGRAM_ID
            } else {
                LEGACY_SPL_TOKEN_PROGRAM_ID
            }
        }
    };
    let asset_id: u32 = arg_val(args, "--asset-id")
        .map(|s| s.parse().map_err(|_| "bad asset-id"))
        .transpose()?
        .unwrap_or(if is_native { 1 } else { 77 });
    let unit: u64 = arg_val(args, "--unit")
        .map(|s| s.parse().map_err(|_| "bad unit"))
        .transpose()?
        .unwrap_or(if is_native { 1_000_000 } else { 1_000 });
    let domain = match arg_val(args, "--domain-hex") {
        Some(h) => unhex_fixed::<32>(h)?,
        None => DEFAULT_DOMAIN,
    };
    let expected_genesis = arg_val(args, "--expected-genesis").unwrap_or("").to_string();
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;

    ensure_private_dir(&store_dir)?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;

    let mut seed = [0u8; 32];
    if let Some(kf) = arg_val(args, "--key-file") {
        let sk = load_keypair_seed(Path::new(kf))?;
        seed = sk.to_bytes();
    } else {
        getrandom::fill(&mut seed).map_err(|_| "entropy failed".to_string())?;
    }
    let id = WalletIdentity::from_seed(&seed, &pool.to_string(), &mint.to_string())?;
    seed.zeroize();
    id.save_encrypted(&store_dir.join(IDENTITY_FILE), &secret, kdf_rounds)?;

    let store_doc = json!({
        "version": 3,
        "owner": id.owner_hex,
        "pool": pool.to_string(),
        "mint": mint.to_string(),
        "token_program": token_program.to_string(),
        "registry": registry.to_string(),
        "verifier": verifier.to_string(),
        "upload": upload.to_string(),
        "pool_account": master.to_string(),
        "asset_id": asset_id,
        "unit": unit,
        "domain": hex(&domain),
        "expected_genesis": expected_genesis,
        "creation_slot": 0,
        "last_signature": null,
        "through_slot": 0,
        "lane_sequences": [0, 0, 0, 0, 0, 0, 0, 0],
        "events": [],
        "seen_signatures": [],
        "recovered_notes": [],
        "spent_nullifiers": [],
        "skipped_payloads": [],
        "pending_changes": {},
        "carriers": 0,
        "transactions": 0,
    });
    save_store(&store_dir, &id, &store_doc)?;
    let _ns = DurableNonceStore::open(&store_dir)?;

    println!("{}", serde_json::to_string(&id.public_json()).unwrap());
    Ok(())
}

fn cmd_address(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let _ = load_store(&store_dir, &id)?;
    println!("{}", serde_json::to_string(&id.public_json()).unwrap());
    Ok(())
}

fn cmd_balance(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let store_doc = load_store(&store_dir, &id)?;
    let out = json!({
        "owner": id.owner_hex,
        "through_slot": store_doc["through_slot"],
        "lane_sequences": store_doc["lane_sequences"],
        "events_count": store_doc["events"].as_array().map(|a| a.len()).unwrap_or(0),
        "display": store_doc.get("last_display").cloned().unwrap_or(json!({"totals": [], "notes": [], "warnings": []})),
    });
    println!("{}", serde_json::to_string(&out).unwrap());
    Ok(())
}

fn cmd_scan(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let mut rpc = CliRpc::new(rpc_url);
    let out = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    println!("{}", serde_json::to_string(&out).unwrap());
    Ok(())
}

fn cmd_nonce_status(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let ns = DurableNonceStore::open(&store_dir)?;
    println!(
        "{}",
        json!({
            "record_count": ns.record_count(),
            "log_bytes": ns.log_len()?,
            "pending_bytes": ns.intent_len()?,
            "recovered_intent": ns.recovered_intent(),
        })
    );
    Ok(())
}

fn cmd_rekey(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let old_secret =
        load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let new_secret = load_unlock_secret(
        args,
        "--new-passphrase-file",
        "--new-passphrase-env",
        "--new-store-key-file",
    )?;
    let kdf_rounds: u32 = arg_val(args, "--kdf-rounds")
        .map(|s| s.parse().map_err(|_| "bad --kdf-rounds"))
        .transpose()?
        .unwrap_or(DEFAULT_PBKDF2_ROUNDS);
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &old_secret)?;
    let _ = load_store(&store_dir, &id)?;
    id.save_encrypted(&store_dir.join(IDENTITY_FILE), &new_secret, kdf_rounds)?;
    println!("{}", json!({"status": "rekeyed", "fingerprint": id.fingerprint}));
    Ok(())
}

fn cmd_deposit(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;
    let payer_sk = load_keypair_seed(Path::new(req_arg(args, "--payer")?))?;
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err("amount out of range".into());
    }
    let lane_opt: Option<u8> = arg_val(args, "--lane")
        .map(|s| s.parse().map_err(|_| "bad lane"))
        .transpose()?;
    let cosigner_url = arg_val(args, "--cosigner");
    let source_ata_opt = arg_val(args, "--source-ata");

    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let mut rpc = CliRpc::new(rpc_url);
    verify_genesis(&rpc, &store_doc)?;

    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let token_program =
        Pubkey::from_str(store_doc["token_program"].as_str().ok_or("token_program")?)
            .map_err(|e| e.to_string())?;
    let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store_doc["unit"].as_u64().ok_or("unit")?;
    let domain: [u8; 32] = unhex_fixed(store_doc["domain"].as_str().ok_or("domain")?)?;
    let d = Deployment24 {
        pool,
        mint,
        token_program,
        registry_program: Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?)
            .map_err(|e| e.to_string())?,
        verifier: Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?)
            .map_err(|e| e.to_string())?,
        upload: Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?)
            .map_err(|e| e.to_string())?,
        domain,
        asset_id,
        unit,
        profile: v2_browser_wallet::local_payment_v2::DEFAULT_PROFILE,
        release: v2_browser_wallet::local_payment_v2::DEFAULT_RELEASE,
    };
    let master = d.master();
    let owner_key = dg24(&json!(id.owner_hex))?;

    let (lane_pks, mut all_lanes) = read_all_8_lanes_24(&mut rpc, &d, &master)?;
    let mut order: Vec<usize> = match lane_opt {
        Some(l) if l < 8 => vec![usize::from(l)],
        Some(_) => return Err("lane must be 0..7".into()),
        None => {
            let mut r = [0u8; 1];
            getrandom::fill(&mut r).map_err(|_| "entropy")?;
            let start = usize::from(r[0] & 7);
            (0..8).map(|k| (start + k) & 7).collect()
        }
    };
    let mut chosen = None;
    for lidx in order.drain(..) {
        let raw = std::mem::replace(&mut all_lanes[lidx], Err("moved".into()))?;
        let ls = PairForestLaneState24::decode(&raw).map_err(|e| format!("{e:?}"))?;
        let seq = ls.tree.next_leaf_index;
        if seq >= PAIR_CAPACITY_24 {
            continue;
        }
        let salt = derive_deposit_salt_24(lidx as u8, seq).map_err(|e| format!("{e:?}"))?;
        let opening = NoteOpening24::from_digests(&owner_key, amount, asset_id, &salt)
            .map_err(|e| format!("{e:?}"))?;
        chosen = Some((lidx as u8, seq, opening));
        break;
    }
    let (lane_id, cur_seq, opening) = chosen.ok_or("no available lane")?;
    let lane_pk = lane_pks[usize::from(lane_id)];
    let cur_page_num = cur_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = (cur_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
    let is_genesis = cur_seq == 0;
    let is_rollover = next_page_num != cur_page_num;
    let cur_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, cur_page_num).0;
    let next_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, next_page_num).0;

    let ck = id.change_key()?;
    let ctx = NoteContext24::new(
        master.to_bytes(),
        d.domain,
        cur_seq * 2,
        opening.commitment_bytes(),
    )
    .map_err(|e| format!("{e:?}"))?;
    let payload = encrypt_change_note_24(&opening, &ctx, &ck).map_err(|e| format!("{e:?}"))?;
    let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
        &opening.owner_key(),
        opening.value(),
        lane_id,
        cur_seq,
        &payload,
    )
    .map_err(|e| format!("{e:?}"))?;

    let (vault_pk, _) = d.vault();
    let user_pk = pk_of(&payer_sk);
    let mut sponsor_pk = user_pk;
    if let (false, Some(cu)) = (d.is_native_sol(), cosigner_url) {
        let (st, resp) = curl_json(
            &format!("{}/fees", cu.trim_end_matches('/')),
            "GET",
            None,
            None,
            30,
        )?;
        if st != 200 {
            return Err(format!("cosigner /fees HTTP {st}"));
        }
        let fv: Value = serde_json::from_slice(&resp).map_err(|_| "bad cosigner /fees".to_string())?;
        sponsor_pk = Pubkey::from_str(
            fv["deposit_sponsor"]
                .as_str()
                .ok_or("missing deposit_sponsor")?,
        )
        .map_err(|e| e.to_string())?;
    }

    let accounts = if d.is_native_sol() {
        let mut a = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            a.push(AccountMeta::new_readonly(cur_page_pk, false));
            a.push(AccountMeta::new(next_page_pk, false));
        } else {
            a.push(AccountMeta::new(cur_page_pk, false));
        }
        a.push(AccountMeta::new(user_pk, true));
        a.push(AccountMeta::new(vault_pk, false));
        a.push(AccountMeta::new_readonly(Pubkey::default(), false));
        a
    } else {
        let src_ta = Pubkey::from_str(source_ata_opt.ok_or("SPL deposit requires --source-ata")?)
            .map_err(|e| e.to_string())?;
        let mut a = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            a.push(AccountMeta::new_readonly(cur_page_pk, false));
            a.push(AccountMeta::new(next_page_pk, false));
        } else {
            a.push(AccountMeta::new(cur_page_pk, false));
        }
        a.push(AccountMeta::new_readonly(d.mint, false));
        a.push(AccountMeta::new(src_ta, false));
        a.push(AccountMeta::new_readonly(user_pk, true));
        a.push(AccountMeta::new(vault_pk, false));
        a.push(AccountMeta::new_readonly(d.token_program, false));
        if is_genesis || is_rollover {
            a.push(AccountMeta::new(sponsor_pk, true));
            a.push(AccountMeta::new_readonly(Pubkey::default(), false));
        }
        a
    };

    let dep_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let ixs = vec![cu_limit_ix(STRICT_CU_LIMIT), dep_ix];
    let (sig, cu) = if !d.is_native_sol() && cosigner_url.is_some() && sponsor_pk != user_pk {
        let cu_url = cosigner_url.unwrap().trim_end_matches('/');
        let bh_s = rpc
            .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
            .as_str()
            .ok_or("blockhash")?
            .to_string();
        let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?;
        let msg = VersionedMessage::V0(
            v0::Message::try_compile(&sponsor_pk, &ixs, &[], bh).map_err(|e| format!("{e:?}"))?,
        );
        let raw_msg = msg.serialize();
        let user_sig = payer_sk.sign(&raw_msg).to_bytes();
        let body = json!({"message": hex(&raw_msg), "user_signature": hex(&user_sig)})
            .to_string()
            .into_bytes();
        let (st, resp) = curl_json(
            &format!("{cu_url}/cosign-deposit"),
            "POST",
            Some("application/json"),
            Some(&body),
            60,
        )?;
        if st != 200 {
            return Err(format!("cosigner refused ({st})"));
        }
        let co: Value =
            serde_json::from_slice(&resp).map_err(|_| "bad cosigner response".to_string())?;
        let sponsor_sig = unhex_fixed::<64>(co["signature"].as_str().ok_or("cosigner sig")?)?;
        let mut wire = Vec::with_capacity(1 + 128 + raw_msg.len());
        wire.push(2u8);
        wire.extend_from_slice(&sponsor_sig);
        wire.extend_from_slice(&user_sig);
        wire.extend_from_slice(&raw_msg);
        let sig = rpc
            .call(
                "sendTransaction",
                json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed"}]),
            )?
            .as_str()
            .ok_or("sig")?
            .to_string();
        wait_tx_finalized(&rpc, &sig)?
    } else {
        send_and_finalize(&rpc, &ixs, &[&payer_sk])?
    };

    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    println!(
        "{}",
        json!({
            "signature": sig,
            "lane": lane_id,
            "leaf_index": cur_seq,
            "commitment": hex(&opening.commitment_bytes()),
            "value": amount,
            "compute_units": cu,
        })
    );
    Ok(())
}

fn cmd_spend(args: &[String], is_withdrawal: bool) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let rpc_url = resolve_rpc_arg(req_arg(args, "--rpc")?)?;
    let relayer_url = req_arg(args, "--relayer")?;
    let to_str = req_arg(args, "--to")?;
    let secret = load_unlock_secret(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let amount: u32 = req_arg(args, "--amount")?.parse().map_err(|_| "bad amount")?;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err("amount out of range".into());
    }
    let expect_fee: Option<u32> = arg_val(args, "--expect-fee")
        .map(|s| s.parse().map_err(|_| "bad expect-fee"))
        .transpose()?;
    let keeper_opt = arg_val(args, "--keeper");

    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&store_dir.join(IDENTITY_FILE), &secret)?;
    let mut store_doc = load_store(&store_dir, &id)?;
    let mut rpc = CliRpc::new(rpc_url);
    verify_genesis(&rpc, &store_doc)?;

    // Reopen and validate the durable nonce log (replaying any complete intent) before proving.
    let nonce_store = Arc::new(Mutex::new(DurableNonceStore::open(&store_dir)?));

    let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store_doc["unit"].as_u64().ok_or("unit")?;
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| e.to_string())?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| e.to_string())?;
    let (payout, tr_fee, wd_fee, _sponsor) = fetch_relayer_fees(relayer_url, asset_id)?;
    let fee_amount = if is_withdrawal { wd_fee } else { tr_fee };
    if let Some(ef) = expect_fee {
        if ef != fee_amount {
            return Err(format!(
                "fee mismatch: relayer {fee_amount} != expected {ef}"
            ));
        }
    }

    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    let checkpoint_seq = maybe_checkpoint(&store_doc, &rpc, keeper_opt)?;
    let need = amount.checked_add(fee_amount).ok_or("amount+fee overflow")?;
    let input_note = pick_spendable_note(&store_doc, &id, need)?;
    let input_val = input_note["value"].as_u64().ok_or("input value")? as u32;
    let input_cm_hex = input_note["commitment"].as_str().ok_or("input cm")?.to_string();
    let input_salt_d = dg24(&input_note["salt"])?;
    let nk_d = dg24(&json!(id.nullifier_key_hex))?;
    let change_val = input_val.checked_sub(need).ok_or("insufficient balance")?;

    let mut cfg = deployment_from_store(&store_doc)?;
    cfg["checkpoint"] = json!(checkpoint_seq);
    cfg["events"] = store_doc["events"].clone();
    cfg["anchor_events"] = store_doc["events"].clone();
    cfg["fee"] = json!({"amount": fee_amount, "payout": payout});
    cfg["view_public"] = json!(id.view_public_hex);
    cfg["change_key"] = json!(id.change_key_hex);
    cfg["xwing_public"] = json!(id.xwing_public_hex);
    cfg["xwing_seed"] = json!(id.xwing_seed_hex);
    cfg["input"] = input_note.clone();

    if is_withdrawal {
        let dest = Pubkey::from_str(to_str).map_err(|_| "invalid destination pubkey".to_string())?;
        let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
        let vault = if mint == NATIVE_SOL_ASSET_MINT {
            aspis_pool::pool_v1_native_vault_address(&pool, &master).0
        } else {
            aspis_pool::pool_v1_vault_token_account_address(&pool, &master).0
        };
        if dest == vault {
            return Err("cannot withdraw to pool vault".into());
        }
        if fee_amount > 0 && dest.to_string() == payout {
            return Err("cannot withdraw to relayer fee payout address".into());
        }
        let info = rpc.call(
            "getAccountInfo",
            json!([dest.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
        )?;
        let before: u64 = if mint == NATIVE_SOL_ASSET_MINT {
            if info["value"].is_null() {
                let rent = rpc
                    .call("getMinimumBalanceForRentExemption", json!([0]))?
                    .as_u64()
                    .unwrap_or(890_880);
                if u64::from(amount) * unit < rent {
                    return Err("empty destination requires rent-exempt minimum".into());
                }
                0
            } else {
                if info["value"]["owner"].as_str() != Some("11111111111111111111111111111111")
                    || info["value"]["executable"].as_bool() == Some(true)
                {
                    return Err("destination must be a plain SOL account".into());
                }
                info["value"]["lamports"].as_u64().unwrap_or(0)
            }
        } else {
            if info["value"].is_null()
                || info["value"]["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
            {
                return Err("SPL destination must be an initialized token account".into());
            }
            let raw = STANDARD
                .decode(info["value"]["data"][0].as_str().ok_or("dest data")?)
                .map_err(|e| e.to_string())?;
            if raw.len() != 165 || raw[0..32] != mint.to_bytes() {
                return Err("SPL destination mint mismatch".into());
            }
            u64::from_le_bytes(raw[64..72].try_into().unwrap())
        };
        let (chg_salt_hex, chg_owner_hex) = match load_pending_change(&store_doc, &id, &input_cm_hex)? {
            Some((v, s, a)) if v == change_val && a == asset_id => (s, id.owner_hex.clone()),
            _ => {
                let chg =
                    construct_withdrawal_change_24(&nk_d, &input_salt_d, &nk_d, change_val, asset_id)
                        .map_err(|e| format!("{e:?}"))?;
                let op = chg.opening();
                let s_hex = hex(op.salt_bytes());
                save_pending_change(&mut store_doc, &id, &input_cm_hex, change_val, &s_hex, asset_id)?;
                save_store(&store_dir, &id, &store_doc)?;
                (s_hex, hex(op.owner_key_bytes()))
            }
        };
        cfg["withdrawal"] = json!(true);
        cfg["amount"] = json!(amount);
        cfg["destination"] = json!(dest.to_string());
        cfg["destination_owner"] = json!(dest.to_string());
        cfg["balance_before"] = json!(before);
        cfg["unit"] = json!(unit);
        cfg["recipient"] = input_note.clone();
        cfg["change"] = json!({"owner": chg_owner_hex, "value": change_val, "asset": asset_id, "salt": chg_salt_hex});
    } else {
        let pq = PqAddressV2::decode(to_str).map_err(|e| format!("invalid aspis1 address: {e:?}"))?;
        let rcp_owner_d =
            decode_digest24_canonical(pq.owner_key()).map_err(|_| "bad recipient owner")?;
        let (rcp, chg) = construct_transfer_outputs_24(
            &nk_d,
            &input_salt_d,
            &rcp_owner_d,
            amount,
            &nk_d,
            change_val,
            asset_id,
        )
        .map_err(|e| format!("{e:?}"))?;
        let chg_op = chg.opening();
        cfg["recipient"] = json!({
            "owner": hex(rcp.owner_key_bytes()),
            "value": rcp.value(),
            "asset": rcp.asset_id(),
            "salt": hex(rcp.salt_bytes()),
        });
        cfg["change"] = json!({
            "owner": hex(chg_op.owner_key_bytes()),
            "value": chg_op.value(),
            "asset": chg_op.asset_id(),
            "salt": hex(chg_op.salt_bytes()),
        });
        cfg["recipient_xwing"] = json!(hex(pq.xwing_public_key().as_bytes()));
        cfg["recipient_address"] = json!(pq.encode());
    }

    let prepared = prepare_24(&cfg, &mut rpc)?;
    let reserve_err: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let ns_cb = Arc::clone(&nonce_store);
    let err_cb = Arc::clone(&reserve_err);

    let t_prove = Instant::now();
    let prove_res = prove_f5w24_with_nonce_store(
        &prepared.statement,
        &prepared.trace,
        Variant::S2,
        move |stmt_hash, seed| {
            let mut guard = match ns_cb.lock() {
                Ok(g) => g,
                Err(_) => {
                    if let Ok(mut e) = err_cb.lock() {
                        *e = Some("nonce store mutex poisoned".into());
                    }
                    return false;
                }
            };
            match guard.reserve(stmt_hash, seed) {
                Ok(ok) => ok,
                Err(msg) => {
                    if let Ok(mut e) = err_cb.lock() {
                        *e = Some(msg);
                    }
                    false
                }
            }
        },
        None,
    );
    if let Some(msg) = reserve_err.lock().ok().and_then(|mut g| g.take()) {
        return Err(format!("nonce store error: {msg}"));
    }
    let (proof, _ranks, attempt) = prove_res.map_err(|e| format!("prover error: {e:?}"))?;
    let prove_s = t_prove.elapsed().as_secs_f64();

    #[cfg(feature = "test-crash-hooks")]
    maybe_crash_at("after_reserve_before_submit");

    if proof.len() != PROOF_BYTES {
        return Err("unexpected proof length".into());
    }
    f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| format!("local verify failed: {e:?}"))?;

    let afterstate_bytes = prepared.statement.transition.candidate_afterstate.encode();
    let body = frame_relay_body(
        &prepared.request,
        &afterstate_bytes,
        &proof,
        &prepared.bump_hints,
        &prepared.carrier,
    )?;
    let (verify_cu, _status) = relayer_submit_and_poll(relayer_url, &body)?;
    let settlement = verify_settlement_24(&cfg, &prepared.request, &mut rpc)?;

    if is_withdrawal {
        clear_pending_change(&mut store_doc, &input_cm_hex);
    }
    let _ = cmd_scan_inner(&store_dir, &id, &mut store_doc, &mut rpc)?;
    let nonce_count = nonce_store
        .lock()
        .map(|g| g.record_count())
        .unwrap_or(0);

    println!(
        "{}",
        json!({
            "kind": if is_withdrawal { "withdrawal" } else { "transfer" },
            "fee": fee_amount,
            "proof_bytes": proof.len(),
            "proof_seconds": (prove_s * 1000.0).round() / 1000.0,
            "attempt": attempt,
            "verify_cu": verify_cu,
            "nonce_records": nonce_count,
            "settlement": settlement,
        })
    );
    Ok(())
}

#[cfg(feature = "test-crash-hooks")]
fn cmd_test_try_reserve(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let pair_file = PathBuf::from(req_arg(args, "--pair-file")?);
    let raw = fs::read(&pair_file).map_err(|_| "failed to read pair file")?;
    if raw.len() != 64 {
        return Err("pair file must be 64 raw bytes (stmt_hash || seed)".into());
    }
    let stmt_hash: [u8; 32] = raw[0..32].try_into().unwrap();
    let seed: [u8; 32] = raw[32..64].try_into().unwrap();
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let mut ns = DurableNonceStore::open(&store_dir)?;
    let reserved = ns.reserve(&stmt_hash, &seed)?;
    println!(
        "{}",
        json!({
            "reserved": reserved,
            "record_count": ns.record_count(),
            "recovered_intent": ns.recovered_intent(),
        })
    );
    Ok(())
}

#[cfg(feature = "test-crash-hooks")]
fn cmd_test_crash_intent(args: &[String]) -> Result<(), String> {
    let store_dir = PathBuf::from(req_arg(args, "--store")?);
    let mut stmt_hash = [0u8; 32];
    let mut seed = [0u8; 32];
    getrandom::fill(&mut stmt_hash).map_err(|_| "entropy")?;
    getrandom::fill(&mut seed).map_err(|_| "entropy")?;
    let _lock = file_lock::LockGuard::acquire(&store_dir.join(".lock"))?;
    let mut ns = DurableNonceStore::open(&store_dir)?;
    ns.write_intent_only_for_crash_test(&stmt_hash, &seed)?;
    maybe_crash_at("after_intent_before_log");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage: cli_wallet_v2 <init|address|balance|scan|deposit|transfer|withdraw|nonce-status|rekey> ..."
        );
        std::process::exit(2);
    }
    let rest = &args[2..];
    let res = match args[1].as_str() {
        "init" => cmd_init(rest),
        "address" => cmd_address(rest),
        "balance" => cmd_balance(rest),
        "scan" => cmd_scan(rest),
        "deposit" => cmd_deposit(rest),
        "transfer" => cmd_spend(rest, false),
        "withdraw" => cmd_spend(rest, true),
        "nonce-status" => cmd_nonce_status(rest),
        "rekey" => cmd_rekey(rest),
        #[cfg(feature = "test-crash-hooks")]
        "test-try-reserve" => cmd_test_try_reserve(rest),
        #[cfg(feature = "test-crash-hooks")]
        "test-crash-intent" => cmd_test_crash_intent(rest),
        other => Err(format!("unknown command: {other}")),
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

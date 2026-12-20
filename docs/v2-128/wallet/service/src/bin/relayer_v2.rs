//! Hardened local HTTP relayer for Aspis V2 width-24 payments (`ASQ2` + 65,372-byte proofs)
//! and sponsored legacy SPL deposits (`AS2D`).
//!
//! Endpoints:
//! - `GET /fees` -> `{"payout_account": ..., "fee_table": [[asset_id, transfer_fee, withdrawal_fee]], ...}`
//! - `POST /submit/async` -> validates framing, Pool/domain/carrier/`delivery_digest`, preflights
//!   on-chain B1 nullifier marker, live output lane sequence, checkpoint root, and admission caps
//!   before funding; returns `400`/`409`/`429`/`503` on refusal or `200 {"id": "..."}` on admission.
//! - `GET /status/{id}` -> returns persisted JSON progress/outcome (`404` JSON if unknown).
//! - `POST /cosign-deposit` -> SPL pools only; fully decodes Solana v0 message, enforces zero ALTs,
//!   exact 2-signer header (sponsor writable fee payer at 0, user readonly signer at 1), only
//!   optional bounded `ComputeBudget` + exactly one `AS2D` instruction on `cfg.pool` with exact
//!   reconstructed SPL account list, verifies on-chain source token balance, verifies user signature,
//!   simulates the signed transaction, and applies hourly rate/spend caps before returning the
//!   sponsor signature.
//!
//! Stages `afterstate (848 B) || proof (65,372 B) = 66,220 B` via `aspis_upload` in 3,600-byte
//! SIMD-0385 v1 chunks, creates the 1,768-byte verifier checkpoint account, executes the single
//! atomic `[ASC8, ASQ2]` transaction under `1,299,999` CU, checks the `888`-byte `ASR24V01`
//! return data, and ALWAYS closes temporary accounts and sweeps remaining lamports back to
//! `funding` on both success and every failure path.

use aspis_core::field::M31;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
    NULLIFIER_MARKER_24_BYTES, NULLIFIER_MARKER_24_MAGIC, W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_authority_address,
    pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT,
};
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairVerifiedAfterstate24,
    PaymentPublic24, ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::{
    POOL_V1_DELIVERY_CARRIER_KIND_OFFSET, POOL_V1_DELIVERY_CARRIER_MAGIC,
    POOL_V1_DELIVERY_CARRIER_PROGRAM, POOL_V1_DELIVERY_DIGEST_DOMAIN,
    POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET, POOL_V2_DELIVERY_CARRIER_VERSION,
    POOL_V2_DELIVERY_RANGE_START,
};
use aspis_statement::poseidon24::{encode_digest24_canonical, note_commitment_24};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signature as Ed25519Signature, Signer, SigningKey, VerifyingKey};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
    sysvar,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    sync::{Arc, Mutex},
    thread,
    time::{Duration, Instant},
};

const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";
const UPLOAD_WRITE_CHUNK: usize = 3600;
const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
const STRICT_CU_LIMIT: u32 = 1_299_999;

/// Canonical V2 `ASC8` carrier constants (matching `docs/v2-128/wallet/src/envelope_v2.rs`).
const ASC8_V2_HEADER_BYTES: usize = POOL_V2_DELIVERY_RANGE_START; // 208
const ASC8_V2_SCHEME_W24_XWING: u8 = 0x03;
const RECIPIENT_ENVELOPE_24_BYTES: usize = 1248;
const CHANGE_ENVELOPE_24_BYTES: usize = 152;
const ASC8_V2_TRANSFER_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES + CHANGE_ENVELOPE_24_BYTES; // 1608
const ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + CHANGE_ENVELOPE_24_BYTES; // 360
const NOTE_ENVELOPE_24_MAGIC: [u8; 4] = *b"ASNE";
const NOTE_ENVELOPE_24_VERSION: u8 = 2;
const ENVELOPE_KIND_RECIPIENT_24: u8 = 0x01;
const ENVELOPE_KIND_CHANGE_24: u8 = 0x02;
const XWING_HPKE_KEM_ID: u16 = 0x647a;
const SYMMETRIC_KEM_ID_NONE: u16 = 0x0000;
const HKDF_SHA256_KDF_ID: u16 = 0x0001;
const CHACHA20_POLY1305_AEAD_ID: u16 = 0x0003;
const NOTE_AEAD_CIPHERTEXT_24_BYTES: u16 = 112;

/// Maximum priority fee (in lamports) a sponsored SPL deposit may ask the sponsor to pay.
const MAX_SPONSOR_PRIORITY_LAMPORTS: u64 = 100_000;

/// Pool V2-PIN-2 error codes (`programs/aspis-pool/src/error.rs`).
const ERR_STATE_HISTORY_MISMATCH: &str = "Custom(1095966723)"; // 0x4153_2003
const ERR_NULLIFIER_ALREADY_CONSUMED: &str = "Custom(1095966758)"; // 0x4153_2026

const DEFAULT_DOMAIN: [u8; 32] = [0x55; 32];
const DEFAULT_PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const DEFAULT_RELEASE: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];

fn p(s: &str) -> Pubkey {
    Pubkey::from_str(s).expect("pubkey")
}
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
fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}
fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    for pair in s.as_bytes().chunks_exact(2) {
        let b = u8::from_str_radix(std::str::from_utf8(pair).map_err(|_| "bad utf8")?, 16)
            .map_err(|_| "bad hex")?;
        out.push(b);
    }
    Ok(out)
}
fn hex_decode_fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    hex_decode(s)?
        .try_into()
        .map_err(|_| format!("expected {N} bytes"))
}
fn load_key(path: &Path) -> SigningKey {
    let raw = fs::read(path).expect("read key");
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw).unwrap();
        arr[..32].try_into().unwrap()
    };
    SigningKey::from_bytes(&seed)
}

fn durable_write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir: {e}"))?;
    }
    let tmp = path.with_extension("tmp");
    let mut f = fs::OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .mode(0o600)
        .open(&tmp)
        .map_err(|e| format!("open tmp: {e}"))?;
    f.write_all(bytes).map_err(|e| format!("write: {e}"))?;
    f.sync_all().map_err(|e| format!("sync: {e}"))?;
    drop(f);
    fs::rename(&tmp, path).map_err(|e| format!("rename: {e}"))?;
    Ok(())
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

fn rpc_call(endpoint: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let mut child = Command::new("curl")
        .args([
            "-sS",
            "--max-time",
            "45",
            "-H",
            "Content-Type: application/json",
            "--data-binary",
            "@-",
            endpoint,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("curl: {e}"))?;
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(body.as_bytes())
        .map_err(|e| format!("{e}"))?;
    let out = child.wait_with_output().map_err(|e| format!("{e}"))?;
    if !out.status.success() {
        return Err(format!(
            "curl failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let v: Value = serde_json::from_slice(&out.stdout).map_err(|e| format!("json: {e}"))?;
    if !v["error"].is_null() {
        return Err(format!("RPC {method}: {}", v["error"]));
    }
    Ok(v["result"].clone())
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

fn send_v1_tx(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
    finalize: bool,
) -> Result<(String, u64, Option<Vec<u8>>), String> {
    let payer_pk = pk_of(signers[0]);
    let bh = get_blockhash(endpoint)?;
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
    let sig = rpc_call(
        endpoint,
        "sendTransaction",
        json!([encoded, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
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
                if !finalize {
                    return Ok((sig, 0, None));
                }
                let tx = rpc_call(
                    endpoint,
                    "getTransaction",
                    json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":1}]),
                )?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                let ret = tx["meta"]["returnData"]["data"][0]
                    .as_str()
                    .and_then(|b64| STANDARD.decode(b64).ok());
                return Ok((sig, cu, ret));
            }
        }
        thread::sleep(Duration::from_millis(150));
    }
    Err(format!("tx {sig} timed out waiting for {target}"))
}

// ============================================================================
// Strict Solana v0 Message Decoder & Sponsored SPL Deposit Validator (Defect D1)
// ============================================================================

#[derive(Debug, Clone)]
struct DecodedCompiledIx {
    program_id: Pubkey,
    accounts: Vec<(Pubkey, bool /*is_signer*/, bool /*is_writable*/)>,
    data: Vec<u8>,
}

#[derive(Debug, Clone)]
struct DecodedV0Message {
    num_required_signatures: u8,
    num_readonly_signed_accounts: u8,
    #[allow(dead_code)]
    num_readonly_unsigned_accounts: u8,
    keys: Vec<Pubkey>,
    #[allow(dead_code)]
    recent_blockhash: [u8; 32],
    instructions: Vec<DecodedCompiledIx>,
}

fn read_short_u16(bytes: &[u8], pos: &mut usize) -> Result<usize, String> {
    let mut val: u32 = 0;
    for i in 0..3 {
        let b = *bytes.get(*pos).ok_or("truncated short_u16")?;
        *pos += 1;
        val |= u32::from(b & 0x7f) << (7 * i);
        if b < 0x80 {
            if i > 0 && b == 0 {
                return Err("non-canonical short_u16".into());
            }
            if val > u32::from(u16::MAX) {
                return Err("short_u16 overflow".into());
            }
            return Ok(val as usize);
        }
    }
    Err("overlong short_u16".into())
}

/// Strictly decode a Solana v0 message (`0x80` prefix, zero address lookup tables,
/// canonical short_u16 lengths, unique static account keys, zero trailing bytes).
fn decode_v0_message(raw: &[u8]) -> Result<DecodedV0Message, String> {
    let mut pos = 0usize;
    let take_u8 = |p: &mut usize| -> Result<u8, String> {
        let b = *raw.get(*p).ok_or("v0 message truncated")?;
        *p += 1;
        Ok(b)
    };
    let take_slice = |p: &mut usize, n: usize| -> Result<&[u8], String> {
        let end = p.checked_add(n).ok_or("v0 length overflow")?;
        let s = raw.get(*p..end).ok_or("v0 message truncated")?;
        *p = end;
        Ok(s)
    };

    if take_u8(&mut pos)? != 0x80 {
        return Err("expected Solana v0 message prefix 0x80".into());
    }
    let num_required_signatures = take_u8(&mut pos)?;
    let num_readonly_signed_accounts = take_u8(&mut pos)?;
    let num_readonly_unsigned_accounts = take_u8(&mut pos)?;
    let key_count = read_short_u16(raw, &mut pos)?;
    if num_required_signatures == 0
        || num_readonly_signed_accounts >= num_required_signatures
        || usize::from(num_required_signatures) + usize::from(num_readonly_unsigned_accounts)
            > key_count
    {
        return Err("invalid v0 message header".into());
    }

    let mut keys = Vec::with_capacity(key_count);
    let mut seen = BTreeSet::new();
    for _ in 0..key_count {
        let kbytes: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();
        let pk = Pubkey::new_from_array(kbytes);
        if !seen.insert(pk) {
            return Err("duplicate static account key in v0 message".into());
        }
        keys.push(pk);
    }
    let recent_blockhash: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();

    let key_meta = |idx: usize| -> Result<(Pubkey, bool, bool), String> {
        let pk = *keys.get(idx).ok_or("account index out of bounds")?;
        let signers = usize::from(num_required_signatures);
        let ro_signed = usize::from(num_readonly_signed_accounts);
        let ro_unsigned = usize::from(num_readonly_unsigned_accounts);
        let is_signer = idx < signers;
        let is_writable = if is_signer {
            idx < signers - ro_signed
        } else {
            idx < key_count - ro_unsigned
        };
        Ok((pk, is_signer, is_writable))
    };

    let ix_count = read_short_u16(raw, &mut pos)?;
    let mut instructions = Vec::with_capacity(ix_count);
    for _ in 0..ix_count {
        let prog_idx = usize::from(take_u8(&mut pos)?);
        let (program_id, _, _) = key_meta(prog_idx)?;
        let acct_len = read_short_u16(raw, &mut pos)?;
        let acct_indices = take_slice(&mut pos, acct_len)?;
        let mut accounts = Vec::with_capacity(acct_len);
        for &idx in acct_indices {
            accounts.push(key_meta(usize::from(idx))?);
        }
        let data_len = read_short_u16(raw, &mut pos)?;
        let data = take_slice(&mut pos, data_len)?.to_vec();
        instructions.push(DecodedCompiledIx {
            program_id,
            accounts,
            data,
        });
    }

    let alt_count = read_short_u16(raw, &mut pos)?;
    if alt_count != 0 {
        return Err("address lookup tables are forbidden in sponsored deposits".into());
    }
    if pos != raw.len() {
        return Err("trailing bytes in v0 message".into());
    }

    Ok(DecodedV0Message {
        num_required_signatures,
        num_readonly_signed_accounts,
        num_readonly_unsigned_accounts,
        keys,
        recent_blockhash,
        instructions,
    })
}

#[derive(Debug, Clone)]
struct CosignPolicy {
    sponsor_pk: Pubkey,
    pool: Pubkey,
    mint: Pubkey,
    asset_id: u32,
    max_priority_lamports: u64,
}

#[derive(Debug, Clone)]
struct CosignStructural {
    msg: DecodedV0Message,
    pool_ix_idx: usize,
    lane_id: u8,
    lane_pk: Pubkey,
    amount: u32,
    user_authority: Pubkey,
    priority_lamports: u64,
}

#[derive(Debug, Clone)]
struct ValidatedCosignDeposit {
    lane_id: u8,
    amount: u32,
    source_token_account: Pubkey,
    user_authority: Pubkey,
    is_genesis_or_rollover: bool,
    priority_lamports: u64,
}

/// Phase 1 (pure, pre-RPC): decode Solana v0 message, enforce SPL-only policy, exact
/// 2-signer header (sponsor writable at 0, user readonly at 1), allowed programs
/// `{ComputeBudget, cfg.pool}` only, bounded priority fee, and valid `AS2D` instruction data.
fn validate_cosign_structural(raw: &[u8], policy: &CosignPolicy) -> Result<CosignStructural, String> {
    if policy.mint == NATIVE_SOL_ASSET_MINT {
        return Err("sponsored deposit is only supported for SPL pools".into());
    }
    let msg = decode_v0_message(raw)?;
    if msg.num_required_signatures != 2 || msg.num_readonly_signed_accounts != 1 {
        return Err(
            "sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)"
                .into(),
        );
    }
    if msg.keys[0] != policy.sponsor_pk {
        return Err("fee payer (key[0]) must be the configured deposit sponsor".into());
    }
    let user_authority = msg.keys[1];
    if user_authority == policy.sponsor_pk {
        return Err("user authority cannot alias deposit sponsor".into());
    }

    let cb_id = p(COMPUTE_BUDGET);
    let mut seen_cu_limit: Option<u32> = None;
    let mut seen_cu_price: Option<u64> = None;
    let mut pool_ix_idx: Option<usize> = None;

    for (idx, ix) in msg.instructions.iter().enumerate() {
        if ix.program_id == cb_id {
            if !ix.accounts.is_empty() {
                return Err("ComputeBudget instruction must have zero accounts".into());
            }
            match ix.data.first().copied() {
                Some(2) if ix.data.len() == 5 => {
                    if seen_cu_limit.is_some() {
                        return Err("duplicate SetComputeUnitLimit instruction".into());
                    }
                    let units = u32::from_le_bytes(ix.data[1..5].try_into().unwrap());
                    if units == 0 || units > STRICT_CU_LIMIT {
                        return Err("ComputeUnitLimit out of bounds".into());
                    }
                    seen_cu_limit = Some(units);
                }
                Some(3) if ix.data.len() == 9 => {
                    if seen_cu_price.is_some() {
                        return Err("duplicate SetComputeUnitPrice instruction".into());
                    }
                    let micro_lamports = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    seen_cu_price = Some(micro_lamports);
                }
                _ => {
                    return Err("disallowed ComputeBudget instruction in sponsored deposit".into());
                }
            }
        } else if ix.program_id == policy.pool {
            if pool_ix_idx.is_some() {
                return Err("multiple Pool instructions in sponsored deposit".into());
            }
            pool_ix_idx = Some(idx);
        } else {
            return Err(format!(
                "disallowed program {} in sponsored deposit",
                ix.program_id
            ));
        }
    }

    let pool_ix_idx = pool_ix_idx.ok_or("missing Pool AS2D instruction")?;
    let cu_limit = seen_cu_limit.unwrap_or(200_000);
    let cu_price = seen_cu_price.unwrap_or(0);
    let priority_lamports_u128 =
        (u128::from(cu_price) * u128::from(cu_limit)).div_ceil(1_000_000);
    if priority_lamports_u128 > u128::from(policy.max_priority_lamports) {
        return Err("sponsored deposit priority fee exceeds sponsor limit".into());
    }
    let priority_lamports = priority_lamports_u128 as u64;

    let pool_ix = &msg.instructions[pool_ix_idx];
    let dep = decode_pair_forest_deposit_w24_instruction(&pool_ix.data)
        .map_err(|e| format!("invalid AS2D instruction data: {e:?}"))?;
    let cm = note_commitment_24(&dep.owner_key, dep.amount, M31(policy.asset_id), &dep.salt);
    let lane_id = pair_forest_output_lane_24(&cm).map_err(|_| "deposit lane derivation failed")?;
    let master = pool_v1_pair_forest_master_address(&policy.pool, &policy.mint).0;
    let lane_pk = pool_v1_pair_forest_lane_address(&policy.pool, &master, lane_id)
        .map_err(|_| "lane PDA derivation failed")?
        .0;

    Ok(CosignStructural {
        msg,
        pool_ix_idx,
        lane_id,
        lane_pk,
        amount: dep.amount,
        user_authority,
        priority_lamports,
    })
}

/// Phase 2 (pure, given live lane sequence): reconstruct the EXACT expected `AS2D` SPL
/// account list (matching V1 `crates/aspis-pool-wallet-v1/src/transaction_builder.rs:850-880`,
/// `crates/aspis-wallet/src/deposit.rs:88-109`, and `programs/aspis-pool/src/pair_forest_w24.rs:2791-2960`),
/// require exact account/signer/writable equality, unique accounts, and zero unreferenced keys.
fn validate_cosign_against_lane(
    st: &CosignStructural,
    policy: &CosignPolicy,
    live_lane_seq: u64,
) -> Result<ValidatedCosignDeposit, String> {
    let master = pool_v1_pair_forest_master_address(&policy.pool, &policy.mint).0;
    let vault_pk = pool_v1_vault_token_account_address(&policy.pool, &master).0;
    let cur_page_num = live_lane_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = (live_lane_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
    let is_genesis = live_lane_seq == 0;
    let is_rollover = next_page_num != cur_page_num;
    let cur_page_pk = pool_v1_root_page_address(&policy.pool, &st.lane_pk, cur_page_num).0;
    let next_page_pk = pool_v1_root_page_address(&policy.pool, &st.lane_pk, next_page_num).0;

    let pool_ix = &st.msg.instructions[st.pool_ix_idx];
    let src_idx = if is_rollover { 5 } else { 4 };
    let source_token_account = pool_ix
        .accounts
        .get(src_idx)
        .ok_or("missing source_token_account in AS2D")?
        .0;
    if source_token_account == policy.sponsor_pk
        || source_token_account == vault_pk
        || source_token_account == master
        || source_token_account == st.lane_pk
        || source_token_account == st.user_authority
    {
        return Err("invalid source_token_account alias in AS2D".into());
    }

    let mut expected: Vec<(Pubkey, bool, bool)> = vec![
        (master, false, false),
        (st.lane_pk, false, true),
    ];
    if is_rollover {
        expected.push((cur_page_pk, false, false));
        expected.push((next_page_pk, false, true));
    } else {
        expected.push((cur_page_pk, false, true));
    }
    expected.extend([
        (policy.mint, false, false),
        (source_token_account, false, true),
        (st.user_authority, true, false),
        (vault_pk, false, true),
        (LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
    ]);
    if is_genesis || is_rollover {
        expected.push((policy.sponsor_pk, true, true));
        expected.push((Pubkey::default(), false, false));
    }

    // Require unique accounts in pool_ix (V1 require_unique_accounts).
    let mut ix_unique = BTreeSet::new();
    for (pk, _, _) in &expected {
        if !ix_unique.insert(*pk) {
            return Err("duplicate account in reconstructed AS2D layout".into());
        }
    }
    if pool_ix.accounts != expected {
        return Err("AS2D account list, order, or privileges do not match canonical SPL layout".into());
    }

    // Reject any extra unreferenced accounts in the v0 message static_account_keys.
    let mut allowed_keys = BTreeSet::new();
    allowed_keys.insert(policy.sponsor_pk);
    for ix in &st.msg.instructions {
        allowed_keys.insert(ix.program_id);
        for (pk, _, _) in &ix.accounts {
            allowed_keys.insert(*pk);
        }
    }
    if st.msg.keys.iter().any(|k| !allowed_keys.contains(k)) {
        return Err("unreferenced extra account key in sponsored deposit message".into());
    }

    Ok(ValidatedCosignDeposit {
        lane_id: st.lane_id,
        amount: st.amount,
        source_token_account,
        user_authority: st.user_authority,
        is_genesis_or_rollover: is_genesis || is_rollover,
        priority_lamports: st.priority_lamports,
    })
}

// ============================================================================
// Relayer Config, Admission Limits, and Durable Progress Board (Defects D4/D5)
// ============================================================================

#[derive(Clone)]
struct Config {
    listen: String,
    rpc_url: String,
    funding: SigningKey,
    deposit_sponsor: Option<SigningKey>,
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
    cosign_per_hour: u32,
    cosign_spend_lamports_per_hour: u64,
    test_upload_delay_ms: u64,
}

struct LimitWindow {
    start: Instant,
    submits: u32,
    cosigns: u32,
    start_funding_total: Option<u64>,
    start_sponsor_total: Option<u64>,
}

struct Flight {
    id: String,
    accounts: Option<[Pubkey; 3]>,
}

struct Limiter {
    max_in_flight: usize,
    submit_per_hour: u32,
    spend_lamports_per_hour: u64,
    cosign_per_hour: u32,
    cosign_spend_lamports_per_hour: u64,
    window: Mutex<LimitWindow>,
    flights: Mutex<Vec<Flight>>,
}

impl Limiter {
    fn new(cfg: &Config) -> Self {
        Self {
            max_in_flight: cfg.max_in_flight,
            submit_per_hour: cfg.submit_per_hour,
            spend_lamports_per_hour: cfg.spend_lamports_per_hour,
            cosign_per_hour: cfg.cosign_per_hour,
            cosign_spend_lamports_per_hour: cfg.cosign_spend_lamports_per_hour,
            window: Mutex::new(LimitWindow {
                start: Instant::now(),
                submits: 0,
                cosigns: 0,
                start_funding_total: None,
                start_sponsor_total: None,
            }),
            flights: Mutex::new(Vec::new()),
        }
    }

    fn reset_if_expired(w: &mut LimitWindow) {
        if w.start.elapsed() >= Duration::from_secs(3600) {
            *w = LimitWindow {
                start: Instant::now(),
                submits: 0,
                cosigns: 0,
                start_funding_total: None,
                start_sponsor_total: None,
            };
        }
    }

    fn admit_submit(
        &self,
        rpc_url: &str,
        funding_pk: Pubkey,
        id: &str,
        need: u64,
    ) -> Result<(), (u16, &'static str)> {
        let mut flights = self.flights.lock().map_err(|_| (503, "busy"))?;
        let mut w = self.window.lock().map_err(|_| (503, "busy"))?;
        Self::reset_if_expired(&mut w);
        if w.submits >= self.submit_per_hour {
            return Err((429, "rate limit"));
        }
        if flights.len() >= self.max_in_flight {
            return Err((503, "busy"));
        }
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
        .map_err(|_| (503, "balance unavailable"))?;
        let vals = snap["value"]
            .as_array()
            .filter(|a| a.len() == keys.len())
            .ok_or((503, "balance unavailable"))?;
        let lamports = |i: usize| -> u64 {
            if vals[i].is_null() {
                0
            } else {
                vals[i]["lamports"].as_u64().unwrap_or(0)
            }
        };
        let funding_bal = lamports(0);
        let (mut held, mut outstanding, mut at) = (0u64, 0u64, 1usize);
        for f in flights.iter() {
            let mut h = 0u64;
            if f.accounts.is_some() {
                for i in at..at + 3 {
                    h = h.saturating_add(lamports(i));
                }
                at += 3;
            }
            held = held.saturating_add(h);
            outstanding = outstanding.saturating_add(need.saturating_sub(h));
        }
        let total = funding_bal.saturating_add(held);
        let start = *w.start_funding_total.get_or_insert(total);
        if start.saturating_sub(total) >= self.spend_lamports_per_hour {
            return Err((429, "spend limit"));
        }
        if funding_bal < outstanding.saturating_add(need) {
            return Err((503, "insufficient funding balance"));
        }
        flights.push(Flight {
            id: id.to_string(),
            accounts: None,
        });
        w.submits += 1;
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

    fn admit_cosign(
        &self,
        rpc_url: &str,
        sponsor_pk: Pubkey,
        max_tx_cost: u64,
    ) -> Result<(), (u16, &'static str)> {
        let mut w = self.window.lock().map_err(|_| (503, "busy"))?;
        Self::reset_if_expired(&mut w);
        if w.cosigns >= self.cosign_per_hour {
            return Err((429, "cosign rate limit"));
        }
        let bal = rpc_call(
            rpc_url,
            "getBalance",
            json!([sponsor_pk.to_string(), {"commitment": "confirmed"}]),
        )
        .ok()
        .and_then(|v| v["value"].as_u64())
        .ok_or((503, "sponsor balance unavailable"))?;
        let start = *w.start_sponsor_total.get_or_insert(bal);
        if start.saturating_sub(bal) >= self.cosign_spend_lamports_per_hour {
            return Err((429, "sponsor spend limit"));
        }
        if bal < max_tx_cost {
            return Err((503, "insufficient sponsor balance"));
        }
        w.cosigns += 1;
        Ok(())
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
        })
    }
}

struct BoardStore {
    map: Mutex<BTreeMap<String, Progress>>,
    status_dir: PathBuf,
}

impl BoardStore {
    fn load(recovery_dir: &Path) -> Self {
        let status_dir = recovery_dir.join("status");
        let _ = fs::create_dir_all(&status_dir);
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
                            // Any job that was still in flight before a restart has unknown outcome.
                            if prog.outcome.is_none() {
                                prog.outcome = Some("unknown".into());
                                prog.error = Some("relayer restarted while job in flight".into());
                            }
                            map.insert(stem.to_string(), prog);
                        }
                    }
                }
            }
        }
        Self {
            map: Mutex::new(map),
            status_dir,
        }
    }

    fn insert(&self, id: &str, prog: Progress) {
        let j = prog.to_json().to_string();
        if let Ok(mut m) = self.map.lock() {
            m.insert(id.to_string(), prog);
        }
        let _ = durable_write(&self.status_dir.join(format!("{id}.json")), j.as_bytes());
    }

    fn update(&self, id: &str, f: impl FnOnce(&mut Progress)) {
        let j_opt = {
            let Ok(mut m) = self.map.lock() else {
                return;
            };
            if let Some(p) = m.get_mut(id) {
                f(p);
                Some(p.to_json().to_string())
            } else {
                None
            }
        };
        if let Some(j) = j_opt {
            let _ = durable_write(&self.status_dir.join(format!("{id}.json")), j.as_bytes());
        }
    }

    fn get(&self, id: &str) -> Option<Progress> {
        self.map.lock().ok()?.get(id).cloned()
    }
}

type Board = Arc<BoardStore>;

// ============================================================================
// Submission Parsing, Carrier Integrity & On-Chain Preflight (Defect D4)
// ============================================================================

struct ParsedSubmission {
    request: PairForestTerminalRequest24,
    request_bytes: [u8; TERMINAL_REQUEST_24_BYTES],
    afterstate: PairVerifiedAfterstate24,
    afterstate_bytes: Vec<u8>,
    proof: Vec<u8>,
    hints: [u8; W24_BUMP_HINTS_BYTES],
    carrier: Vec<u8>,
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

fn validate_envelope_header(env: &[u8], is_recipient: bool) -> Result<(), String> {
    let (expected_len, kind, kem_id) = if is_recipient {
        (
            RECIPIENT_ENVELOPE_24_BYTES,
            ENVELOPE_KIND_RECIPIENT_24,
            XWING_HPKE_KEM_ID,
        )
    } else {
        (
            CHANGE_ENVELOPE_24_BYTES,
            ENVELOPE_KIND_CHANGE_24,
            SYMMETRIC_KEM_ID_NONE,
        )
    };
    if env.len() != expected_len
        || env[0..4] != NOTE_ENVELOPE_24_MAGIC
        || env[4] != NOTE_ENVELOPE_24_VERSION
        || env[5] != kind
        || u16::from_be_bytes([env[6], env[7]]) != kem_id
        || u16::from_be_bytes([env[8], env[9]]) != HKDF_SHA256_KDF_ID
        || u16::from_be_bytes([env[10], env[11]]) != CHACHA20_POLY1305_AEAD_ID
        || u16::from_be_bytes([env[12], env[13]]) != NOTE_AEAD_CIPHERTEXT_24_BYTES
        || env[14] != 0
        || (is_recipient && env[15] != 0)
    {
        return Err("invalid inner ASNE v2 envelope header".into());
    }
    Ok(())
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

/// Strictly decode and validate an `AS2REL01` submission against relayer policy BEFORE
/// any RPC call or funding (ports V1 `PublicationRequest::decode`, Defect D4).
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
    let request_bytes: [u8; TERMINAL_REQUEST_24_BYTES] =
        body[off..off + TERMINAL_REQUEST_24_BYTES].try_into().unwrap();
    off += TERMINAL_REQUEST_24_BYTES;
    let request = PairForestTerminalRequest24::decode(&request_bytes)
        .map_err(|_| "bad request24")?;
    let afterstate_bytes = body[off..off + TREE_STATE_24_BYTES].to_vec();
    off += TREE_STATE_24_BYTES;
    let afterstate = PairVerifiedAfterstate24::decode(&afterstate_bytes)
        .map_err(|_| "bad afterstate24")?;
    if afterstate.next_pair_index == 0 {
        return Err("invalid afterstate next_pair_index 0".into());
    }
    let proof = body[off..off + PROOF_BYTES].to_vec();
    off += PROOF_BYTES;
    let hints: [u8; W24_BUMP_HINTS_BYTES] =
        body[off..off + W24_BUMP_HINTS_BYTES].try_into().unwrap();
    off += W24_BUMP_HINTS_BYTES;
    let carrier_len = u16::from_le_bytes(body[off..off + 2].try_into().unwrap()) as usize;
    off += 2;
    if body.len() != off + carrier_len {
        return Err("carrier length framing mismatch".into());
    }
    let carrier = body[off..off + carrier_len].to_vec();

    // Check pool program, verifier profile/release, and derived output lane.
    if request.pool != pol.pool.to_bytes() {
        return Err("request pool program mismatch".into());
    }
    if request.verifier_profile != pol.profile || request.verifier_release != pol.release {
        return Err("verifier profile or release mismatch".into());
    }
    let derived_lane = pair_forest_output_lane_24(&request.payment.nullifier())
        .map_err(|_| "invalid nullifier")?;
    if request.output_lane != derived_lane {
        return Err("request output_lane mismatch".into());
    }

    let (withdrawal, expected_fee, actual_fee, actual_payout, actual_asset, p_pool, p_dom, d_digest) =
        match request.payment {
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
    // Canonical ASC8 v2 carrier + delivery_digest check before funding anything.
    validate_carrier_v2(&carrier, withdrawal, &d_digest)?;

    Ok(ParsedSubmission {
        request,
        request_bytes,
        afterstate,
        afterstate_bytes,
        proof,
        hints,
        carrier,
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
}

/// Pre-funding on-chain validation (Defect D4): verifies that the B1 nullifier marker does not
/// already exist, the live output lane matches `afterstate.next_pair_index - 1`, the checkpoint
/// matches `anchor_root`, and bump hints match live PDAs. Returns `409 Conflict` on replay or
/// stale lane with ZERO transactions sent and ZERO lamports spent.
fn preflight_submission(cfg: &Config, sub: &ParsedSubmission) -> Result<PreflightContext, PreflightError> {
    let master = pool_v1_pair_forest_master_address(&cfg.pool, &cfg.mint).0;
    let ckpt_pk =
        pool_v1_pair_forest_checkpoint_address(&cfg.pool, &master, sub.request.checkpoint_sequence)
            .0;
    let lane_pk = pool_v1_pair_forest_lane_address(&cfg.pool, &master, sub.request.output_lane)
        .map_err(|e| PreflightError::BadState(format!("lane pda: {e:?}")))?
        .0;
    let nf_bytes = encode_digest24_canonical(&sub.request.payment.nullifier());
    let (marker_pk, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&cfg.pool, &master, &nf_bytes)
            .map_err(|e| PreflightError::BadState(format!("marker pda: {e:?}")))?;

    // Batch-read marker, lane, and checkpoint in one RPC call at the same slot.
    let multi = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[marker_pk.to_string(), lane_pk.to_string(), ckpt_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    )
    .map_err(PreflightError::BadState)?;
    let vals = multi["value"]
        .as_array()
        .filter(|a| a.len() == 3)
        .ok_or_else(|| PreflightError::BadState("getMultipleAccounts bad response".into()))?;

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
        return Err(PreflightError::BadState("output lane account missing".into()));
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
        return Err(PreflightError::StaleLane("checkpoint account missing".into()));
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
        return Err(PreflightError::StaleLane("checkpoint root or sequence mismatch".into()));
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
        return Err(PreflightError::StaleLane("page bump hints do not match live lane".into()));
    }

    let blob_len = TREE_STATE_24_BYTES + PROOF_BYTES;
    let proof_rent = rpc_call(
        &cfg.rpc_url,
        "getMinimumBalanceForRentExemption",
        json!([blob_len]),
    )
    .map_err(PreflightError::BadState)?
    .as_u64()
    .ok_or_else(|| PreflightError::BadState("proof rent".into()))?;
    let vcheck_rent = rpc_call(&cfg.rpc_url, "getMinimumBalanceForRentExemption", json!([1768]))
        .map_err(PreflightError::BadState)?
        .as_u64()
        .ok_or_else(|| PreflightError::BadState("vcheck rent".into()))?;
    let marker_rent = rpc_call(&cfg.rpc_url, "getMinimumBalanceForRentExemption", json!([48]))
        .map_err(PreflightError::BadState)?
        .as_u64()
        .ok_or_else(|| PreflightError::BadState("marker rent".into()))?;
    let page_rent = if is_rollover {
        rpc_call(&cfg.rpc_url, "getMinimumBalanceForRentExemption", json!([5184]))
            .map_err(PreflightError::BadState)?
            .as_u64()
            .ok_or_else(|| PreflightError::BadState("page rent".into()))?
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
    })
}

// ============================================================================
// Staging Upload, Atomic Settlement, and Guaranteed Stage-4 Cleanup (Defect D4)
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
/// Runs on BOTH success AND every failure path after Stage 1 funding so zero staging rent
/// lamports are ever orphaned (Defect D4).
fn cleanup_staging(
    cfg: &Config,
    base_kp: &SigningKey,
    seed_str: &str,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
    base_recovery_file: &Path,
) -> (Option<String>, u64) {
    let base_pk = pk_of(base_kp);
    let funding_pk = pk_of(&cfg.funding);
    let mut close_ixs = Vec::new();
    if let Ok(multi) = rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[proof_pk.to_string(), vcheck_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        if let Some(vals) = multi["value"].as_array() {
            if vals.len() == 2 {
                if !vals[0].is_null() && vals[0]["owner"].as_str() == Some(&cfg.upload.to_string())
                {
                    close_ixs.push(upload_close_ix(cfg.upload, proof_pk, base_pk, seed_str));
                }
                if !vals[1].is_null()
                    && vals[1]["owner"].as_str() == Some(&cfg.verifier.to_string())
                {
                    close_ixs.push(verifier_close_checkpoint_ix(
                        cfg.verifier,
                        vcheck_pk,
                        base_pk,
                        seed_str,
                    ));
                }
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
            let sweep_ix = solana_program::system_instruction::transfer(&base_pk, &funding_pk, amount);
            if send_v1_tx(&cfg.rpc_url, &[sweep_ix], &[base_kp], false).is_ok() {
                swept = amount;
            }
        }
    }
    // Remove persisted base key only once staging accounts are closed and base balance is drained.
    let remaining = rpc_call(
        &cfg.rpc_url,
        "getBalance",
        json!([base_pk.to_string(), {"commitment":"confirmed"}]),
    )
    .ok()
    .and_then(|v| v["value"].as_u64())
    .unwrap_or(u64::MAX);
    if remaining <= 5000 {
        let _ = fs::remove_file(base_recovery_file);
    }
    (close_sig, swept)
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
    // Inspect live chain state directly: LiteSVM verifier CPI rejects stale lane snapshots with
    // `InvalidAccountData`, which cannot be distinguished from other errors by string alone.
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
    let reg_pk = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
        &cfg.registry,
        &pf.master,
        &sub.request.verifier_profile,
        &sub.request.verifier_release,
    )
    .0;

    let mut base_seed = [0u8; 32];
    getrandom::fill(&mut base_seed).unwrap();
    let base_kp = SigningKey::from_bytes(&base_seed);
    let base_pk = pk_of(&base_kp);
    let mut seed_rand = [0u8; 16];
    getrandom::fill(&mut seed_rand).unwrap();
    let seed_str = hex_encode(&seed_rand);
    let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.upload).unwrap();
    let vcheck_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &cfg.verifier).unwrap();

    // Durably persist throwaway base seed BEFORE Stage 1 funding (crash recovery).
    let base_recovery_file = cfg.recovery_dir.join(format!("{base_pk}.base"));
    if let Err(e) = durable_write(&base_recovery_file, &base_seed) {
        board.update(&id, |p| {
            p.outcome = Some("unknown".into());
            p.error = Some(format!("base key retention failed: {e}"));
        });
        limiter.release_flight(&id);
        return;
    }
    limiter.set_flight_accounts(&id, [base_pk, proof_pk, vcheck_pk]);

    let mut funded = false;
    let stage1_to_3 = (|| -> Result<(u64, String), String> {
        let mut blob = Vec::with_capacity(TREE_STATE_24_BYTES + PROOF_BYTES);
        blob.extend_from_slice(&sub.afterstate_bytes);
        blob.extend_from_slice(&sub.proof);

        // Stage 1: fund base + create proof_acct (66,220 B) + create vcheck (1,768 B)
        set_plan("fund", 1);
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
        let (open_sig, _, _) = send_v1_tx(&cfg.rpc_url, &open_ixs, &[&cfg.funding, &base_kp], false)?;
        note_tx("fund", &open_sig, "confirmed", None);

        // Stage 2: upload 66,220 B in 3,600 B chunks (19 txs)
        let chunks: Vec<(u32, &[u8])> = blob
            .chunks(UPLOAD_WRITE_CHUNK)
            .enumerate()
            .map(|(i, c)| ((i * UPLOAD_WRITE_CHUNK) as u32, c))
            .collect();
        set_plan("upload", chunks.len());
        for (idx, (offset, chunk)) in chunks.into_iter().enumerate() {
            if idx == 0 && cfg.test_upload_delay_ms > 0 {
                thread::sleep(Duration::from_millis(cfg.test_upload_delay_ms));
            }
            let wix = upload_write_ix(cfg.upload, proof_pk, base_pk, &seed_str, offset, chunk);
            let (wsig, _, _) = send_v1_tx(&cfg.rpc_url, &[wix], &[&base_kp], false)?;
            note_tx("upload", &wsig, "confirmed", None);
        }

        // Stage 3: ONE atomic [ASC8, ASQ2] verification + settlement transaction under 1,299,999 CU.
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

        let (verify_sig, verify_cu, ret_data_opt) =
            send_v1_tx(&cfg.rpc_url, &terminal_ixs, &[&base_kp], true)?;
        let ret_data = ret_data_opt.ok_or("missing ASR24V01 return data")?;
        if PairForestTerminalResult24::decode(&ret_data).is_err() {
            return Err(format!(
                "invalid ASR24V01 return data ({} bytes)",
                ret_data.len()
            ));
        }
        let ret_sha = hex_encode(&Sha256::digest(&ret_data));
        note_tx("verify", &verify_sig, "finalized", Some(verify_cu));
        Ok((verify_cu, ret_sha))
    })();

    // Stage 4: ALWAYS close proof_acct & vcheck and sweep base_pk back to funding on EVERY path!
    let (close_sig, swept) = if funded {
        set_plan("close", 1);
        let res = cleanup_staging(&cfg, &base_kp, &seed_str, proof_pk, vcheck_pk, &base_recovery_file);
        if let Some(ref sig) = res.0 {
            note_tx("close", sig, "confirmed", None);
        }
        res
    } else {
        let _ = fs::remove_file(&base_recovery_file);
        (None, 0)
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
            let outcome = classify_stage3_failure(&cfg, &pf, &sub, &e);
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

fn respond(stream: &mut TcpStream, status: u16, ctype: &str, body: &[u8]) {
    let reason = match status {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        409 => "Conflict",
        429 => "Too Many Requests",
        503 => "Service Unavailable",
        _ => "Error",
    };
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: {ctype}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(body);
}

fn handle_cosign_deposit(
    stream: &mut TcpStream,
    cfg: &Config,
    limiter: &Limiter,
    body: &[u8],
) {
    let Some(sp) = &cfg.deposit_sponsor else {
        respond(stream, 404, "application/json", br#"{"error":"deposit sponsor not configured"}"#);
        return;
    };
    let req_v: Value = match serde_json::from_slice(body) {
        Ok(v) => v,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"bad json"}"#);
            return;
        }
    };
    let Some(msg_hex) = req_v.get("message").and_then(Value::as_str) else {
        respond(stream, 400, "application/json", br#"{"error":"missing message"}"#);
        return;
    };
    if msg_hex.len() > 8192 {
        respond(stream, 400, "application/json", br#"{"error":"message too large"}"#);
        return;
    }
    let raw = match hex_decode(msg_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"bad message hex"}"#);
            return;
        }
    };

    let sp_pk = pk_of(sp);
    let policy = CosignPolicy {
        sponsor_pk: sp_pk,
        pool: cfg.pool,
        mint: cfg.mint,
        asset_id: cfg.asset_id,
        max_priority_lamports: MAX_SPONSOR_PRIORITY_LAMPORTS,
    };

    // Step 1: Full Solana v0 message decode + instruction/program/AS2D structural check.
    let st = match validate_cosign_structural(&raw, &policy) {
        Ok(s) => s,
        Err(why) => {
            let body = json!({"error": why}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    };

    // Step 2: Read live lane and source token account from chain to verify exact SPL account
    // layout (genesis/same-page/rollover) and sufficient depositor token balance.
    let multi = match rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[st.lane_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(e) => {
            let body = json!({"error": format!("lane rpc failed: {e}")}).to_string();
            respond(stream, 503, "application/json", body.as_bytes());
            return;
        }
    };
    let lane_val = &multi["value"][0];
    if lane_val.is_null() || lane_val["owner"].as_str() != Some(&cfg.pool.to_string()) {
        respond(stream, 400, "application/json", br#"{"error":"deposit lane missing"}"#);
        return;
    }
    let lane_raw = match lane_val["data"][0]
        .as_str()
        .and_then(|s| STANDARD.decode(s).ok())
    {
        Some(b) => b,
        None => {
            respond(stream, 400, "application/json", br#"{"error":"lane data missing"}"#);
            return;
        }
    };
    let lane_state = match PairForestLaneState24::decode(&lane_raw) {
        Ok(l) => l,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"lane decode failed"}"#);
            return;
        }
    };

    let validated = match validate_cosign_against_lane(&st, &policy, lane_state.tree.next_leaf_index)
    {
        Ok(v) => v,
        Err(why) => {
            let body = json!({"error": why}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    };

    // Step 3: Verify on-chain source SPL token account ownership, mint, initialized state, and balance.
    let src_acct = match rpc_call(
        &cfg.rpc_url,
        "getAccountInfo",
        json!([validated.source_token_account.to_string(), {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(_) => {
            respond(stream, 503, "application/json", br#"{"error":"source token rpc failed"}"#);
            return;
        }
    };
    let src_val = &src_acct["value"];
    if src_val.is_null()
        || src_val["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
    {
        respond(stream, 400, "application/json", br#"{"error":"invalid source SPL token account"}"#);
        return;
    }
    let src_raw = match src_val["data"][0]
        .as_str()
        .and_then(|s| STANDARD.decode(s).ok())
    {
        Some(b) if b.len() == 165 => b,
        _ => {
            respond(stream, 400, "application/json", br#"{"error":"source token account layout invalid"}"#);
            return;
        }
    };
    let token_mint = &src_raw[0..32];
    let token_owner = &src_raw[32..64];
    let token_amount = u64::from_le_bytes(src_raw[64..72].try_into().unwrap());
    let token_state = src_raw[108];
    let required_raw = u64::from(validated.amount).saturating_mul(cfg.unit);
    if token_mint != cfg.mint.as_ref()
        || token_owner != validated.user_authority.as_ref()
        || token_state != 1
        || token_amount < required_raw
    {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"source token account mint, owner, state, or balance mismatch"}"#,
        );
        return;
    }

    // Step 4: Require and verify the depositor's Ed25519 signature over the exact v0 message.
    let Some(user_sig_hex) = req_v.get("user_signature").and_then(Value::as_str) else {
        respond(stream, 400, "application/json", br#"{"error":"missing user_signature"}"#);
        return;
    };
    let user_sig_bytes: [u8; 64] = match hex_decode_fixed(user_sig_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"bad user_signature hex"}"#);
            return;
        }
    };
    let user_vk = match VerifyingKey::from_bytes(&validated.user_authority.to_bytes()) {
        Ok(vk) => vk,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"invalid user pubkey"}"#);
            return;
        }
    };
    let user_ed_sig = Ed25519Signature::from_bytes(&user_sig_bytes);
    if user_vk.verify_strict(&raw, &user_ed_sig).is_err() {
        respond(stream, 400, "application/json", br#"{"error":"invalid user_signature"}"#);
        return;
    }

    // Step 5: Enforce sponsor hourly rate limit and spend cap.
    let est_rent = if validated.is_genesis_or_rollover {
        rpc_call(&cfg.rpc_url, "getMinimumBalanceForRentExemption", json!([5184]))
            .ok()
            .and_then(|v| v.as_u64())
            .unwrap_or(50_000_000)
    } else {
        0
    };
    let max_tx_cost = 10_000u64
        .saturating_add(validated.priority_lamports)
        .saturating_add(est_rent);
    if let Err((code, why)) = limiter.admit_cosign(&cfg.rpc_url, sp_pk, max_tx_cost) {
        let body = json!({"error": why}).to_string();
        respond(stream, code, "application/json", body.as_bytes());
        return;
    }

    // Step 6: Produce sponsor signature and simulate the complete 2-signer transaction BEFORE
    // returning the signature so failing deposits never receive sponsor signatures.
    let sp_sig = sp.sign(&raw).to_bytes();
    let mut wire = Vec::with_capacity(1 + 64 + 64 + raw.len());
    wire.push(2u8);
    wire.extend_from_slice(&sp_sig);
    wire.extend_from_slice(&user_sig_bytes);
    wire.extend_from_slice(&raw);
    let sim = match rpc_call(
        &cfg.rpc_url,
        "simulateTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(e) => {
            let body = json!({"error": format!("cosign simulation rpc failed: {e}")}).to_string();
            respond(stream, 503, "application/json", body.as_bytes());
            return;
        }
    };
    if !sim["value"]["err"].is_null() {
        let body = json!({"error": "deposit simulation rejected", "sim_err": sim["value"]["err"]})
            .to_string();
        respond(stream, 400, "application/json", body.as_bytes());
        return;
    }

    let resp = json!({
        "signature": hex_encode(&sp_sig),
        "pubkey": sp_pk.to_string(),
        "lane": validated.lane_id,
    })
    .to_string();
    respond(stream, 200, "application/json", resp.as_bytes());
}

fn handle_client(mut stream: TcpStream, cfg: Config, board: Board, limiter: Arc<Limiter>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(15)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;
    while header_end.is_none() {
        let Ok(n) = stream.read(&mut chunk) else {
            return;
        };
        if n == 0 {
            return;
        }
        buf.extend_from_slice(&chunk[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = Some(pos + 4);
            let hdr_str = String::from_utf8_lossy(&buf[..pos]);
            for line in hdr_str.lines() {
                if let Some(v) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    content_len = v.trim().parse().unwrap_or(0);
                }
            }
            if content_len > 75_000 {
                respond(&mut stream, 400, "text/plain", b"body too large");
                return;
            }
        }
        if buf.len() > 80_000 {
            return;
        }
    }
    let body_start = header_end.unwrap();
    while buf.len() < body_start + content_len {
        let Ok(n) = stream.read(&mut chunk) else {
            return;
        };
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&chunk[..n]);
    }
    let first_line = String::from_utf8_lossy(&buf[..body_start])
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let mut parts = first_line.split_whitespace();
    let method = parts.next().unwrap_or("");
    let path = parts.next().unwrap_or("");
    let body = &buf[body_start..buf.len().min(body_start + content_len)];

    if method == "GET" && path == "/fees" {
        let mut resp = json!({
            "payout_account": cfg.payout_account.to_string(),
            "fee_table": [[cfg.asset_id, cfg.transfer_fee, cfg.withdrawal_fee]],
        });
        if cfg.mint != NATIVE_SOL_ASSET_MINT {
            if let Some(sp) = &cfg.deposit_sponsor {
                resp["deposit_sponsor"] = json!(pk_of(sp).to_string());
            }
        }
        let body_str = resp.to_string();
        respond(&mut stream, 200, "application/json", body_str.as_bytes());
        return;
    }

    if method == "POST" && path == "/cosign-deposit" {
        handle_cosign_deposit(&mut stream, &cfg, &limiter, body);
        return;
    }

    if method == "GET" && path.starts_with("/status/") {
        let id = &path["/status/".len()..];
        if let Some(p) = board.get(id) {
            let resp = p.to_json().to_string();
            respond(&mut stream, 200, "application/json", resp.as_bytes());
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
        let pol = SubmissionPolicy::from_config(&cfg);
        let sub = match parse_and_validate_submission(body, &pol) {
            Ok(s) => s,
            Err(e) => {
                let body = json!({"error": e}).to_string();
                respond(&mut stream, 400, "application/json", body.as_bytes());
                return;
            }
        };

        // Pre-funding on-chain check: replay / stale lane / bad checkpoint rejected with 0 lamports spent!
        let pf = match preflight_submission(&cfg, &sub) {
            Ok(p) => p,
            Err(PreflightError::AlreadySpent(e)) => {
                let body = json!({"outcome": "already_spent", "error": e}).to_string();
                respond(&mut stream, 409, "application/json", body.as_bytes());
                return;
            }
            Err(PreflightError::StaleLane(e)) => {
                let body = json!({"outcome": "reprove", "error": e}).to_string();
                respond(&mut stream, 409, "application/json", body.as_bytes());
                return;
            }
            Err(PreflightError::BadState(e)) => {
                let body = json!({"error": e}).to_string();
                respond(&mut stream, 400, "application/json", body.as_bytes());
                return;
            }
        };

        let mut id_bytes = [0u8; 8];
        getrandom::fill(&mut id_bytes).unwrap();
        let id = hex_encode(&id_bytes);

        if let Err((code, why)) =
            limiter.admit_submit(&cfg.rpc_url, pk_of(&cfg.funding), &id, pf.need_lamports)
        {
            let body = json!({"error": why}).to_string();
            respond(&mut stream, code, "application/json", body.as_bytes());
            return;
        }

        board.insert(&id, Progress::default());
        let cfg2 = cfg.clone();
        let board2 = board.clone();
        let lim2 = limiter.clone();
        let id2 = id.clone();
        thread::spawn(move || process_payment(cfg2, board2, lim2, id2, sub, pf));
        let resp = json!({"id": id}).to_string();
        respond(&mut stream, 200, "application/json", resp.as_bytes());
        return;
    }

    respond(&mut stream, 404, "application/json", br#"{"error":"not found"}"#);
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
    fs::create_dir_all(&recovery_dir).expect("create recovery dir");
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

    let cfg = Config {
        listen: v["listen"].as_str().unwrap().to_string(),
        rpc_url: v["rpc_url"].as_str().unwrap().to_string(),
        funding: load_key(Path::new(v["funding_key_path"].as_str().unwrap())),
        deposit_sponsor: v
            .get("deposit_sponsor_key_path")
            .and_then(Value::as_str)
            .map(|s| load_key(Path::new(s))),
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
        cosign_per_hour: lim_u64("cosign_per_hour", 200) as u32,
        cosign_spend_lamports_per_hour: lim_u64("cosign_spend_lamports_per_hour", 500_000_000),
        test_upload_delay_ms,
    };

    let board: Board = Arc::new(BoardStore::load(&recovery_dir));
    let limiter = Arc::new(Limiter::new(&cfg));
    let listener = TcpListener::bind(&cfg.listen).expect("bind");
    println!("relayer_v2 listening on {}", cfg.listen);
    for stream in listener.incoming().flatten() {
        let c = cfg.clone();
        let b = board.clone();
        let l = limiter.clone();
        thread::spawn(move || handle_client(stream, c, b, l));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_pool::pair_forest_w24::encode_pair_forest_deposit_w24_instruction_with_payload;
    use aspis_statement::pool_v1::f5w24_types::{PrivateTransferPublic24, WithdrawalPublic24};
    use solana_program::{
        hash::Hash,
        message::{v0, VersionedMessage},
    };

    fn test_policy() -> CosignPolicy {
        CosignPolicy {
            sponsor_pk: Pubkey::new_from_array([0x10; 32]),
            pool: Pubkey::new_from_array([0x41; 32]),
            mint: Pubkey::new_from_array([0x22; 32]),
            asset_id: 77,
            max_priority_lamports: MAX_SPONSOR_PRIORITY_LAMPORTS,
        }
    }

    fn build_valid_spl_deposit_msg(
        pol: &CosignPolicy,
        user: Pubkey,
        src_tok: Pubkey,
        live_seq: u64,
        cu_price_micro: Option<u64>,
    ) -> Vec<u8> {
        let owner_key = [M31(3); 10];
        let salt = [M31(5); 10];
        let amount = 500u32;
        let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
            &owner_key,
            &salt,
            amount,
            &[0u8; 152],
        )
        .unwrap();
        let cm = note_commitment_24(&owner_key, amount, M31(pol.asset_id), &salt);
        let lane_id = pair_forest_output_lane_24(&cm).unwrap();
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
        let dep_ix = Instruction {
            program_id: pol.pool,
            accounts: accs,
            data: ix_data,
        };
        let mut cu_lim = vec![2u8];
        cu_lim.extend_from_slice(&STRICT_CU_LIMIT.to_le_bytes());
        let mut ixs = vec![Instruction {
            program_id: p(COMPUTE_BUDGET),
            accounts: vec![],
            data: cu_lim,
        }];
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

    /// Regression test for Defect D1 & D8: valid SPL deposits (normal, genesis, rollover, and
    /// bounded priority fee) pass, while ADV-7c sponsor drain, native SOL, excessive priority fee,
    /// wrong account layout, extra instruction, and wrong signer flags are all rejected.
    #[test]
    fn d1_d8_cosign_validator_rejects_drain_and_accepts_valid_spl() {
        let pol = test_policy();
        let user = Pubkey::new_from_array([0x33; 32]);
        let src_tok = Pubkey::new_from_array([0x44; 32]);
        let attacker = Pubkey::new_from_array([0x99; 32]);

        // Valid normal (seq=5), genesis (seq=0), rollover (seq=127), and bounded priority fee (50,000 micro-lamports/CU ~ 65,000 lamports <= 100,000).
        for (seq, price) in [(0u64, None), (5, None), (127, None), (5, Some(50_000))] {
            let raw = build_valid_spl_deposit_msg(&pol, user, src_tok, seq, price);
            let st = validate_cosign_structural(&raw, &pol).expect("structural ok");
            let val = validate_cosign_against_lane(&st, &pol, seq).expect("lane ok");
            assert_eq!(val.amount, 500);
            assert_eq!(val.user_authority, user);
            assert_eq!(val.source_token_account, src_tok);
            assert_eq!(val.is_genesis_or_rollover, seq == 0 || seq == 127);
        }

        // Exact ADV-7c exploit: SystemProgram::transfer(sponsor -> attacker, 10 SOL) + spl_noop(POOL_ID || "AS2D")!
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
        assert!(
            validate_cosign_structural(&drain_msg, &pol).is_err(),
            "ADV-7c sponsor drain MUST be rejected"
        );

        // Excess priority fee (> 100,000 lamports) rejected.
        let high_fee_raw = build_valid_spl_deposit_msg(&pol, user, src_tok, 5, Some(500_000));
        assert!(validate_cosign_structural(&high_fee_raw, &pol).is_err());

        // Native SOL policy rejected.
        let mut native_pol = pol.clone();
        native_pol.mint = NATIVE_SOL_ASSET_MINT;
        let raw_normal = build_valid_spl_deposit_msg(&pol, user, src_tok, 5, None);
        assert!(validate_cosign_structural(&raw_normal, &native_pol).is_err());

        // Wrong lane sequence (genesis message submitted against non-genesis seq=5) rejected because
        // sponsor rent-payer slot is forbidden on non-genesis/non-rollover deposits!
        let genesis_raw = build_valid_spl_deposit_msg(&pol, user, src_tok, 0, None);
        let st_gen = validate_cosign_structural(&genesis_raw, &pol).unwrap();
        assert!(validate_cosign_against_lane(&st_gen, &pol, 5).is_err());
    }

    /// Regression test for Defect D4: `parse_and_validate_submission` rejects wrong pool,
    /// wrong domain, tampered ASC8 carrier / delivery_digest, and F4 non-zero zero-fee hints
    /// before any RPC call or funding.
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

        // Build a valid withdrawal carrier (360 bytes) and matching delivery_digest.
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
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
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

        // Flipped byte in ASC8 carrier -> delivery_digest mismatch -> rejected before funding.
        let mut bad_car = carrier.clone();
        bad_car[ASC8_V2_HEADER_BYTES + 20] ^= 1;
        assert!(parse_and_validate_submission(&make_body(&good_req, &bad_car, [255, 0, 0, 254]), &pol).is_err());

        // Wrong pool program -> rejected before funding.
        let mut bad_pool_req = good_req.clone();
        bad_pool_req.pool = [0x99; 32];
        assert!(parse_and_validate_submission(&make_body(&bad_pool_req, &carrier, [255, 0, 0, 254]), &pol).is_err());

        // Zero-fee transfer with non-zero vault hint -> rejected before funding (F4 parity).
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
        let r_env = &mut tcar[ASC8_V2_HEADER_BYTES..ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES];
        r_env[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
        r_env[4] = NOTE_ENVELOPE_24_VERSION;
        r_env[5] = ENVELOPE_KIND_RECIPIENT_24;
        r_env[6..8].copy_from_slice(&XWING_HPKE_KEM_ID.to_be_bytes());
        r_env[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
        r_env[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
        r_env[12..14].copy_from_slice(&NOTE_AEAD_CIPHERTEXT_24_BYTES.to_be_bytes());
        tcar[ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES..].copy_from_slice(&carrier[ASC8_V2_HEADER_BYTES..]);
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
            payment: PaymentPublic24::PrivateTransfer(PrivateTransferPublic24 {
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
}

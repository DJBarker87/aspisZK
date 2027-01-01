//! Aspis V2 Pool setup, 8-lane provisioning, AS2C checkpointing, and adversarial
//! duplicate-salt deposit helper for local `solana-test-validator` testing.
//!
//! Supports BOTH native SOL pools (`asset_id = 1`, `unit = 1_000_000`) and legacy
//! SPL token pools (`asset_id = 77`, `unit = 1_000`, `--spl`).

use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::{
    encode_pair_forest_checkpoint_w24_instruction, encode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_initialize_w24_instruction,
};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_token_account_address, PoolInitializationV1,
    LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT, NATIVE_SOL_TOKEN_PROGRAM_ID,
};
use aspis_statement::pool_v1::f5w24_types::{
    PairForestLaneState24, ROOT_PAGE_24_CAPACITY,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    decode_digest24_canonical, derive_auth_key_24, derive_deposit_salt_24, note_commitment_24, split_owner,
    Digest24,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, VersionedMessage},
    pubkey::Pubkey,
    sysvar,
};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    thread,
    time::{Duration, Instant},
};

const LOADER_V3: &str = "BPFLoaderUpgradeab1e11111111111111111111111";
const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
const DOMAIN: [u8; 32] = [
    0x82, 0x00, 0xb5, 0xa3, 0x70, 0x70, 0xe6, 0x62, 0x83, 0xf8, 0xe0, 0x51, 0x97, 0x53, 0x42, 0x57,
    0xec, 0x9a, 0xbe, 0x2c, 0x80, 0xb7, 0x61, 0xbb, 0x1b, 0x61, 0x67, 0xe6, 0x81, 0xed, 0x9d, 0x64,
];
const POLICY_BINDING: [u8; 32] = [7; 32];
const MIN_DELAY_SLOTS: u64 = 10;
const PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
const RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
];

fn p(s: &str) -> Pubkey {
    Pubkey::from_str(s).unwrap_or_else(|e| panic!("invalid pubkey {s}: {e}"))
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
fn ix(program_id: Pubkey, accounts: Vec<AccountMeta>, data: impl AsRef<[u8]>) -> Instruction {
    Instruction {
        program_id,
        accounts,
        data: data.as_ref().to_vec(),
    }
}
fn cu_limit(limit: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&limit.to_le_bytes());
    ix(p(COMPUTE_BUDGET), vec![], data)
}
fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn hex_decode(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
fn load_key(path: &Path) -> SigningKey {
    let raw = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw).unwrap();
        arr[..32].try_into().unwrap()
    };
    SigningKey::from_bytes(&seed)
}
fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}

fn rpc_call(endpoint: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let mut child = Command::new("curl")
        .args(["-sS", "--max-time", "30", "-H", "Content-Type: application/json", "--data-binary", "@-", endpoint])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("curl: {e}"))?;
    child.stdin.as_mut().unwrap().write_all(body.as_bytes()).map_err(|e| format!("{e}"))?;
    let out = child.wait_with_output().map_err(|e| format!("{e}"))?;
    if !out.status.success() {
        return Err(format!("curl failed: {}", String::from_utf8_lossy(&out.stderr)));
    }
    let v: Value = serde_json::from_slice(&out.stdout).map_err(|e| format!("json: {e}"))?;
    if !v["error"].is_null() {
        return Err(format!("RPC {method}: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

fn get_account_opt(endpoint: &str, addr: Pubkey, owner: Pubkey) -> Result<Option<Vec<u8>>, String> {
    let v = rpc_call(endpoint, "getAccountInfo", json!([addr.to_string(), {"encoding":"base64","commitment":"finalized"}]))?;
    if v["value"].is_null() {
        return Ok(None);
    }
    if v["value"]["owner"].as_str() != Some(&owner.to_string()) {
        return Err(format!("owner mismatch on {addr}: {:?}", v["value"]["owner"]));
    }
    let data = STANDARD.decode(v["value"]["data"][0].as_str().ok_or("missing data")?).map_err(|e| format!("{e}"))?;
    Ok(Some(data))
}

fn send_and_finalize(endpoint: &str, label: &str, ixs: &[Instruction], signers: &[&SigningKey]) -> Result<(String, u64), String> {
    let payer_pk = pk_of(signers[0]);
    let bh_s = rpc_call(endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| format!("{e}"))?;
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer_pk, ixs, &[], bh).map_err(|e| format!("compile {label}: {e:?}"))?,
    );
    let raw_msg = msg.serialize();
    let mut wire = Vec::with_capacity(1 + signers.len() * 64 + raw_msg.len());
    wire.push(signers.len() as u8);
    for s in signers {
        wire.extend_from_slice(&s.sign(&raw_msg).to_bytes());
    }
    wire.extend_from_slice(&raw_msg);
    let sig = rpc_call(
        endpoint,
        "sendTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc_call(endpoint, "getSignatureStatuses", json!([[sig], {"searchTransactionHistory": true}]))?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("{label} ({sig}) failed: {}", row["err"]));
            }
            if row["confirmationStatus"].as_str() == Some("finalized") {
                let tx = rpc_call(endpoint, "getTransaction", json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":1}]))?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                return Ok((sig, cu));
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err(format!("{label} ({sig}) timed out"))
}

fn spl_create_mint_ixs(payer: Pubkey, mint: Pubkey, mint_auth: Pubkey, decimals: u8, rent: u64) -> Vec<Instruction> {
    #[allow(deprecated)]
    let create = solana_program::system_instruction::create_account(
        &payer,
        &mint,
        rent,
        82,
        &LEGACY_SPL_TOKEN_PROGRAM_ID,
    );
    let mut data = Vec::with_capacity(35);
    data.push(0u8); // InitializeMint
    data.push(decimals);
    data.extend_from_slice(mint_auth.as_ref());
    data.push(0u8); // COption::None freeze_authority
    let init = ix(
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        vec![rw(mint), ro(sysvar::rent::ID)],
        data,
    );
    vec![create, init]
}

fn spl_create_token_acct_ixs(payer: Pubkey, acct: Pubkey, mint: Pubkey, owner: Pubkey, rent: u64) -> Vec<Instruction> {
    #[allow(deprecated)]
    let create = solana_program::system_instruction::create_account(
        &payer,
        &acct,
        rent,
        165,
        &LEGACY_SPL_TOKEN_PROGRAM_ID,
    );
    let init = ix(
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        vec![rw(acct), ro(mint), ro(owner), ro(sysvar::rent::ID)],
        [1u8], // InitializeAccount
    );
    vec![create, init]
}

fn spl_mint_to_ix(mint: Pubkey, dest: Pubkey, mint_auth: Pubkey, amount: u64) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(7u8); // MintTo
    data.extend_from_slice(&amount.to_le_bytes());
    ix(
        LEGACY_SPL_TOKEN_PROGRAM_ID,
        vec![rw(mint), rw(dest), signer(mint_auth, false)],
        data,
    )
}

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn digest24(&mut self) -> Digest24 {
        core::array::from_fn(|_| loop {
            let w = (self.u64() >> 33) as u32;
            if w < P {
                break M31(w);
            }
        })
    }
}

fn arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn fetch_rpc_account_raw(
    endpoint: &str,
    pk: &Pubkey,
    slice: Option<(usize, usize)>,
) -> Result<Option<v2_wallet_service::deposit_limits::RpcAccountRaw>, String> {
    let mut opts = json!({"encoding": "base64", "commitment": "confirmed"});
    if let Some((off, len)) = slice {
        opts["dataSlice"] = json!({"offset": off, "length": len});
    }
    let v = rpc_call(endpoint, "getAccountInfo", json!([pk.to_string(), opts]))?;
    let val = &v["value"];
    if val.is_null() {
        return Ok(None);
    }
    let owner = p(val["owner"].as_str().ok_or("account owner")?);
    let lamports = val["lamports"].as_u64().unwrap_or(0);
    let data = STANDARD
        .decode(val["data"][0].as_str().ok_or("account data")?)
        .map_err(|e| format!("{e}"))?;
    Ok(Some(v2_wallet_service::deposit_limits::RpcAccountRaw {
        owner,
        data,
        lamports,
    }))
}

fn detect_deposit_limits(
    endpoint: &str,
    pool: &Pubkey,
    master: &Pubkey,
    args: &[String],
) -> Result<(v2_wallet_service::deposit_limits::PoolDepositLimitsDetection, Option<v2_wallet_service::deposit_limits::RpcAccountRaw>), String> {
    let mode = match arg_val(args, "--deposit-limits") {
        Some(s) => v2_wallet_service::deposit_limits::DepositLimitsMode::parse(&s)?,
        None => v2_wallet_service::deposit_limits::DepositLimitsMode::Auto,
    };
    v2_wallet_service::deposit_limits::detect_pool_deposit_limits(
        pool,
        master,
        mode,
        |pk, slice| fetch_rpc_account_raw(endpoint, pk, slice),
    )
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).ok_or("usage: setup_v2 <setup|checkpoint|inject-deposit|limits|set-limits> ...")?;
    let endpoint = arg_val(&args, "--rpc").ok_or("--rpc required")?;
    let pool = p(&arg_val(&args, "--pool").ok_or("--pool required")?);
    let expected_genesis = arg_val(&args, "--expected-genesis");

    if let Some(exp) = &expected_genesis {
        let actual = rpc_call(&endpoint, "getGenesisHash", json!([]))?
            .as_str()
            .ok_or("genesis")?
            .to_string();
        if &actual != exp {
            return Err(format!("genesis mismatch: expected {exp}, got {actual}"));
        }
    }

    if cmd == "limits" {
        let mint = arg_val(&args, "--mint").map(|s| p(&s)).unwrap_or(NATIVE_SOL_ASSET_MINT);
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let (det, limits_acct) = detect_deposit_limits(&endpoint, &pool, &master, &args)?;
        let limits_pda = v2_wallet_service::deposit_limits::pool_v24_deposit_limits_address(&pool, &master).0;
        let decoded = limits_acct
            .as_ref()
            .filter(|a| a.owner == pool && !a.data.is_empty())
            .map(|a| v2_wallet_service::deposit_limits::decode_deposit_limits_account_v1(&a.data))
            .transpose()?;
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "pool": pool.to_string(),
                "mint": mint.to_string(),
                "master": master.to_string(),
                "limits_pda": limits_pda.to_string(),
                "supports_limits": det.supports_limits,
                "source": det.source,
                "deploy_slot": det.deploy_slot,
                "elf_sha256": det.elf_sha256,
                "upgrade_authority": det.upgrade_authority.map(|x| x.to_string()),
                "initialized": decoded.is_some(),
                "paused": decoded.map_or(false, |d| d.paused),
                "max_deposit": decoded.map_or(0, |d| d.max_deposit),
                "max_total": decoded.map_or(0, |d| d.max_total),
            }))
            .unwrap()
        );
        return Ok(());
    }

    if cmd == "set-limits" {
        let mint = arg_val(&args, "--mint").map(|s| p(&s)).unwrap_or(NATIVE_SOL_ASSET_MINT);
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let auth_path = arg_val(&args, "--authority")
            .map(PathBuf::from)
            .or_else(|| arg_val(&args, "--key-dir").map(|d| PathBuf::from(d).join("authority.key")))
            .ok_or("--authority (or --key-dir with authority.key) required")?;
        let authority = load_key(&auth_path);
        let auth_pk = pk_of(&authority);
        let paused = match arg_val(&args, "--paused") {
            Some(s) => matches!(s.trim().to_ascii_lowercase().as_str(), "true" | "1" | "yes" | "on"),
            None => args.iter().any(|a| a == "--paused"),
        };
        let max_deposit: u64 = arg_val(&args, "--max-deposit")
            .map(|s| s.parse().map_err(|_| "bad --max-deposit"))
            .transpose()?
            .unwrap_or(0);
        let max_total: u64 = arg_val(&args, "--max-total")
            .map(|s| s.parse().map_err(|_| "bad --max-total"))
            .transpose()?
            .unwrap_or(0);
        let limits_ix = v2_wallet_service::deposit_limits::build_set_deposit_limits_instruction_v1(
            pool,
            master,
            auth_pk,
            paused,
            max_deposit,
            max_total,
        );
        let limits_pda = v2_wallet_service::deposit_limits::pool_v24_deposit_limits_address(&pool, &master).0;
        let (sig, cu) = send_and_finalize(&endpoint, "as2l-set-limits", &[cu_limit(1_299_999), limits_ix], &[&authority])?;
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "signature": sig,
                "compute_units": cu,
                "pool": pool.to_string(),
                "mint": mint.to_string(),
                "master": master.to_string(),
                "limits_pda": limits_pda.to_string(),
                "authority": auth_pk.to_string(),
                "paused": paused,
                "max_deposit": max_deposit,
                "max_total": max_total,
            }))
            .unwrap()
        );
        return Ok(());
    }

    let key_dir = PathBuf::from(arg_val(&args, "--key-dir").ok_or("--key-dir required")?);

    let payer = load_key(&key_dir.join("payer.key"));
    let payer_pk = pk_of(&payer);

    if cmd == "checkpoint" {
        let mint = arg_val(&args, "--mint").map(|s| p(&s)).unwrap_or(NATIVE_SOL_ASSET_MINT);
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let lanes: [Pubkey; 8] = core::array::from_fn(|i| pool_v1_pair_forest_lane_address(&pool, &master, i as u8).unwrap().0);
        let master_bytes = get_account_opt(&endpoint, master, pool)?.ok_or("master missing")?;
        let state = decode_pool_v1_pair_forest_master_v1(&master_bytes).map_err(|e| format!("{e:?}"))?;
        let seq = state.next_checkpoint_sequence;
        let cp = pool_v1_pair_forest_checkpoint_address(&pool, &master, seq).0;
        let mut accs = vec![rw(master)];
        accs.extend(lanes.iter().copied().map(ro));
        accs.extend([rw(cp), signer(payer_pk, true), ro(Pubkey::default())]);
        let ixs = vec![cu_limit(1_299_999), ix(pool, accs, encode_pair_forest_checkpoint_w24_instruction())];
        let (sig, cu) = send_and_finalize(&endpoint, &format!("as2c-{seq}"), &ixs, &[&payer])?;
        println!("{seq} {cp} {sig} {cu}");
        return Ok(());
    }

    if cmd == "inject-deposit" {
        let mint = arg_val(&args, "--mint").map(|s| p(&s)).unwrap_or(NATIVE_SOL_ASSET_MINT);
        let is_native = mint == NATIVE_SOL_ASSET_MINT;
        let asset_id: u32 = arg_val(&args, "--asset-id").and_then(|s| s.parse().ok()).unwrap_or(if is_native { 1 } else { 77 });
        let owner_bytes: [u8; 40] = hex_decode(&arg_val(&args, "--owner-hex").ok_or("--owner-hex")?).try_into().map_err(|_| "owner len")?;
        let amount: u32 = arg_val(&args, "--amount").ok_or("--amount")?.parse().map_err(|_| "amount")?;
        let lane_id: u8 = arg_val(&args, "--lane").and_then(|s| s.parse().ok()).unwrap_or(0);
        if lane_id >= 8 {
            return Err("lane must be in 0..8".into());
        }
        let owner = decode_digest24_canonical(&owner_bytes).map_err(|_| "owner canonical")?;
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let lane_pk = pool_v1_pair_forest_lane_address(&pool, &master, lane_id).unwrap().0;
        let lane_raw = get_account_opt(&endpoint, lane_pk, pool)?.ok_or("lane missing")?;
        let lane_state = PairForestLaneState24::decode(&lane_raw).map_err(|_| "lane decode")?;
        let expected_leaf_index: u64 = match arg_val(&args, "--expected-leaf-index") {
            Some(s) => s.parse().map_err(|_| "expected-leaf-index")?,
            None => lane_state.tree.next_leaf_index,
        };
        let salt = derive_deposit_salt_24(lane_id, expected_leaf_index);
        let _cm = note_commitment_24(&owner, amount, M31(asset_id), &salt);
        let cur_page_num = lane_state.tree.next_leaf_index / (ROOT_PAGE_24_CAPACITY as u64);
        let next_page_num = (lane_state.tree.next_leaf_index + 1) / (ROOT_PAGE_24_CAPACITY as u64);
        let cur_page = pool_v1_root_page_address(&pool, &lane_pk, cur_page_num).0;
        let next_page = pool_v1_root_page_address(&pool, &lane_pk, next_page_num).0;
        let data = encode_pair_forest_deposit_w24_instruction(&owner, amount, lane_id, expected_leaf_index).map_err(|e| format!("{e:?}"))?;
        let mut accs = vec![ro(master), rw(lane_pk)];
        if next_page_num != cur_page_num {
            accs.push(ro(cur_page));
            accs.push(rw(next_page));
        } else {
            accs.push(rw(cur_page));
        }
        if is_native {
            let vault = pool_v1_native_vault_address(&pool, &master).0;
            accs.extend([signer(payer_pk, true), rw(vault), ro(Pubkey::default())]);
        } else {
            let src_token = p(&arg_val(&args, "--source-token").ok_or("--source-token")?);
            let vault = pool_v1_vault_token_account_address(&pool, &master).0;
            accs.extend([ro(mint), rw(src_token), signer(payer_pk, false), rw(vault), ro(LEGACY_SPL_TOKEN_PROGRAM_ID)]);
            if lane_state.tree.next_leaf_index == 0 || next_page_num != cur_page_num {
                accs.extend([signer(payer_pk, true), ro(Pubkey::default())]);
            }
        }
        let (det, _) = detect_deposit_limits(&endpoint, &pool, &master, &args)?;
        if det.supports_limits {
            let limits_pda = v2_wallet_service::deposit_limits::pool_v24_deposit_limits_address(&pool, &master).0;
            accs.push(ro(limits_pda));
        }
        let (sig, cu) = send_and_finalize(&endpoint, "inject-as2d", &[cu_limit(1_299_999), ix(pool, accs, data)], &[&payer])?;
        println!("{sig} {cu}");
        return Ok(());
    }

    if cmd != "setup" {
        return Err(format!("unknown command {cmd}"));
    }

    let is_spl = args.iter().any(|a| a == "--spl");
    let record_dir = PathBuf::from(arg_val(&args, "--record-dir").ok_or("--record-dir required")?);
    let registry = p(&arg_val(&args, "--registry").ok_or("--registry required")?);
    let verifier = p(&arg_val(&args, "--verifier").ok_or("--verifier required")?);
    let upload = p(&arg_val(&args, "--upload").ok_or("--upload required")?);
    let reg_hash: [u8; 32] = hex_decode(&arg_val(&args, "--registry-hash").ok_or("--registry-hash")?).try_into().map_err(|_| "reg hash len")?;
    let ver_hash: [u8; 32] = hex_decode(&arg_val(&args, "--verifier-hash").ok_or("--verifier-hash")?).try_into().map_err(|_| "ver hash len")?;
    let delay: u64 = arg_val(&args, "--activation-delay").and_then(|s| s.parse().ok()).unwrap_or(12);

    let governance = load_key(&key_dir.join("governance.key"));
    let gov_pk = pk_of(&governance);
    let user = load_key(&key_dir.join("user.key"));
    let user_pk = pk_of(&user);
    let payout_key = load_key(&key_dir.join("payout.key"));
    let payout_owner_pk = pk_of(&payout_key);

    let mut extra_spl = json!({});
    let (mint, token_program, asset_id, unit, payer_src_token, dep_auth_kp) = if is_spl {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).unwrap();
        let mint_kp = SigningKey::from_bytes(&seed);
        let mint_pk = pk_of(&mint_kp);
        let mut da_seed = [0u8; 32];
        getrandom::fill(&mut da_seed).unwrap();
        let da_kp = SigningKey::from_bytes(&da_seed);
        let da_pk = pk_of(&da_kp);
        let mint_rent = rpc_call(&endpoint, "getMinimumBalanceForRentExemption", json!([82]))?.as_u64().unwrap();
        let acct_rent = rpc_call(&endpoint, "getMinimumBalanceForRentExemption", json!([165]))?.as_u64().unwrap();
        let mut ixs = spl_create_mint_ixs(payer_pk, mint_pk, payer_pk, 6, mint_rent);
        send_and_finalize(&endpoint, "spl-create-mint", &ixs, &[&payer, &mint_kp])?;

        // Create token accounts for provisioning authority (distinct from rent payer), user (shields), payout (fees), dest1 & dest2 (withdrawals)
        let mut make_ata = |owner_pk: Pubkey, mint_amount: u64, tag: &str| -> Result<Pubkey, String> {
            let mut s = [0u8; 32];
            getrandom::fill(&mut s).unwrap();
            let kp = SigningKey::from_bytes(&s);
            let pk = pk_of(&kp);
            ixs = spl_create_token_acct_ixs(payer_pk, pk, mint_pk, owner_pk, acct_rent);
            if mint_amount > 0 {
                ixs.push(spl_mint_to_ix(mint_pk, pk, payer_pk, mint_amount));
            }
            send_and_finalize(&endpoint, tag, &ixs, &[&payer, &kp])?;
            Ok(pk)
        };
        let payer_ta = make_ata(da_pk, 50_000 * 1_000, "spl-payer-ta")?;
        let user_ta = make_ata(user_pk, 50_000 * 1_000, "spl-user-ta")?;
        let payout_ta = make_ata(payout_owner_pk, 0, "spl-payout-ta")?;
        let dest1_ta = make_ata(user_pk, 0, "spl-dest1-ta")?;
        let dest2_ta = make_ata(user_pk, 0, "spl-dest2-ta")?;
        extra_spl = json!({
            "payer_token_account": payer_ta.to_string(),
            "source_token_account": user_ta.to_string(),
            "payout_token_account": payout_ta.to_string(),
            "dest1_token_account": dest1_ta.to_string(),
            "dest2_token_account": dest2_ta.to_string(),
        });
        (mint_pk, LEGACY_SPL_TOKEN_PROGRAM_ID, 77u32, 1_000u64, Some(payer_ta), Some(da_kp))
    } else {
        (NATIVE_SOL_ASSET_MINT, NATIVE_SOL_TOKEN_PROGRAM_ID, 1u32, 1_000_000u64, None, None)
    };

    let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
    let lanes: [Pubkey; 8] = core::array::from_fn(|i| pool_v1_pair_forest_lane_address(&pool, &master, i as u8).unwrap().0);
    let vault = if is_spl {
        pool_v1_vault_token_account_address(&pool, &master).0
    } else {
        pool_v1_native_vault_address(&pool, &master).0
    };
    let reg = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&registry, &master).0;
    let entry = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE).0;
    let loader = p(LOADER_V3);
    let rd = Pubkey::find_program_address(&[registry.as_ref()], &loader).0;
    let vd = Pubkey::find_program_address(&[verifier.as_ref()], &loader).0;

    // 1. Registry init + schedule + activate + freeze
    if get_account_opt(&endpoint, reg, registry)?.is_none() {
        let ixs = vec![ix(
            registry,
            vec![rw(reg), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default()), ro(registry), ro(rd)],
            aspis_registry::encode_initialize_registry_v2(master.to_bytes(), POLICY_BINDING, MIN_DELAY_SLOTS, reg_hash),
        )];
        send_and_finalize(&endpoint, "reg-init", &ixs, &[&payer, &governance])?;
    }
    let reg_state = decode_verifier_registry_v2(&get_account_opt(&endpoint, reg, registry)?.unwrap()).unwrap();
    let mut next_gen = reg_state.generation;
    let act_slot = if let Some(raw) = get_account_opt(&endpoint, entry, registry)? {
        decode_verifier_registry_entry_v2(&raw).unwrap().activation_slot
    } else {
        let cur = rpc_call(&endpoint, "getSlot", json!([{"commitment":"processed"}]))?.as_u64().unwrap();
        let slot = cur + delay;
        let ixs = vec![
            cu_limit(1_299_999),
            ix(
                registry,
                vec![rw(reg), rw(entry), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default()), ro(verifier), ro(vd)],
                aspis_registry::encode_schedule_profile_v2(next_gen, verifier.to_bytes(), PROFILE, RELEASE, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, slot, ver_hash),
            ),
        ];
        send_and_finalize(&endpoint, "reg-schedule", &ixs, &[&payer, &governance])?;
        next_gen += 1;
        slot
    };
    let entry_state = decode_verifier_registry_entry_v2(&get_account_opt(&endpoint, entry, registry)?.unwrap()).unwrap();
    if entry_state.status == VerifierEntryStatusV1::Pending {
        while rpc_call(&endpoint, "getSlot", json!([{"commitment":"finalized"}]))?.as_u64().unwrap() < act_slot + 1 {
            thread::sleep(Duration::from_millis(250));
        }
        let ixs = vec![ix(
            registry,
            vec![rw(reg), rw(entry), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v2(aspis_registry::RegistryMutationOpcodeV1::Activate, next_gen).unwrap(),
        )];
        send_and_finalize(&endpoint, "reg-activate", &ixs, &[&payer, &governance])?;
        next_gen += 1;
    }
    let reg_state2 = decode_verifier_registry_v2(&get_account_opt(&endpoint, reg, registry)?.unwrap()).unwrap();
    if !reg_state2.is_immutable() {
        let ixs = vec![ix(
            registry,
            vec![rw(reg), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v2(aspis_registry::RegistryMutationOpcodeV1::Freeze, next_gen).unwrap(),
        )];
        send_and_finalize(&endpoint, "reg-freeze", &ixs, &[&payer, &governance])?;
    }

    // 2. AS2I Initialize width-24 Pool
    let mut as2i_cu = 0u64;
    if get_account_opt(&endpoint, master, pool)?.is_none() {
        let init = PoolInitializationV1 {
            asset_mint: mint.to_bytes(),
            token_program: token_program.to_bytes(),
            deployment_domain: DOMAIN,
            asset_id: M31(asset_id),
            verifier_policy: VerifierPolicyV1 {
                registry_program: registry.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: POLICY_BINDING,
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
            },
        };
        let mut accs = vec![rw(master)];
        accs.extend(lanes.iter().copied().map(rw));
        if is_spl {
            accs.extend([ro(mint), rw(vault), ro(LEGACY_SPL_TOKEN_PROGRAM_ID)]);
        } else {
            accs.push(rw(vault));
        }
        accs.extend([signer(payer_pk, true), ro(Pubkey::default())]);
        let data = encode_pair_forest_initialize_w24_instruction(&init).map_err(|e| format!("{e:?}"))?;
        let (_sig, cu) = send_and_finalize(&endpoint, "as2i-init", &[cu_limit(1_299_999), ix(pool, accs, data)], &[&payer])?;
        as2i_cu = cu;
    }

    // 3. Provision all 8 lanes via AS2D (1 unit per lane so page 0 exists everywhere)
    let (prov_limits_det, _) = detect_deposit_limits(&endpoint, &pool, &master, &args)?;
    let prov_limits_pda = v2_wallet_service::deposit_limits::pool_v24_deposit_limits_address(&pool, &master).0;
    let mut rng = Rng(if is_spl { 0x2026_1220_5910 } else { 0x2026_1220_5010 });
    let mut as2d_peak_cu = 0u64;
    for target_lane in 0..8u8 {
        let lane_pk = lanes[usize::from(target_lane)];
        let lane_raw = get_account_opt(&endpoint, lane_pk, pool)?.ok_or("lane missing")?;
        let lane_state = PairForestLaneState24::decode(&lane_raw).map_err(|_| "lane decode")?;
        if lane_state.tree.next_leaf_index > 0 {
            continue;
        }
        let _salt = derive_deposit_salt_24(target_lane, 0);
        let nk = rng.digest24();
        let sk = rng.digest24();
        let owner = split_owner(&derive_auth_key_24(&sk), &nk);
        let page0 = pool_v1_root_page_address(&pool, &lane_pk, 0).0;
        let data = encode_pair_forest_deposit_w24_instruction(&owner, 1, target_lane, 0).map_err(|e| format!("{e:?}"))?;
        let (mut accs, signers_vec): (Vec<AccountMeta>, Vec<&SigningKey>) = if is_spl {
            let da = dep_auth_kp.as_ref().unwrap();
            (
                vec![
                    ro(master), rw(lane_pk), rw(page0), ro(mint), rw(payer_src_token.unwrap()),
                    signer(pk_of(da), false), rw(vault), ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                    signer(payer_pk, true), ro(Pubkey::default()),
                ],
                vec![&payer, da],
            )
        } else {
            (
                vec![ro(master), rw(lane_pk), rw(page0), signer(payer_pk, true), rw(vault), ro(Pubkey::default())],
                vec![&payer],
            )
        };
        if prov_limits_det.supports_limits {
            accs.push(ro(prov_limits_pda));
        }
        let (_sig, cu) = send_and_finalize(&endpoint, &format!("as2d-prov-{target_lane}"), &[cu_limit(1_299_999), ix(pool, accs, data)], &signers_vec)?;
        as2d_peak_cu = as2d_peak_cu.max(cu);
    }

    // 4. AS2C Checkpoint 0
    let mut as2c_cu = 0u64;
    let master_state = decode_pool_v1_pair_forest_master_v1(&get_account_opt(&endpoint, master, pool)?.unwrap()).unwrap();
    if !master_state.has_checkpoint {
        let cp0 = pool_v1_pair_forest_checkpoint_address(&pool, &master, 0).0;
        let mut accs = vec![rw(master)];
        accs.extend(lanes.iter().copied().map(ro));
        accs.extend([rw(cp0), signer(payer_pk, true), ro(Pubkey::default())]);
        let (_sig, cu) = send_and_finalize(&endpoint, "as2c-0", &[cu_limit(1_299_999), ix(pool, accs, encode_pair_forest_checkpoint_w24_instruction())], &[&payer])?;
        as2c_cu = cu;
    }

    let genesis = rpc_call(&endpoint, "getGenesisHash", json!([]))?.as_str().unwrap().to_string();
    fs::create_dir_all(&record_dir).map_err(|e| format!("{e}"))?;
    let mut demo = json!({
        "pool": pool.to_string(),
        "pool_account": master.to_string(),
        "mint": mint.to_string(),
        "token_program": token_program.to_string(),
        "vault": vault.to_string(),
        "lanes": lanes.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "registry": registry.to_string(),
        "verifier": verifier.to_string(),
        "upload": upload.to_string(),
        "asset_id": asset_id,
        "unit": unit,
        "domain": hex_encode(&DOMAIN),
        "genesis_hash": genesis,
        "display": if is_spl {
            json!({"symbol": "SPL", "per": 1000, "unit": 1000, "decimals": 3})
        } else {
            json!({"symbol": "SOL", "per": 1000, "unit": 1000000, "decimals": 3})
        },
        "setup_cu": {
            "as2i": as2i_cu,
            "as2d_provision_peak": as2d_peak_cu,
            "as2c_0": as2c_cu,
        },
    });
    if let Some(obj) = extra_spl.as_object() {
        for (k, v) in obj {
            demo[k] = v.clone();
        }
    }
    fs::write(record_dir.join("demo.json"), serde_json::to_string_pretty(&demo).unwrap() + "\n").map_err(|e| format!("{e}"))?;
    println!("setup_v2 OK: master={master} as2i_cu={as2i_cu} as2d_peak_cu={as2d_peak_cu} as2c_cu={as2c_cu}");
    Ok(())
}

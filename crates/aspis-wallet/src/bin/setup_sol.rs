//! Native-SOL pool setup, lane provisioning, and checkpoint publisher.
//!
//! Creates the native-SOL Pool (master, native vault PDA, eight lanes), its V2 verifier registry
//! account and entry naming the immutable verifier `ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq`,
//! and provisions page 0 of every lane (0.001 SOL per lane). Idempotent; supports `--plan` to
//! print every transaction without signing or sending. Verifies cluster genesis hash before
//! signing anything.
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::pool_v1::*;
use aspis_wallet::{
    keeper,
    native::{native_sol_deployment, native_sol_master, native_sol_vault, NATIVE_ASSET_MINT, NATIVE_TOKEN_PROGRAM_ID},
    notes,
    submission::{Finalized, Rpc},
    terminal::Deployment,
    upload::SelectedUpload,
    ChangeNoteKey, Error,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, AddressLookupTableAccount, VersionedMessage},
    pubkey::Pubkey,
};
use std::{
    fs,
    io::Write,
    os::unix::fs::{OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    thread,
    time::{Duration, Instant},
};

const DEFAULT_POOL: &str = "FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t";
const DEFAULT_REGISTRY: &str = "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q";
const DEFAULT_VERIFIER: &str = "ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq";
const DEFAULT_UPLOAD: &str = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
const DEFAULT_DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const REGISTRY_HASH: &str = "7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab";
const VERIFIER_HASH: &str = "e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340";
const PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    171, 236, 133, 28, 206, 63, 197, 225, 87, 78, 218, 242, 231, 36, 130, 19, 204, 69, 61, 48, 89,
    32, 23, 35, 78, 125, 92, 203, 78, 135, 242, 25,
];
const LOADER_V3: &str = "BPFLoaderUpgradeab1e11111111111111111111111";
const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
const DOMAIN: [u8; 32] = [5; 32];
const ASSET_ID: u32 = 77;
const POLICY_BINDING: [u8; 32] = [7; 32];
const MIN_DELAY_SLOTS: u64 = 20;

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
    if w { AccountMeta::new(k, true) } else { AccountMeta::new_readonly(k, true) }
}
fn ix(program_id: Pubkey, accounts: Vec<AccountMeta>, data: impl AsRef<[u8]>) -> Instruction {
    Instruction { program_id, accounts, data: data.as_ref().to_vec() }
}
fn resources(limit: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&limit.to_le_bytes());
    ix(p(COMPUTE_BUDGET), vec![], data)
}
fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn hex_decode(s: &str) -> [u8; 32] {
    assert_eq!(s.len(), 64);
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}
fn durable(path: &Path, data: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let tmp = path.with_extension("tmp");
    {
        let mut f = fs::OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .mode(0o600)
            .open(&tmp)
            .unwrap();
        f.write_all(data).unwrap();
        f.sync_all().unwrap();
    }
    fs::rename(&tmp, path).unwrap();
    if let Some(parent) = path.parent() {
        let _ = fs::File::open(parent).and_then(|d| d.sync_all());
    }
}

/// Load a 32-byte ed25519 seed (raw 32 bytes or 64-byte Solana JSON keypair array). Enforces 0600 permissions.
fn load_key(path: &Path) -> Result<SigningKey, String> {
    let meta = fs::metadata(path).map_err(|e| format!("cannot stat {}: {e}", path.display()))?;
    if meta.permissions().mode() & 0o077 != 0 {
        return Err(format!("refusing key with group/other permissions: {}", path.display()));
    }
    let raw = zeroize::Zeroizing::new(
        fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?,
    );
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.as_slice().try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw)
            .map_err(|e| format!("key {} is neither 32 raw bytes nor JSON array: {e}", path.display()))?;
        if arr.len() != 64 && arr.len() != 32 {
            return Err(format!("key {} JSON array length {} != 32 or 64", path.display(), arr.len()));
        }
        arr[..32].try_into().unwrap()
    };
    let seed = zeroize::Zeroizing::new(seed);
    Ok(SigningKey::from_bytes(&seed))
}

fn rpc_call(endpoint: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let mut child = Command::new("curl")
        .args([
            "-sS",
            "--max-time",
            "30",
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
        .map_err(|e| format!("curl spawn failed: {e}"))?;
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(body.as_bytes())
        .map_err(|e| format!("curl stdin failed: {e}"))?;
    let out = child.wait_with_output().map_err(|e| format!("curl wait failed: {e}"))?;
    if !out.status.success() {
        return Err(format!("curl failed ({}): {}", out.status, String::from_utf8_lossy(&out.stderr)));
    }
    let v: Value = serde_json::from_slice(&out.stdout).map_err(|e| format!("RPC JSON parse: {e}"))?;
    if !v["error"].is_null() {
        return Err(format!("RPC {method} error: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

struct SolRpc {
    endpoint: String,
    payer: Option<SigningKey>,
    governance: Option<SigningKey>,
}

impl SolRpc {
    fn genesis_hash(&self) -> Result<String, String> {
        rpc_call(&self.endpoint, "getGenesisHash", json!([]))?
            .as_str()
            .map(ToString::to_string)
            .ok_or_else(|| "missing genesis hash".to_string())
    }
    fn get_account_opt(&self, address: Pubkey, owner: Pubkey) -> Result<Option<Vec<u8>>, String> {
        let v = rpc_call(
            &self.endpoint,
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
        )?;
        if v["value"].is_null() {
            return Ok(None);
        }
        if v["value"]["owner"].as_str() != Some(&owner.to_string()) {
            return Err(format!(
                "account {address} owned by {:?}, expected {owner}",
                v["value"]["owner"]
            ));
        }
        let b64 = v["value"]["data"][0]
            .as_str()
            .ok_or_else(|| format!("account {address} missing data"))?;
        STANDARD
            .decode(b64)
            .map(Some)
            .map_err(|e| format!("base64 decode: {e}"))
    }
    fn rent_min(&self, bytes: usize) -> Result<u64, String> {
        rpc_call(&self.endpoint, "getMinimumBalanceForRentExemption", json!([bytes]))?
            .as_u64()
            .ok_or_else(|| "missing rent".to_string())
    }
    fn current_slot(&self) -> Result<u64, String> {
        rpc_call(&self.endpoint, "getSlot", json!([{"commitment": "finalized"}]))?
            .as_u64()
            .ok_or_else(|| "missing slot".to_string())
    }
    fn processed_slot(&self) -> Result<u64, String> {
        rpc_call(&self.endpoint, "getSlot", json!([{"commitment": "processed"}]))?
            .as_u64()
            .ok_or_else(|| "missing slot".to_string())
    }
    fn blockhash(&self) -> Result<[u8; 32], String> {
        let v = rpc_call(&self.endpoint, "getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
        let s = v["value"]["blockhash"].as_str().ok_or("missing blockhash")?;
        let h = solana_program::hash::Hash::from_str(s).map_err(|e| format!("bad blockhash: {e}"))?;
        Ok(h.to_bytes())
    }
    fn send_and_finalize(&self, label: &str, ixs: &[Instruction], sign_gov: bool) -> Result<String, String> {
        let payer_key = self.payer.as_ref().ok_or("payer key not loaded")?;
        let payer_pk = Pubkey::new_from_array(payer_key.verifying_key().to_bytes());
        let bh = self.blockhash()?;
        let msg = VersionedMessage::V0(
            v0::Message::try_compile(&payer_pk, ixs, &[], Hash::new_from_array(bh))
                .map_err(|e| format!("compile {label}: {e:?}"))?,
        );
        let raw_msg = msg.serialize();
        let mut sigs = vec![payer_key.sign(&raw_msg).to_bytes()];
        if sign_gov {
            let gov_key = self.governance.as_ref().ok_or("governance key not loaded")?;
            let gov_pk = Pubkey::new_from_array(gov_key.verifying_key().to_bytes());
            if gov_pk != payer_pk {
                sigs.push(gov_key.sign(&raw_msg).to_bytes());
            }
        }
        let mut wire = Vec::with_capacity(1 + sigs.len() * 64 + raw_msg.len());
        wire.push(sigs.len() as u8);
        for s in &sigs {
            wire.extend_from_slice(s);
        }
        wire.extend_from_slice(&raw_msg);
        let encoded = STANDARD.encode(&wire);
        let sig = rpc_call(
            &self.endpoint,
            "sendTransaction",
            json!([encoded, {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("missing signature")?
        .to_string();
        let deadline = Instant::now() + Duration::from_secs(120);
        while Instant::now() < deadline {
            let st = rpc_call(
                &self.endpoint,
                "getSignatureStatuses",
                json!([[sig], {"searchTransactionHistory": true}]),
            )?;
            let row = &st["value"][0];
            if !row.is_null() {
                if !row["err"].is_null() {
                    return Err(format!("{label} ({sig}) failed on chain: {}", row["err"]));
                }
                if row["confirmationStatus"].as_str() == Some("finalized") {
                    return Ok(sig);
                }
            }
            thread::sleep(Duration::from_millis(400));
        }
        Err(format!("{label} ({sig}) timed out waiting for finalized"))
    }
    fn wait_slot(&self, target: u64) -> Result<(), String> {
        let deadline = Instant::now() + Duration::from_secs(300);
        while Instant::now() < deadline {
            let s = self.current_slot()?;
            if s >= target {
                return Ok(());
            }
            thread::sleep(Duration::from_millis(500));
        }
        Err(format!("timed out waiting for slot {target}"))
    }
}

impl Rpc for SolRpc {
    fn rent(&mut self, bytes: usize) -> Result<u64, Error> {
        self.rent_min(bytes).map_err(|_| Error::Failed)
    }
    fn slot(&mut self) -> Result<u64, Error> {
        self.current_slot().map_err(|_| Error::Failed)
    }
    fn recent_slot(&mut self) -> Result<u64, Error> {
        self.current_slot().map_err(|_| Error::Failed)
    }
    fn wait_until_slot(&mut self, target: u64) -> Result<(), Error> {
        self.wait_slot(target).map_err(|_| Error::Failed)
    }
    fn retain_plan(&mut self, _: &[Instruction]) -> Result<(), Error> {
        Ok(())
    }
    fn approve_funding(&mut self, _: Pubkey, _: &SelectedUpload, _: &[Instruction]) -> Result<Finalized, Error> {
        Err(Error::Failed)
    }
    fn execute_batch(
        &mut self,
        _: &[Vec<Instruction>],
        _: &SelectedUpload,
        _: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        Err(Error::Failed)
    }
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        self.get_account_opt(address, owner)
            .map_err(|_| Error::Failed)?
            .ok_or(Error::Failed)
    }
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error> {
        rpc_call(&self.endpoint, "getBalance", json!([address.to_string(), {"commitment": "finalized"}]))
            .ok()
            .and_then(|v| v["value"].as_u64())
            .ok_or(Error::Failed)
    }
    fn fee(&mut self, _: &[Instruction], _: Pubkey) -> Result<u64, Error> {
        Ok(5_000)
    }
}

struct RetainedKeeper<'a> {
    dir: &'a Path,
    lane: u8,
}
impl keeper::RetainKeeper for RetainedKeeper<'_> {
    fn retain_note(&mut self, note: &notes::Note, lane: u8, index: u64) -> Result<(), Error> {
        let name = format!("keeper-lane{}-{index}.json", self.lane);
        let body = json!({
            "key": hex_encode(&aspis_statement::encode_digest_canonical(note.nullifier_key())),
            "owner": hex_encode(note.opening().owner_key()),
            "salt": hex_encode(note.opening().salt()),
            "value": note.opening().value(),
            "lane": lane,
            "index": index
        });
        durable(&self.dir.join(name), body.to_string().as_bytes());
        Ok(())
    }
}

struct Args {
    cmd: String,
    plan: bool,
    rpc: String,
    key_dir: Option<PathBuf>,
    record_dir: Option<PathBuf>,
    pool: Pubkey,
    registry: Pubkey,
    verifier: Pubkey,
    upload: Pubkey,
    expected_genesis: String,
    payer_pub: Option<Pubkey>,
    gov_pub: Option<Pubkey>,
    activation_delay: u64,
}

fn parse_args() -> Result<Args, String> {
    let raw: Vec<String> = std::env::args().collect();
    if raw.len() < 2 {
        return Err("usage: setup_sol <setup|checkpoint> [--plan] --rpc URL [--key-dir DIR] [--record-dir DIR] [--pool ID] [--registry ID] [--verifier ID] [--upload ID] [--expected-genesis HASH] [--activation-delay SLOTS] [--payer PUBKEY] [--governance PUBKEY]".into());
    }
    let cmd = raw[1].clone();
    let mut plan = false;
    let mut rpc = String::new();
    let mut key_dir = None;
    let mut record_dir = None;
    let mut pool = p(DEFAULT_POOL);
    let mut registry = p(DEFAULT_REGISTRY);
    let mut verifier = p(DEFAULT_VERIFIER);
    let mut upload = p(DEFAULT_UPLOAD);
    let mut expected_genesis = DEFAULT_DEVNET_GENESIS.to_string();
    let mut payer_pub = None;
    let mut gov_pub = None;
    let mut activation_delay = 150u64;
    let mut i = 2;
    while i < raw.len() {
        match raw[i].as_str() {
            "--plan" => plan = true,
            "--rpc" => { i += 1; rpc = raw.get(i).ok_or("missing --rpc")?.clone(); }
            "--key-dir" => { i += 1; key_dir = Some(PathBuf::from(raw.get(i).ok_or("missing --key-dir")?)); }
            "--record-dir" => { i += 1; record_dir = Some(PathBuf::from(raw.get(i).ok_or("missing --record-dir")?)); }
            "--pool" => { i += 1; pool = p(raw.get(i).ok_or("missing --pool")?); }
            "--registry" => { i += 1; registry = p(raw.get(i).ok_or("missing --registry")?); }
            "--verifier" => { i += 1; verifier = p(raw.get(i).ok_or("missing --verifier")?); }
            "--upload" => { i += 1; upload = p(raw.get(i).ok_or("missing --upload")?); }
            "--expected-genesis" => { i += 1; expected_genesis = raw.get(i).ok_or("missing --expected-genesis")?.clone(); }
            "--payer" => { i += 1; payer_pub = Some(p(raw.get(i).ok_or("missing --payer")?)); }
            "--governance" => { i += 1; gov_pub = Some(p(raw.get(i).ok_or("missing --governance")?)); }
            "--activation-delay" => { i += 1; activation_delay = raw.get(i).ok_or("missing --activation-delay")?.parse().map_err(|_| "bad --activation-delay")?; }
            other => return Err(format!("unknown arg: {other}")),
        }
        i += 1;
    }
    if rpc.is_empty() {
        return Err("--rpc is required".into());
    }
    Ok(Args {
        cmd,
        plan,
        rpc,
        key_dir,
        record_dir,
        pool,
        registry,
        verifier,
        upload,
        expected_genesis,
        payer_pub,
        gov_pub,
        activation_delay,
    })
}

fn print_planned_tx(step: &str, ixs: &[Instruction], signers: &[&str], est_lamports: u64) {
    println!("PLAN tx [{step}] signers={signers:?} est_cost_lamports={est_lamports}");
    for (idx, ins) in ixs.iter().enumerate() {
        println!(
            "  ix[{idx}] program={} data_len={} accounts={}",
            ins.program_id,
            ins.data.len(),
            ins.accounts.len()
        );
        for (ai, acc) in ins.accounts.iter().enumerate() {
            println!(
                "    acct[{ai}] {} (signer={}, writable={})",
                acc.pubkey, acc.is_signer, acc.is_writable
            );
        }
    }
}

fn run() -> Result<(), String> {
    let args = parse_args()?;
    let mut rpc = SolRpc {
        endpoint: args.rpc.clone(),
        payer: None,
        governance: None,
    };

    // 1. Check cluster genesis hash BEFORE loading keys or signing anything.
    let actual_genesis = rpc.genesis_hash()?;
    if actual_genesis != args.expected_genesis {
        return Err(format!(
            "cluster genesis mismatch: got {actual_genesis}, expected {}; refusing to sign",
            args.expected_genesis
        ));
    }

    let d: Deployment = native_sol_deployment(args.pool, args.registry, args.verifier);
    let master = native_sol_master(&args.pool);
    let vault = native_sol_vault(&args.pool);
    let lanes: Vec<Pubkey> = (0..8u8)
        .map(|l| pool_v1_pair_forest_lane_address(&args.pool, &master, l).unwrap().0)
        .collect();
    let reg = aspis_registry::pool_v1_verifier_registry_v2_address(&args.registry, &master).0;
    let entry = aspis_registry::pool_v1_verifier_entry_v2_address(&args.registry, &master, &PROFILE, &RELEASE).0;

    if !args.plan {
        let kd = args.key_dir.as_ref().ok_or("--key-dir is required when not using --plan")?;
        rpc.payer = Some(load_key(&kd.join("payer.key"))?);
        if args.cmd == "setup" {
            let gov_path = kd.join("governance.key");
            rpc.governance = Some(if gov_path.exists() {
                load_key(&gov_path)?
            } else {
                load_key(&kd.join("payer.key"))?
            });
        }
    } else if let Some(kd) = &args.key_dir {
        if kd.join("payer.key").exists() {
            if let Ok(k) = load_key(&kd.join("payer.key")) {
                rpc.payer = Some(k);
            }
        }
        if kd.join("governance.key").exists() {
            if let Ok(k) = load_key(&kd.join("governance.key")) {
                rpc.governance = Some(k);
            }
        }
    }

    let payer_pk = rpc
        .payer
        .as_ref()
        .map(|k| Pubkey::new_from_array(k.verifying_key().to_bytes()))
        .or(args.payer_pub)
        .unwrap_or_else(Pubkey::default);
    let gov_pk = rpc
        .governance
        .as_ref()
        .map(|k| Pubkey::new_from_array(k.verifying_key().to_bytes()))
        .or(args.gov_pub)
        .unwrap_or(payer_pk);

    if args.cmd == "checkpoint" {
        let master_bytes = rpc
            .get_account_opt(master, args.pool)?
            .ok_or("master account does not exist")?;
        let state = decode_pool_v1_pair_forest_master_v1(&master_bytes)
            .map_err(|e| format!("decode master: {e:?}"))?;
        let sequence = state.next_checkpoint_sequence;
        let cp = pool_v1_pair_forest_checkpoint_address(&args.pool, &master, sequence).0;
        let mut a = vec![rw(master)];
        a.extend(lanes.iter().copied().map(ro));
        a.extend([rw(cp), signer(payer_pk, true), ro(Pubkey::default())]);
        let ixs = vec![resources(1_400_000), ix(args.pool, a, encode_pair_forest_checkpoint_instruction_v1())];
        if args.plan {
            let cp_rent = rpc.rent_min(POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES)?;
            print_planned_tx(&format!("checkpoint-{sequence}"), &ixs, &["payer"], cp_rent + 5_000);
            return Ok(());
        }
        let sig = rpc.send_and_finalize(&format!("checkpoint-{sequence}"), &ixs, false)?;
        println!("{sequence} {cp} {sig}");
        return Ok(());
    }

    if args.cmd != "setup" {
        return Err(format!("unknown command: {}", args.cmd));
    }

    let loader = p(LOADER_V3);
    let rd = Pubkey::find_program_address(&[args.registry.as_ref()], &loader).0;
    let vd = Pubkey::find_program_address(&[args.verifier.as_ref()], &loader).0;
    let rh = hex_decode(REGISTRY_HASH);
    let vh = hex_decode(VERIFIER_HASH);

    let mut reg_state = match rpc.get_account_opt(reg, args.registry)? {
        Some(raw) => Some(decode_verifier_registry_v2(&raw).map_err(|e| format!("decode reg: {e:?}"))?),
        None => None,
    };
    let mut entry_state = match rpc.get_account_opt(entry, args.registry)? {
        Some(raw) => Some(decode_verifier_registry_entry_v2(&raw).map_err(|e| format!("decode entry: {e:?}"))?),
        None => None,
    };

    let mut total_plan_lamports = 0u64;
    let mut txs_sent = Vec::new();
    let mut next_gen = reg_state.as_ref().map(|r| r.generation).unwrap_or(0);

    // Step 1: registry-init
    if reg_state.is_none() {
        let ixs = vec![ix(
            args.registry,
            vec![rw(reg), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default()), ro(args.registry), ro(rd)],
            aspis_registry::encode_initialize_registry_v2(master.to_bytes(), POLICY_BINDING, MIN_DELAY_SLOTS, rh),
        )];
        let est = rpc.rent_min(POOL_V1_VERIFIER_REGISTRY_V2_BYTES)? + 10_000;
        total_plan_lamports += est;
        if args.plan {
            print_planned_tx("registry-init", &ixs, &["payer", "governance"], est);
        } else {
            let sig = rpc.send_and_finalize("registry-init", &ixs, true)?;
            println!("sent registry-init: {sig}");
            txs_sent.push(("registry-init".to_string(), sig));
            reg_state = rpc.get_account_opt(reg, args.registry)?
                .map(|raw| decode_verifier_registry_v2(&raw).unwrap());
            next_gen = reg_state.as_ref().unwrap().generation;
        }
    } else if args.plan {
        println!("SKIP [registry-init]: already exists ({reg})");
    }

    // Step 2: registry-schedule
    let activation_slot = if let Some(es) = &entry_state {
        if args.plan {
            println!("SKIP [registry-schedule]: already exists ({entry}, status={:?})", es.status);
        }
        es.activation_slot
    } else {
        let slot = rpc.processed_slot()? + args.activation_delay;
        let ixs = vec![
            resources(1_400_000),
            ix(
                args.registry,
                vec![rw(reg), rw(entry), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default()), ro(args.verifier), ro(vd)],
                aspis_registry::encode_schedule_profile_v2(
                    next_gen,
                    args.verifier.to_bytes(),
                    PROFILE,
                    RELEASE,
                    POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                    slot,
                    vh,
                ),
            ),
        ];
        let est = rpc.rent_min(POOL_V1_VERIFIER_ENTRY_V2_BYTES)? + 10_000;
        total_plan_lamports += est;
        if args.plan {
            print_planned_tx("registry-schedule", &ixs, &["payer", "governance"], est);
            next_gen += 1;
        } else {
            let sig = rpc.send_and_finalize("registry-schedule", &ixs, true)?;
            println!("sent registry-schedule (activation_slot={slot}): {sig}");
            txs_sent.push(("registry-schedule".to_string(), sig));
            entry_state = rpc.get_account_opt(entry, args.registry)?
                .map(|raw| decode_verifier_registry_entry_v2(&raw).unwrap());
            reg_state = rpc.get_account_opt(reg, args.registry)?
                .map(|raw| decode_verifier_registry_v2(&raw).unwrap());
            next_gen = reg_state.as_ref().unwrap().generation;
        }
        slot
    };

    // Step 3: registry-activate
    let needs_activate = match &entry_state {
        None => true,
        Some(es) => es.status == VerifierEntryStatusV1::Pending,
    };
    if needs_activate {
        let ixs = vec![ix(
            args.registry,
            vec![rw(reg), rw(entry), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v2(aspis_registry::RegistryMutationOpcodeV1::Activate, next_gen)
                .map_err(|e| format!("encode activate: {e:?}"))?,
        )];
        let est = 10_000;
        total_plan_lamports += est;
        if args.plan {
            println!("PLAN wait until slot {}", activation_slot + 1);
            print_planned_tx("registry-activate", &ixs, &["payer", "governance"], est);
            next_gen += 1;
        } else {
            println!("waiting for activation slot {}...", activation_slot + 1);
            rpc.wait_slot(activation_slot + 1)?;
            let sig = rpc.send_and_finalize("registry-activate", &ixs, true)?;
            println!("sent registry-activate: {sig}");
            txs_sent.push(("registry-activate".to_string(), sig));
            reg_state = rpc.get_account_opt(reg, args.registry)?
                .map(|raw| decode_verifier_registry_v2(&raw).unwrap());
            next_gen = reg_state.as_ref().unwrap().generation;
        }
    } else if args.plan {
        println!("SKIP [registry-activate]: entry already active");
    }

    // Step 4: registry-freeze
    let needs_freeze = match &reg_state {
        None => true,
        Some(rs) => !rs.is_immutable(),
    };
    if needs_freeze {
        let ixs = vec![ix(
            args.registry,
            vec![rw(reg), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v2(aspis_registry::RegistryMutationOpcodeV1::Freeze, next_gen)
                .map_err(|e| format!("encode freeze: {e:?}"))?,
        )];
        let est = 10_000;
        total_plan_lamports += est;
        if args.plan {
            print_planned_tx("registry-freeze", &ixs, &["payer", "governance"], est);
        } else {
            let sig = rpc.send_and_finalize("registry-freeze", &ixs, true)?;
            println!("sent registry-freeze: {sig}");
            txs_sent.push(("registry-freeze".to_string(), sig));
        }
    } else if args.plan {
        println!("SKIP [registry-freeze]: registry already immutable");
    }

    // Step 5: pool-init (native SOL: 12 accounts [master, lane0..7, native_vault, payer, system_program])
    let master_exists = rpc.get_account_opt(master, args.pool)?.is_some();
    if !master_exists {
        let initialization = PoolInitializationV1 {
            asset_mint: NATIVE_ASSET_MINT.to_bytes(),
            token_program: NATIVE_TOKEN_PROGRAM_ID.to_bytes(),
            asset_id: M31(ASSET_ID),
            deployment_domain: DOMAIN,
            verifier_policy: VerifierPolicyV1 {
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
                registry_program: args.registry.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: POLICY_BINDING,
            },
        };
        let mut a = vec![rw(master)];
        a.extend(lanes.iter().copied().map(rw));
        a.extend([rw(vault), signer(payer_pk, true), ro(Pubkey::default())]);
        assert_eq!(a.len(), POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT);
        let ixs = vec![
            resources(400_000),
            ix(
                args.pool,
                a,
                encode_pair_forest_initialize_instruction_v1(&initialization)
                    .map_err(|e| format!("encode pool-init: {e:?}"))?,
            ),
        ];
        let est = rpc.rent_min(POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)?
            + 8 * rpc.rent_min(POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES)?
            + rpc.rent_min(0)?
            + 5_000;
        total_plan_lamports += est;
        if args.plan {
            print_planned_tx("pool-init", &ixs, &["payer"], est);
        } else {
            let sig = rpc.send_and_finalize("pool-init", &ixs, false)?;
            println!("sent pool-init: {sig}");
            txs_sent.push(("pool-init".to_string(), sig));
        }
    } else if args.plan {
        println!("SKIP [pool-init]: master already exists ({master})");
    }

    // Step 6: provision page 0 of every lane (0..7)
    let page_rent = rpc.rent_min(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES)?;
    let deposit_lamports = 1_000_000u64; // 1 unit = 0.001 SOL
    if args.plan {
        for lane in 0..8u8 {
            let page0 = pool_v1_root_page_address(&args.pool, &lanes[lane as usize], 0).0;
            if rpc.get_account_opt(page0, args.pool)?.is_some() {
                println!("SKIP [provision-{lane}]: page 0 already exists ({page0})");
            } else {
                let est = page_rent + deposit_lamports + 5_000;
                total_plan_lamports += est;
                println!(
                    "PLAN tx [provision-{lane}] signers=[\"payer\"] est_cost_lamports={est} (native SOL value=1 deposit into lane {lane}, creating page0={page0})"
                );
            }
        }
        println!("PLAN total_estimated_lamports={total_plan_lamports} ({:.6} SOL)", total_plan_lamports as f64 / 1e9);
        println!(
            "PLAN summary master={master} vault={vault} registry_account={reg} registry_entry={entry} verifier={}",
            args.verifier
        );
        return Ok(());
    }

    let kd = args.key_dir.as_ref().unwrap();
    let view_path = kd.join("keeper-view.key");
    if !view_path.exists() {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|e| format!("rng: {e}"))?;
        durable(&view_path, &seed);
    }
    let view_bytes: [u8; 32] = fs::read(&view_path)
        .map_err(|e| format!("read keeper-view: {e}"))?
        .try_into()
        .map_err(|_| "bad keeper-view length")?;
    let change_key = ChangeNoteKey::from_bytes(view_bytes);

    for lane in 0..8u8 {
        let mut retention = RetainedKeeper { dir: kd, lane };
        if let Some(plan) = keeper::provision_step(
            &mut rpc,
            &d,
            DOMAIN,
            ASSET_ID,
            lane,
            payer_pk,
            payer_pk,
            payer_pk,
            &change_key,
            &mut retention,
        )
        .map_err(|e| format!("provision_step lane {lane}: {e:?}"))?
        {
            let ixs = vec![resources(1_400_000), plan.instruction];
            let sig = rpc.send_and_finalize(&format!("provision-{lane}"), &ixs, false)?;
            println!("sent provision-{lane}: {sig}");
            txs_sent.push((format!("provision-{lane}"), sig));
        }
    }

    if let Some(rec) = &args.record_dir {
        let demo = json!({
            "pool": args.pool.to_string(),
            "mint": NATIVE_ASSET_MINT.to_string(),
            "token_program": NATIVE_TOKEN_PROGRAM_ID.to_string(),
            "registry": args.registry.to_string(),
            "verifier": args.verifier.to_string(),
            "upload": args.upload.to_string(),
            "pool_account": master.to_string(),
            "vault": vault.to_string(),
            "registry_account": reg.to_string(),
            "registry_entry": entry.to_string(),
            "lanes": lanes.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "payer": payer_pk.to_string(),
            "governance": gov_pk.to_string(),
            "genesis_hash": actual_genesis,
            "txs": txs_sent,
        });
        durable(&rec.join("demo.json"), serde_json::to_string_pretty(&demo).unwrap().as_bytes());
    }
    println!("setup complete: master={master} vault={vault} registry={reg} entry={entry}");
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("setup_sol error: {e}");
        std::process::exit(1);
    }
}

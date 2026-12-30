//! Standalone ML-DSA-44 / Solana v2 operations utility for V2-PIN-8-EDGENET-PQ:
//!   keygen      <out_key_file>
//!   pubkey      <key_file>
//!   grind-mint  <pool_b58> <target_bump> <out_key_file> <out_json>
//!   transfer    <rpc_url_file> <from_key> <to_b58> <lamports> <out_json>
//!   deploy      <rpc_url_file> <payer_key> <program_key> <elf_path> <out_json>
//!
//! Never prints private key bytes or RPC URLs; writes secret key files with 0600 permissions.

use base64::{engine::general_purpose::STANDARD, Engine as _};
use curve25519_dalek::edwards::CompressedEdwardsY;
use fips204::ml_dsa_44;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const SYSTEM_PROGRAM: [u8; 32] = [0u8; 32];
const MASTER_SEED: &[u8] = b"aspis-pair-forest-master-v1";
const AUTH_SEED: &[u8] = b"aspis-pool-vault-authority-v1";

fn b58_32(s: &str) -> [u8; 32] {
    bs58::decode(s)
        .into_vec()
        .expect("b58 decode")
        .try_into()
        .expect("32 bytes")
}

fn to_b58(b: &[u8; 32]) -> String {
    bs58::encode(b).into_string()
}

fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn is_on_curve(bytes: &[u8; 32]) -> bool {
    CompressedEdwardsY(*bytes).decompress().is_some()
}

fn find_pda(seeds: &[&[u8]], program: &[u8; 32]) -> ([u8; 32], u8) {
    for bump in (0u8..=255u8).rev() {
        let mut h = Sha256::new();
        for s in seeds {
            h.update(s);
        }
        h.update([bump]);
        h.update(program);
        h.update(b"ProgramDerivedAddress");
        let cand: [u8; 32] = h.finalize().into();
        if !is_on_curve(&cand) {
            return (cand, bump);
        }
    }
    panic!("no off-curve PDA bump");
}

struct MlDsa44Key {
    pk: ml_dsa_44::PublicKey,
    sk: ml_dsa_44::PrivateKey,
    pk_bytes: [u8; ml_dsa_44::PK_LEN],
    address: [u8; 32],
    bump: u8,
}

impl MlDsa44Key {
    fn from_seed(seed: &[u8; 32]) -> Self {
        let mut h = Sha256::new();
        h.update(b"solana-ml-dsa-44-key-derive-v1");
        h.update(seed);
        let xi: [u8; 32] = h.finalize().into();
        let (pk, sk) = ml_dsa_44::KG::keygen_from_seed(&xi);
        let pk_bytes = pk.clone().into_bytes();
        let pk_hash: [u8; 32] = Sha256::digest(&pk_bytes).into();
        let (address, bump) = find_pda(&[b"typed-signer", &[0x01u8], &pk_hash], &SYSTEM_PROGRAM);
        Self {
            pk,
            sk,
            pk_bytes,
            address,
            bump,
        }
    }

    fn load(path: &Path) -> Self {
        let raw = fs::read(path).expect("read key file");
        let seed: [u8; 32] = raw.try_into().expect("expected 32-byte seed file");
        Self::from_seed(&seed)
    }

    fn sign_typed(&self, msg: &[u8]) -> Vec<u8> {
        let sig = self.sk.try_sign(msg, &self.address).expect("ML-DSA sign");
        assert!(self.pk.verify(msg, &sig, &self.address), "local verify");
        let mut out = Vec::with_capacity(3734);
        out.push(0x01);
        out.push(self.bump);
        out.extend_from_slice(&self.pk_bytes);
        out.extend_from_slice(&sig);
        out
    }
}

fn write_secret(path: &Path, data: &[u8]) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).ok();
    }
    let mut f = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(path)
        .expect("open secret file");
    f.write_all(data).expect("write secret file");
}

struct Ix {
    program: [u8; 32],
    accounts: Vec<([u8; 32], bool, bool)>,
    data: Vec<u8>,
}

fn build_and_sign(
    ixs: &[Ix],
    signers: &[&MlDsa44Key],
    bh: [u8; 32],
    cu_limit: u32,
) -> (Vec<u8>, Vec<u8>, String) {
    let payer = signers[0].address;
    let mut map: Vec<([u8; 32], bool, bool)> = vec![(payer, true, true)];
    let mut upsert = |k: [u8; 32], s: bool, w: bool| {
        if let Some(e) = map.iter_mut().find(|x| x.0 == k) {
            e.1 |= s;
            e.2 |= w;
        } else {
            map.push((k, s, w));
        }
    };
    for ix in ixs {
        for &(k, s, w) in &ix.accounts {
            upsert(k, s, w);
        }
        upsert(ix.program, false, false);
    }
    let rest = map.split_off(1);
    let mut ws = vec![];
    let mut rs = vec![];
    let mut wn = vec![];
    let mut rn = vec![];
    for e in rest {
        match (e.1, e.2) {
            (true, true) => ws.push(e),
            (true, false) => rs.push(e),
            (false, true) => wn.push(e),
            (false, false) => rn.push(e),
        }
    }
    let num_req = (1 + ws.len() + rs.len()) as u8;
    let num_ro_s = rs.len() as u8;
    let num_ro_u = rn.len() as u8;
    map.extend(ws);
    map.extend(rs);
    map.extend(wn);
    map.extend(rn);
    let idx_of = |k: [u8; 32]| map.iter().position(|x| x.0 == k).unwrap() as u8;

    let mut msg = Vec::new();
    msg.extend_from_slice(&[0x82, num_req, num_ro_s, num_ro_u]);
    msg.extend_from_slice(&0x0cu32.to_le_bytes());
    msg.extend_from_slice(&bh);
    msg.push(ixs.len() as u8);
    msg.push(map.len() as u8);
    for (k, _, _) in &map {
        msg.extend_from_slice(k);
    }
    msg.extend_from_slice(&cu_limit.to_le_bytes());
    msg.extend_from_slice(&(8u32 * 1024 * 1024).to_le_bytes());
    for ix in ixs {
        msg.push(idx_of(ix.program));
        msg.push(ix.accounts.len() as u8);
        msg.extend_from_slice(&(ix.data.len() as u16).to_le_bytes());
    }
    for ix in ixs {
        for &(k, _, _) in &ix.accounts {
            msg.push(idx_of(k));
        }
        msg.extend_from_slice(&ix.data);
    }

    let mut wire = msg.clone();
    for i in 0..(num_req as usize) {
        let sk = signers
            .iter()
            .find(|s| s.address == map[i].0)
            .expect("missing signer");
        wire.extend_from_slice(&sk.sign_typed(&msg));
    }
    assert!(wire.len() <= 8192, "v2 wire {} > 8192", wire.len());
    let mut h = blake3::Hasher::new();
    h.update(b"solana-tx-message-v1");
    h.update(&msg);
    (wire, msg, h.finalize().to_hex().to_string())
}

fn rpc(endpoint: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}).to_string();
    for attempt in 0..5 {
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
            .map_err(|e| format!("curl spawn: {e}"))?;
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(body.as_bytes())
            .map_err(|e| format!("curl write: {e}"))?;
        let out = child.wait_with_output().map_err(|e| format!("curl wait: {e}"))?;
        if !out.status.success() {
            if attempt < 4 {
                std::thread::sleep(Duration::from_millis(500 * (attempt + 1)));
                continue;
            }
            return Err(format!("curl failed on {method}"));
        }
        let v: Value = match serde_json::from_slice(&out.stdout) {
            Ok(v) => v,
            Err(_) if attempt < 4 => {
                std::thread::sleep(Duration::from_millis(500 * (attempt + 1)));
                continue;
            }
            Err(e) => return Err(format!("json parse on {method}: {e}")),
        };
        if !v["error"].is_null() {
            return Err(format!("RPC {method}: {}", v["error"]));
        }
        return Ok(v["result"].clone());
    }
    Err(format!("RPC {method} exhausted retries"))
}

fn send_wait(
    endpoint: &str,
    ixs: &[Ix],
    signers: &[&MlDsa44Key],
    cu: u32,
    finalize: bool,
) -> Result<(String, usize, usize, u64, u64, u64), String> {
    let bh_s = rpc(endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?["value"]
        ["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = b58_32(&bh_s);
    let (wire, msg, txid) = build_and_sign(ixs, signers, bh, cu);
    let wlen = wire.len();
    let mlen = msg.len();
    let sig = rpc(
        endpoint,
        "sendTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
    if sig != txid {
        return Err(format!("txid mismatch: {sig} != {txid}"));
    }
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc(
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
                    return Ok((sig, wlen, mlen, row["slot"].as_u64().unwrap_or(0), 0, 0));
                }
                for _ in 0..20 {
                    let tx = rpc(
                        endpoint,
                        "getTransaction",
                        json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":2}]),
                    )?;
                    if !tx.is_null() && !tx["meta"].is_null() {
                        let slot = tx["slot"].as_u64().unwrap_or(0);
                        let cu_used = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                        let fee = tx["meta"]["fee"].as_u64().unwrap_or(0);
                        return Ok((sig, wlen, mlen, slot, cu_used, fee));
                    }
                    std::thread::sleep(Duration::from_millis(250));
                }
                return Err(format!("getTransaction returned null for {sig}"));
            }
        }
        std::thread::sleep(Duration::from_millis(250));
    }
    Err(format!("timeout waiting for {sig}"))
}

fn create_account_ix(
    from: [u8; 32],
    to: [u8; 32],
    lamports: u64,
    space: u64,
    owner: [u8; 32],
) -> Ix {
    let mut data = Vec::with_capacity(52);
    data.extend_from_slice(&0u32.to_le_bytes());
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(&owner);
    Ix {
        program: SYSTEM_PROGRAM,
        accounts: vec![(from, true, true), (to, true, true)],
        data,
    }
}

fn cmd_deploy(
    endpoint: &str,
    payer: &MlDsa44Key,
    program: &MlDsa44Key,
    elf_path: &Path,
    out_json: &Path,
) -> Result<(), String> {
    let loader = b58_32("BPFLoaderUpgradeab1e11111111111111111111111");
    let rent_sysvar = b58_32("SysvarRent111111111111111111111111111111111");
    let clock_sysvar = b58_32("SysvarC1ock11111111111111111111111111111111");
    let elf = fs::read(elf_path).map_err(|e| format!("read elf: {e}"))?;
    let elf_sha = hex_encode(&Sha256::digest(&elf));
    let (progdata, _) = find_pda(&[&program.address], &loader);

    let mut buf_seed = [0u8; 32];
    getrandom::getrandom(&mut buf_seed).unwrap();
    let buffer = MlDsa44Key::from_seed(&buf_seed);

    let buf_space = 37 + elf.len() as u64;
    let buf_rent = rpc(
        endpoint,
        "getMinimumBalanceForRentExemption",
        json!([buf_space]),
    )?
    .as_u64()
    .ok_or("buf_rent")?;
    let prog_rent = rpc(endpoint, "getMinimumBalanceForRentExemption", json!([36]))?
        .as_u64()
        .ok_or("prog_rent")?;

    let t0 = Instant::now();
    // 1. Create buffer + InitializeBuffer
    let init_ix = Ix {
        program: loader,
        accounts: vec![(buffer.address, false, true), (payer.address, false, false)],
        data: 0u32.to_le_bytes().to_vec(),
    };
    let (init_sig, init_wire, _, init_slot, _, _) = send_wait(
        endpoint,
        &[
            create_account_ix(payer.address, buffer.address, buf_rent, buf_space, loader),
            init_ix,
        ],
        &[payer, &buffer],
        200_000,
        false,
    )?;

    // 2. Pack up to 3 Write instructions of 1,200 bytes each per 8 KB v2 transaction
    //    (BPFLoaderUpgradeable limited_deserialize caps each Write ix at PACKET_DATA_SIZE=1232 B;
    //    3 * 1200 = 3600 B ELF payload per v2 tx, wire ~7,550 B <= 8,192 B).
    let subchunks: Vec<(u32, &[u8])> = elf
        .chunks(1200)
        .enumerate()
        .map(|(i, c)| ((i * 1200) as u32, c))
        .collect();
    let batches: Vec<&[(u32, &[u8])]> = subchunks.chunks(3).collect();
    let total_batches = batches.len();
    let mut confirmed: Vec<Option<(String, usize)>> = vec![None; total_batches];

    for round in 1..=6 {
        let pending: Vec<usize> = (0..total_batches)
            .filter(|&i| confirmed[i].is_none())
            .collect();
        if pending.is_empty() {
            break;
        }
        let bh_s = rpc(endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?
            ["value"]["blockhash"]
            .as_str()
            .ok_or("bh")?
            .to_string();
        let bh = b58_32(&bh_s);

        let mut prepared: Vec<(usize, String, String, usize)> = Vec::with_capacity(pending.len());
        for &bidx in &pending {
            let mut ixs = Vec::with_capacity(batches[bidx].len());
            for &(off, chunk) in batches[bidx] {
                let mut data = Vec::with_capacity(16 + chunk.len());
                data.extend_from_slice(&1u32.to_le_bytes());
                data.extend_from_slice(&off.to_le_bytes());
                data.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
                data.extend_from_slice(chunk);
                ixs.push(Ix {
                    program: loader,
                    accounts: vec![(buffer.address, false, true), (payer.address, true, false)],
                    data,
                });
            }
            let (wire, _, txid) = build_and_sign(&ixs, &[payer], bh, 200_000);
            prepared.push((bidx, txid, STANDARD.encode(&wire), wire.len()));
        }

        // Send in windows of 16 transactions with concurrency 4 so the throttle stays smooth
        for win in prepared.chunks(16) {
            let cursor = AtomicUsize::new(0);
            let sent: Mutex<Vec<(usize, String, usize)>> = Mutex::new(Vec::new());
            std::thread::scope(|sc| {
                for _ in 0..4 {
                    sc.spawn(|| loop {
                        let p = cursor.fetch_add(1, Ordering::Relaxed);
                        if p >= win.len() {
                            break;
                        }
                        let (bidx, ref txid, ref enc, wlen) = win[p];
                        if let Ok(v) = rpc(
                            endpoint,
                            "sendTransaction",
                            json!([enc, {"encoding":"base64","skipPreflight":true,"maxRetries":3}]),
                        ) {
                            if v.as_str() == Some(txid.as_str()) {
                                sent.lock().unwrap().push((bidx, txid.clone(), wlen));
                            }
                        }
                    });
                }
            });
            let mut inflight = sent.into_inner().unwrap();
            let dl = Instant::now() + Duration::from_secs(30);
            while !inflight.is_empty() && Instant::now() < dl {
                let sigs: Vec<String> = inflight.iter().map(|x| x.1.clone()).collect();
                if let Ok(st) = rpc(
                    endpoint,
                    "getSignatureStatuses",
                    json!([sigs, {"searchTransactionHistory": true}]),
                ) {
                    let rows = st["value"].as_array().cloned().unwrap_or_default();
                    let mut next = Vec::new();
                    for (item, row) in inflight.into_iter().zip(rows.into_iter()) {
                        if !row.is_null() && row["err"].is_null() {
                            let cs = row["confirmationStatus"].as_str().unwrap_or("");
                            if cs == "confirmed" || cs == "finalized" {
                                confirmed[item.0] = Some((item.1, item.2));
                                continue;
                            }
                        }
                        next.push(item);
                    }
                    inflight = next;
                }
                if !inflight.is_empty() {
                    std::thread::sleep(Duration::from_millis(200));
                }
            }
        }
        let done = confirmed.iter().filter(|x| x.is_some()).count();
        eprintln!(
            "deploy round {round}: {done}/{total_batches} write txs confirmed ({} bytes ELF)",
            elf.len()
        );
    }
    if confirmed.iter().any(|x| x.is_none()) {
        return Err("not all ELF write transactions confirmed".into());
    }

    // 3. Create program account + DeployWithMaxDataLen
    let mut ddata = Vec::with_capacity(12);
    ddata.extend_from_slice(&2u32.to_le_bytes());
    ddata.extend_from_slice(&(elf.len() as u64).to_le_bytes());
    let deploy_ix = Ix {
        program: loader,
        accounts: vec![
            (payer.address, true, true),
            (progdata, false, true),
            (program.address, false, true),
            (buffer.address, false, true),
            (rent_sysvar, false, false),
            (clock_sysvar, false, false),
            (SYSTEM_PROGRAM, false, false),
            (payer.address, true, false),
        ],
        data: ddata,
    };
    let (dep_sig, dep_wire, _, dep_slot, dep_cu, dep_fee) = send_wait(
        endpoint,
        &[
            create_account_ix(payer.address, program.address, prog_rent, 36, loader),
            deploy_ix,
        ],
        &[payer, program],
        400_000,
        true,
    )?;

    // 4. Read back ProgramData and verify SHA-256 + ML-DSA-44 upgrade authority
    let pd_info = rpc(
        endpoint,
        "getAccountInfo",
        json!([to_b58(&progdata), {"encoding":"base64","commitment":"finalized"}]),
    )?;
    let pd_b64 = pd_info["value"]["data"][0]
        .as_str()
        .ok_or("missing progdata")?;
    let pd_raw = STANDARD.decode(pd_b64).map_err(|e| format!("b64: {e}"))?;
    // UpgradeableLoaderState::ProgramData header is 45 bytes:
    //   [0..4] = 3u32 LE, [4..12] = slot u64 LE, [12] = 1u8 (Some), [13..45] = upgrade_authority [u8;32]
    assert_eq!(&pd_raw[0..4], &3u32.to_le_bytes());
    assert_eq!(pd_raw[12], 1u8);
    let onchain_auth: [u8; 32] = pd_raw[13..45].try_into().unwrap();
    assert_eq!(onchain_auth, payer.address, "upgrade authority mismatch");
    let onchain_elf = &pd_raw[45..45 + elf.len()];
    let onchain_sha = hex_encode(&Sha256::digest(onchain_elf));
    assert_eq!(onchain_sha, elf_sha, "on-chain ELF SHA-256 mismatch");

    let write_sigs: Vec<String> = confirmed.iter().map(|x| x.as_ref().unwrap().0.clone()).collect();
    let max_write_wire = confirmed.iter().map(|x| x.as_ref().unwrap().1).max().unwrap_or(0);
    let report = json!({
        "program_id": to_b58(&program.address),
        "programdata_address": to_b58(&progdata),
        "upgrade_authority": to_b58(&onchain_auth),
        "upgrade_authority_scheme": "ML-DSA-44",
        "elf_bytes": elf.len(),
        "elf_sha256": elf_sha,
        "onchain_sha256_match": true,
        "init_buffer_sig": init_sig,
        "init_buffer_wire_bytes": init_wire,
        "init_buffer_slot": init_slot,
        "write_tx_count": total_batches,
        "write_max_wire_bytes": max_write_wire,
        "first_write_sig": write_sigs.first(),
        "last_write_sig": write_sigs.last(),
        "deploy_sig": dep_sig,
        "deploy_wire_bytes": dep_wire,
        "deploy_slot": dep_slot,
        "deploy_cu": dep_cu,
        "deploy_fee": dep_fee,
        "elapsed_s": (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
    });
    fs::write(out_json, serde_json::to_string_pretty(&report).unwrap()).expect("write json");
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("keygen") => {
            let out = Path::new(&args[2]);
            let mut seed = [0u8; 32];
            getrandom::getrandom(&mut seed).unwrap();
            write_secret(out, &seed);
            let k = MlDsa44Key::from_seed(&seed);
            println!(
                "{}",
                json!({"address": to_b58(&k.address), "bump": k.bump, "scheme": "ML-DSA-44"})
            );
            Ok(())
        }
        Some("pubkey") => {
            let k = MlDsa44Key::load(Path::new(&args[2]));
            println!("{}", to_b58(&k.address));
            Ok(())
        }
        Some("grind-mint") => {
            let pool = b58_32(&args[2]);
            let target_bump: u8 = args[3].parse().expect("target_bump");
            let out_key = Path::new(&args[4]);
            let out_json = Path::new(&args[5]);
            let t0 = Instant::now();
            let mut trials: u64 = 0;
            loop {
                trials += 1;
                let mut seed = [0u8; 32];
                getrandom::getrandom(&mut seed).unwrap();
                let k = MlDsa44Key::from_seed(&seed);
                let (master, master_bump) = find_pda(&[MASTER_SEED, &k.address], &pool);
                let (auth, auth_bump) = find_pda(&[AUTH_SEED, &master], &pool);
                if auth_bump == target_bump {
                    write_secret(out_key, &seed);
                    let rep = json!({
                        "pool_program": to_b58(&pool),
                        "mint": to_b58(&k.address),
                        "mint_scheme": "ML-DSA-44",
                        "mint_typed_bump": k.bump,
                        "master": to_b58(&master),
                        "master_bump": master_bump,
                        "vault_authority": to_b58(&auth),
                        "vault_authority_bump": auth_bump,
                        "trials": trials,
                        "elapsed_s": (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
                    });
                    fs::write(out_json, serde_json::to_string_pretty(&rep).unwrap()).unwrap();
                    println!("{}", serde_json::to_string_pretty(&rep).unwrap());
                    return Ok(());
                }
            }
        }
        Some("transfer") => {
            let endpoint = fs::read_to_string(&args[2]).unwrap().trim().to_string();
            let from = MlDsa44Key::load(Path::new(&args[3]));
            let to = b58_32(&args[4]);
            let lamports: u64 = args[5].parse().unwrap();
            let out_json = Path::new(&args[6]);
            let mut data = Vec::with_capacity(12);
            data.extend_from_slice(&2u32.to_le_bytes());
            data.extend_from_slice(&lamports.to_le_bytes());
            let ix = Ix {
                program: SYSTEM_PROGRAM,
                accounts: vec![(from.address, true, true), (to, false, true)],
                data,
            };
            let (sig, wlen, mlen, slot, cu, fee) =
                send_wait(&endpoint, &[ix], &[&from], 200_000, true)?;
            let rep = json!({
                "signature": sig,
                "from": to_b58(&from.address),
                "from_bump": from.bump,
                "to": to_b58(&to),
                "lamports": lamports,
                "version": 2,
                "scheme": "ML-DSA-44",
                "message_bytes": mlen,
                "signature_bytes": 3734,
                "wire_bytes": wlen,
                "slot": slot,
                "cu": cu,
                "fee": fee,
            });
            fs::write(out_json, serde_json::to_string_pretty(&rep).unwrap()).unwrap();
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            Ok(())
        }
        Some("deploy") => {
            let endpoint = fs::read_to_string(&args[2]).unwrap().trim().to_string();
            let payer = MlDsa44Key::load(Path::new(&args[3]));
            let program = MlDsa44Key::load(Path::new(&args[4]));
            let elf_path = Path::new(&args[5]);
            let out_json = Path::new(&args[6]);
            cmd_deploy(&endpoint, &payer, &program, elf_path, out_json)
        }
        Some("send-raw") => {
            let endpoint = fs::read_to_string(&args[2]).unwrap().trim().to_string();
            let payer = MlDsa44Key::load(Path::new(&args[3]));
            let spec: Value = serde_json::from_str(&fs::read_to_string(&args[4]).unwrap()).unwrap();
            let out_json = Path::new(&args[5]);
            let cu_limit = spec["cu_limit"].as_u64().unwrap_or(200_000) as u32;
            let skip_preflight = spec["skip_preflight"].as_bool().unwrap_or(true);
            let simulate_only = spec["simulate_only"].as_bool().unwrap_or(false);
            let parse_ix = |obj: &Value| -> Ix {
                let program = b58_32(obj["program"].as_str().unwrap());
                let data_hex = obj["data_hex"].as_str().unwrap();
                let data: Vec<u8> = (0..data_hex.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&data_hex[i..i + 2], 16).unwrap())
                    .collect();
                let mut accounts = Vec::new();
                for row in obj["accounts"].as_array().unwrap() {
                    let k = b58_32(row[0].as_str().unwrap());
                    let s = row[1].as_bool().unwrap();
                    let w = row[2].as_bool().unwrap();
                    accounts.push((k, s, w));
                }
                Ix { program, accounts, data }
            };
            let ixs: Vec<Ix> = if let Some(arr) = spec["instructions"].as_array() {
                arr.iter().map(parse_ix).collect()
            } else {
                vec![parse_ix(&spec)]
            };
            let bh_s = rpc(&endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?["value"]["blockhash"]
                .as_str()
                .ok_or("blockhash")?
                .to_string();
            let bh = b58_32(&bh_s);
            let (wire, msg, txid) = build_and_sign(&ixs, &[&payer], bh, cu_limit);
            if simulate_only {
                let sim = rpc(
                    &endpoint,
                    "simulateTransaction",
                    json!([STANDARD.encode(&wire), {"encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
                )?;
                let val = &sim["value"];
                let rep = json!({
                    "signature": txid,
                    "version": 2,
                    "scheme": "ML-DSA-44",
                    "simulated": true,
                    "message_bytes": msg.len(),
                    "wire_bytes": wire.len(),
                    "err": val["err"],
                    "cu": val["unitsConsumed"],
                    "logs": val["logs"],
                });
                fs::write(out_json, serde_json::to_string_pretty(&rep).unwrap()).unwrap();
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
                return Ok(());
            }
            let sig = rpc(
                &endpoint,
                "sendTransaction",
                json!([STANDARD.encode(&wire), {"encoding":"base64","skipPreflight":skip_preflight,"maxRetries":3}]),
            )?
            .as_str()
            .ok_or("sig")?
            .to_string();
            assert_eq!(sig, txid);
            let mut err_val = json!("not finalised");
            let mut cu_val = Value::Null;
            let mut slot_val = Value::Null;
            let mut fee_val = Value::Null;
            let mut logs_val = Value::Null;
            let deadline = Instant::now() + Duration::from_secs(120);
            while Instant::now() < deadline {
                if let Ok(tx) = rpc(
                    &endpoint,
                    "getTransaction",
                    json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":2}]),
                ) {
                    if !tx.is_null() && !tx["meta"].is_null() {
                        err_val = tx["meta"]["err"].clone();
                        cu_val = tx["meta"]["computeUnitsConsumed"].clone();
                        fee_val = tx["meta"]["fee"].clone();
                        logs_val = tx["meta"]["logMessages"].clone();
                        slot_val = tx["slot"].clone();
                        break;
                    }
                }
                std::thread::sleep(Duration::from_millis(500));
            }
            let rep = json!({
                "signature": sig,
                "version": 2,
                "scheme": "ML-DSA-44",
                "message_bytes": msg.len(),
                "wire_bytes": wire.len(),
                "err": err_val,
                "cu": cu_val,
                "fee": fee_val,
                "slot": slot_val,
                "logs": logs_val,
            });
            fs::write(out_json, serde_json::to_string_pretty(&rep).unwrap()).unwrap();
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            Ok(())
        }
        _ => Err("usage: pq_ops <keygen|pubkey|grind-mint|transfer|deploy|send-raw> ...".into()),
    }
}

// Status: target not yet established
// R2I instrumentation only: add full post-state, logs and transaction return data.
//! LANE F3 POOL SEQUENCE (measurement only). One LiteSVM state per Pool ELF, driven through the same sequence of
//! transactions, and every account the sequence touches compared after every step between the ELFs (lamports,
//! owner, data length and the SHA-256 of the data; plus the full data of the lane and history pages at the end).
//!
//! Sequence (Aspis devnet run of 12 November, Pool 4hxEyoU8: recorded pre-states and instructions):
//! 1. pool-initialize, from its recorded pre-state;
//! 2. 256 deposits with deposit-0's request into lane 2, holding 0, 1, ..., 255 leaves before each: the recorded
//!    ten-account list at 0 leaves (fresh page 0), the eight-account list without payer and System program on the
//!    same page, and at 255 leaves the eleven-account rollover list (page 0 read-only, fresh page 1 at index 3);
//! 3. forest-checkpoint, with its recorded instruction.
//! The accounts deposit-0 needs and pool-initialize does not create (depositor token account, authority) are taken
//! from deposit-0's recorded pre-state; the depositor's token amount is raised to 256,000 (it held 2,000) so that
//! 256 deposits of 1,000 can run. The same pre-state goes to every ELF. Raised compute limit (40,000,000), no log
//! truncation, transaction history off, a fresh blockhash per step, signature verification off, devnet rent.
//!
//! F2 COPY (lane F2, 15 November): F3's f3_pool_seq.rs (f3-analysis.patch with f3-analysis-fix1.patch), with one
//! addition: when the environment variable F2_SPEC_DIR is set, the run of the FIRST ELF writes, before each step
//! is sent, the F2 fixture spec of that step (its instruction, every account the step names as LiteSVM then holds
//! it and the fee payer, the slot, the raised compute limit) to `<F2_SPEC_DIR>/seq-<NNN>-<step>.spec.json`. Nothing else is changed.
//! usage: f3_pool_seq <aspis-receipts-dir> <out.json> <label=pool.so>...
use anyhow::{anyhow, ensure, Context, Result};
use aspis_pool::pool_v1_root_page_address;
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::Message;
use solana_program::pubkey::Pubkey as LegacyPubkey;
use solana_transaction::Transaction;
use std::{collections::BTreeSet, env, fs, path::Path, str::FromStr};

const LIMIT: u64 = 40_000_000;

fn sha(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn address(s: &str) -> Result<Address> {
    Ok(Address::new_from_array(LegacyPubkey::from_str(s).map_err(|e| anyhow!("key {s}: {e:?}"))?.to_bytes()))
}
fn base58(a: &Address) -> String {
    LegacyPubkey::new_from_array(a.to_bytes()).to_string()
}
fn unhex(s: &str) -> Result<Vec<u8>> {
    ensure!(s.len() % 2 == 0, "odd hex");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| anyhow!("hex: {e}"))).collect()
}
fn unbase64(s: &str) -> Result<Vec<u8>> {
    let mut out = Vec::with_capacity(s.len() / 4 * 3);
    let (mut acc, mut bits) = (0u32, 0u32);
    for c in s.bytes() {
        let v = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            b'=' => break,
            _ => return Err(anyhow!("base64 byte {c}")),
        };
        acc = (acc << 6) | u32::from(v);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((acc >> bits) as u8);
            acc &= (1 << bits) - 1;
        }
    }
    Ok(out)
}
fn recorded_accounts(tx: &Value) -> Result<Vec<(Address, Account)>> {
    let mut out = vec![];
    for a in tx["pre"]["accounts"].as_array().context("pre.accounts")? {
        if !a["exists"].as_bool().unwrap_or(false) || a["executable"].as_bool().unwrap_or(false) {
            continue;
        }
        let data = unbase64(a["data_base64"].as_str().context("data")?)?;
        out.push((address(a["key"].as_str().context("key")?)?, Account { lamports: a["lamports"].as_u64().context("lamports")?, data, owner: address(a["owner"].as_str().context("owner")?)?, executable: false, rent_epoch: u64::MAX }));
    }
    Ok(out)
}
fn recorded_instruction(tx: &Value) -> Result<Instruction> {
    let ix = &tx["instructions"][0];
    Ok(Instruction {
        program_id: address(ix["program"].as_str().context("program")?)?,
        accounts: ix["accounts"].as_array().context("accounts")?.iter().map(|m| {
            let key = address(m["key"].as_str().unwrap())?;
            let signer = m["is_signer"].as_bool().unwrap();
            Ok(if m["is_writable"].as_bool().unwrap() { AccountMeta::new(key, signer) } else { AccountMeta::new_readonly(key, signer) })
        }).collect::<Result<Vec<_>>>()?,
        data: unhex(ix["data_hex"].as_str().context("data_hex")?)?,
    })
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build only");
    let args: Vec<_> = env::args().collect();
    ensure!(args.len() >= 4, "usage: f3_pool_seq <aspis-receipts-dir> <out.json> <label=pool.so>...");
    let dir = Path::new(&args[1]);
    let out = Path::new(&args[2]);
    ensure!(!out.exists(), "output exists: {}", out.display());
    let load = |step: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(dir.join(format!("{step}-recording.json")))?)?) };
    let init = load("pool-initialize")?;
    let dep = load("deposit-0")?;
    let ckp = load("forest-checkpoint")?;
    let init_ix = recorded_instruction(&init)?;
    let dep_ix = recorded_instruction(&dep)?;
    let ckp_ix = recorded_instruction(&ckp)?;
    let pool = init_ix.program_id;
    ensure!(dep_ix.program_id == pool && ckp_ix.program_id == pool, "one Pool program");
    ensure!(dep_ix.accounts.len() == 10, "deposit-0 account list");
    let payer = address(init["keys"][0].as_str().context("payer")?)?;
    let slot = init["clock"]["slot"].as_u64().context("slot")?;
    // Pre-state: pool-initialize's, plus deposit-0's accounts that pool-initialize's does not hold.
    let mut pre = recorded_accounts(&init)?;
    // Every account pool-initialize's recorded pre-state lists, existing or not (the accounts it creates included).
    let mut init_keys: BTreeSet<[u8; 32]> = BTreeSet::new();
    for a in init["pre"]["accounts"].as_array().context("pre.accounts")? {
        init_keys.insert(address(a["key"].as_str().context("key")?)?.to_bytes());
    }
    // The depositor token account is index 4 of the deposit account list (master, lane, page, mint, source,
    // authority, vault, token program, payer, system); index 6 is the vault, which pool-initialize creates.
    let source = dep_ix.accounts[4].pubkey;
    ensure!(init_keys.contains(&source.to_bytes()) == false, "the depositor token account is not in pool-initialize's pre-state");
    for (k, mut a) in recorded_accounts(&dep)? {
        if init_keys.contains(&k.to_bytes()) {
            continue;
        }
        if k == source {
            ensure!(a.data.len() == 165, "source token account");
            a.data[64..72].copy_from_slice(&256_000u64.to_le_bytes());
        }
        pre.push((k, a));
    }
    let lane = dep_ix.accounts[1].pubkey;
    let page0 = dep_ix.accounts[2].pubkey;
    let page1 = Address::new_from_array(pool_v1_root_page_address(&LegacyPubkey::new_from_array(pool.to_bytes()), &LegacyPubkey::new_from_array(lane.to_bytes()), 1).0.to_bytes());
    // Every account any step names.
    let mut watched: BTreeSet<[u8; 32]> = BTreeSet::new();
    for ix in [&init_ix, &dep_ix, &ckp_ix] {
        for m in &ix.accounts {
            watched.insert(m.pubkey.to_bytes());
        }
    }
    watched.insert(page1.to_bytes());
    watched.insert(payer.to_bytes());
    let mut steps: Vec<(String, Instruction)> = vec![("pool-initialize".into(), init_ix.clone())];
    for n in 0..256u32 {
        let mut ix = dep_ix.clone();
        if n == 255 {
            ix.accounts[2] = AccountMeta::new_readonly(page0, false);
            ix.accounts.insert(3, AccountMeta::new(page1, false));
        } else if n > 0 {
            ix.accounts.truncate(8);
        }
        steps.push((format!("deposit-into-{n}"), ix));
    }
    steps.push(("forest-checkpoint".into(), ckp_ix.clone()));

    let mut results = vec![];
    for spec in &args[3..] {
        let (label, path) = spec.split_once('=').context("label=pool.so")?;
        let elf = fs::read(path)?;
        let nesting = LiteSVM::mainnet_feature_set().is_active(&agave_feature_set::raise_cpi_nesting_limit_to_8::ID);
        let mut svm = LiteSVM::new()
            .with_sigverify(false)
            .with_transaction_history(0)
            .with_log_bytes_limit(None)
            .with_compute_budget(ComputeBudget { compute_unit_limit: LIMIT, heap_size: 256 * 1024, ..ComputeBudget::new_with_defaults(nesting) });
        svm.warp_to_slot(slot);
        let mut rent = Vec::with_capacity(17);
        rent.extend_from_slice(&2_540u64.to_le_bytes());
        rent.extend_from_slice(&2.0f64.to_le_bytes());
        rent.push(50);
        svm.set_account(address("SysvarRent111111111111111111111111111111111")?, Account { lamports: 1_009_200, data: rent, owner: address("Sysvar1111111111111111111111111111111111111")?, executable: false, rent_epoch: u64::MAX }).map_err(|e| anyhow!("rent: {e:?}"))?;
        svm.add_program(pool, &elf).map_err(|e| anyhow!("load pool: {e:?}"))?;
        for (k, a) in &pre {
            svm.set_account(*k, a.clone()).map_err(|e| anyhow!("set account: {e:?}"))?;
        }
        let mut step_results = vec![];
        for (si, (name, ix)) in steps.iter().enumerate() {
            svm.expire_blockhash();
            if let (Ok(dir), true) = (env::var("F2_SPEC_DIR"), results.is_empty()) {
                let mut accts = vec![];
                let mut seen: BTreeSet<[u8; 32]> = BTreeSet::new();
                for k in ix.accounts.iter().map(|m| m.pubkey).chain(std::iter::once(payer)) {
                    if !seen.insert(k.to_bytes()) { continue; }
                    if let Some(a) = svm.get_account(&k) {
                        if a.executable { continue; }
                        let hexd: String = a.data.iter().map(|b| format!("{b:02x}")).collect();
                        accts.push(json!({"key": base58(&k), "lamports": a.lamports, "owner": base58(&a.owner), "executable": false, "data_hex": hexd}));
                    }
                }
                let ixd: String = ix.data.iter().map(|b| format!("{b:02x}")).collect();
                let sname = format!("seq-{si:03}-{name}");
                let spec_json = json!({
                    "name": sname,
                    "source": {"origin": "f3_pool_seq (F2 copy) at 17ac974ab2e", "step": si, "step_name": name, "state": "the sequence state of the first ELF before this step", "ids": {"pool": base58(&pool)}, "recorded_error": null},
                    "pool_program": base58(&pool), "payer": base58(&payer), "slot": slot,
                    "instruction": {"accounts": ix.accounts.iter().map(|m| json!({"key": base58(&m.pubkey), "is_signer": m.is_signer, "is_writable": m.is_writable})).collect::<Vec<_>>(), "data_hex": ixd},
                    "accounts": accts,
                    "heap_frame": 262144,
                    "compute_budget_limit": LIMIT,
                });
                fs::write(Path::new(&dir).join(format!("{sname}.spec.json")), serde_json::to_string_pretty(&spec_json)? + "\n")?;
            }
            let instructions = [ComputeBudgetInstruction::set_compute_unit_limit(1_400_000), ComputeBudgetInstruction::request_heap_frame(256 * 1024), ix.clone()];
            let message = Message::new_with_blockhash(&instructions, Some(&payer), &svm.latest_blockhash());
            let tx = Transaction::new_unsigned(message);
            let (error, meta) = match svm.send_transaction(tx) {
                Ok(m) => (None, m),
                Err(e) => (Some(format!("{:?}", e.err)), e.meta),
            };
            let mut state = vec![];
            let mut state_full = vec![];
            for k in &watched {
                let a = svm.get_account(&Address::new_from_array(*k));
                state_full.push(json!({"key": base58(&Address::new_from_array(*k)), "account": a.as_ref().map(|v| json!({
                    "lamports": v.lamports, "owner": base58(&v.owner), "executable": v.executable,
                    "rent_epoch": v.rent_epoch, "data_hex": v.data.iter().map(|b| format!("{b:02x}")).collect::<String>()
                }))}));
                let (lamports, owner, data) = match &a {
                    Some(a) => (a.lamports, base58(&a.owner), a.data.clone()),
                    None => (0, base58(&Address::new_from_array([0; 32])), vec![]),
                };
                state.push(format!("{} {} {} {} {}", base58(&Address::new_from_array(*k)), lamports, owner, data.len(), sha(&data)));
            }
            let state_sha = sha(state.join("\n").as_bytes());
            step_results.push(json!({"step": name, "error": error, "transaction_cu": meta.compute_units_consumed, "fits_1400000": meta.compute_units_consumed <= 1_400_000, "state_sha256": state_sha, "state": state, "state_full": state_full, "logs": meta.logs,
                "return_data": {"program": meta.return_data.program_id.to_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>(),
                    "data_hex": meta.return_data.data.iter().map(|b| format!("{b:02x}")).collect::<String>()}}));
            if error.is_some() {
                println!("{label}: {name} failed: {error:?}");
            }
        }
        let final_lane = svm.get_account(&lane).map(|a| sha(&a.data));
        println!("{label}: {} steps, failures {}", step_results.len(), step_results.iter().filter(|s| !s["error"].is_null()).count());
        results.push(json!({"label": label, "path": path, "elf_sha256": sha(&elf), "steps": step_results, "final_lane_data_sha256": final_lane}));
    }
    // Comparison of every step's state against the first ELF.
    let mut comparison = vec![];
    for r in &results[1..] {
        let mut first_difference = Value::Null;
        for (i, (a, b)) in results[0]["steps"].as_array().unwrap().iter().zip(r["steps"].as_array().unwrap()).enumerate() {
            if a["state_sha256"] != b["state_sha256"] || a["error"] != b["error"] {
                first_difference = json!({"step": i, "name": a["step"]});
                break;
            }
        }
        comparison.push(json!({"against": results[0]["label"], "label": r["label"], "all_steps_equal": first_difference.is_null(), "first_difference": first_difference}));
    }
    println!("{}", serde_json::to_string(&comparison)?);
    let value = json!({
        "label": "LANE F3 POOL SEQUENCE - UNPROVED. LiteSVM 0.16.0 (agave 4.2.1), raised compute limit, signature verification off",
        "source_revision": env::var("ASPIS_SOURCE_REVISION")?,
        "steps": steps.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>(),
        "comparison": comparison,
        "results": results,
    });
    fs::write(out, serde_json::to_string_pretty(&value)? + "\n")?;
    Ok(())
}

//! F2 (tool record, not a proof): run ONE Pool instruction of a fixture spec on a Pool ELF in LiteSVM and write
//! (a) the Lean fixture: the instruction and every account of it exactly as the runtime holds it when the
//!     instruction starts (the fee payer after the transaction fee), the Clock and Rent sysvars of the run;
//! (b) the Rust outcome in the format of the Lean driver (F2Main.lean): `result`, `return_data`, one `account`
//!     line per account of the instruction (post-state; on a rejection the runtime's post-state, which is the
//!     pre-state except the fee) and one `cpi` line per cross-program call the Pool made (stack height 2).
//! Setup as `x2d_pool_replay` (X2d): LiteSVM 0.16.0, signature verification off, no log length limit (logs only), the given Clock slot, rent
//! 2,540 lamports per byte-year and threshold 2.0 (devnet's figures), the given accounts (non-executable), the
//! Pool ELF at the Pool address, the instruction after a compute-unit-limit instruction of 1,400,000.
//! A settlement spec may add `"heap_frame": n` (a request_heap_frame instruction, as one_tx_replay sends) and
//! `"verifier": {"program": id}`: the verifier program then runs in LiteSVM (its ELF from `programs`), and the
//! fixture carries its result and return data as the Lean side's oracle values, read from the runtime log
//! (`Program <id> success|failed`, the last `Program return: <id> <base64>`).
//! A spec may set `"compute_budget_limit": n` (LiteSVM's compute budget raised to n, as lane F3's sequence tool does).
//! usage: f2_pool_replay <pool.so> <out dir> <spec.json>...
//! spec: {"name", "pool_program", "payer", "slot", "instruction": {"accounts": [{"key","is_signer","is_writable"}],
//!        "data_hex"}, "accounts": [{"key","lamports","owner","executable","data_hex"}], "programs": [{"key","elf"}]}
use anyhow::{anyhow, ensure, Context, Result};
use litesvm::LiteSVM;
use serde_json::Value;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::Message;
use solana_program::pubkey::Pubkey as LegacyPubkey;
use solana_transaction::Transaction;
use std::{env, fmt::Write as _, fs, path::Path, str::FromStr};

fn address(s: &str) -> Result<Address> {
    Ok(Address::new_from_array(LegacyPubkey::from_str(s).map_err(|e| anyhow!("key {s}: {e:?}"))?.to_bytes()))
}
fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        let _ = write!(s, "{x:02x}");
    }
    s
}
fn hexd(b: &[u8]) -> String {
    if b.is_empty() { "-".to_string() } else { hex(b) }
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
fn unhex(s: &str) -> Result<Vec<u8>> {
    ensure!(s.len() % 2 == 0, "odd hex");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| anyhow!("hex: {e}"))).collect()
}
/// (lamports, owner, executable, rent_epoch, data) as the runtime holds the account; a missing account is the
/// default account the runtime presents (0 lamports, System owner, no data).
fn view(svm: &LiteSVM, a: &Address) -> (u64, Vec<u8>, bool, u64, Vec<u8>) {
    match svm.get_account(a) {
        Some(acc) => (acc.lamports, acc.owner.to_bytes().to_vec(), acc.executable, acc.rent_epoch, acc.data),
        None => (0, vec![0u8; 32], false, 0, vec![]),
    }
}
fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build only");
    let args: Vec<_> = env::args().collect();
    ensure!(args.len() >= 4, "usage: f2_pool_replay <pool.so> <out dir> <spec.json>...");
    let elf = fs::read(&args[1]).with_context(|| args[1].clone())?;
    let elf_sha = format!("{:x}", Sha256::digest(&elf));
    let out = Path::new(&args[2]);
    fs::create_dir_all(out)?;
    for spec_path in &args[3..] {
        let spec: Value = serde_json::from_slice(&fs::read(spec_path)?)?;
        let name = spec["name"].as_str().context("name")?.to_string();
        let fx_path = out.join(format!("{name}.fixture"));
        let rs_path = out.join(format!("{name}.rust"));
        ensure!(!fx_path.exists() && !rs_path.exists(), "unchanged rerun forbidden: {}", fx_path.display());
        let pool = address(spec["pool_program"].as_str().context("pool_program")?)?;
        let payer = address(spec["payer"].as_str().context("payer")?)?;
        let slot = spec["slot"].as_u64().context("slot")?;
        let mut svm = LiteSVM::new().with_sigverify(false).with_log_bytes_limit(None);
        if let Some(limit) = spec["compute_budget_limit"].as_u64() {
            // a raised compute limit (as lane F3's sequence runs), for states whose deposits exceed 1,400,000
            let nesting = LiteSVM::mainnet_feature_set().is_active(&agave_feature_set::raise_cpi_nesting_limit_to_8::ID);
            svm = svm.with_compute_budget(ComputeBudget { compute_unit_limit: limit, heap_size: 256 * 1024, ..ComputeBudget::new_with_defaults(nesting) });
        }
        svm.warp_to_slot(slot);
        let mut rent = Vec::with_capacity(17);
        rent.extend_from_slice(&2_540u64.to_le_bytes());
        rent.extend_from_slice(&2.0f64.to_le_bytes());
        rent.push(50);
        svm.set_account(address("SysvarRent111111111111111111111111111111111")?, Account { lamports: 1_009_200, data: rent, owner: address("Sysvar1111111111111111111111111111111111111")?, executable: false, rent_epoch: u64::MAX }).map_err(|e| anyhow!("rent sysvar: {e:?}"))?;
        svm.add_program(pool, &elf).map_err(|e| anyhow!("load pool: {e:?}"))?;
        if let Some(progs) = spec["programs"].as_array() {
            for p in progs {
                let raw_path = p["elf"].as_str().context("elf")?;
                let resolved = if raw_path == "@VERIFIER_ELF@" {
                    env::var("F2_VERIFIER_ELF")
                        .context("F2_VERIFIER_ELF must be set for @VERIFIER_ELF@ specs")?
                } else {
                    raw_path.to_string()
                };
                let bytes = fs::read(&resolved).with_context(|| resolved.clone())?;
                svm.add_program(address(p["key"].as_str().context("key")?)?, &bytes).map_err(|e| anyhow!("load program: {e:?}"))?;
            }
        }
        for a in spec["accounts"].as_array().context("accounts")? {
            let key = address(a["key"].as_str().context("key")?)?;
            svm.set_account(key, Account {
                lamports: a["lamports"].as_u64().context("lamports")?,
                data: unhex(a["data_hex"].as_str().context("data_hex")?)?,
                owner: address(a["owner"].as_str().context("owner")?)?,
                executable: false,
                rent_epoch: u64::MAX,
            }).map_err(|e| anyhow!("set account: {e:?}"))?;
        }
        let metas: Vec<(Address, bool, bool)> = spec["instruction"]["accounts"].as_array().context("ix accounts")?.iter().map(|m| {
            Ok((address(m["key"].as_str().context("key")?)?, m["is_signer"].as_bool().unwrap_or(false), m["is_writable"].as_bool().unwrap_or(false)))
        }).collect::<Result<_>>()?;
        let data = unhex(spec["instruction"]["data_hex"].as_str().context("data_hex")?)?;
        let instruction = Instruction {
            program_id: pool,
            accounts: metas.iter().map(|(k, s, w)| if *w { AccountMeta::new(*k, *s) } else { AccountMeta::new_readonly(*k, *s) }).collect(),
            data: data.clone(),
        };
        // the unique keys of the instruction, first occurrence order
        let mut keys: Vec<Address> = vec![];
        for (k, _, _) in &metas {
            if !keys.contains(k) {
                keys.push(*k);
            }
        }
        let pre: Vec<_> = keys.iter().map(|k| view(&svm, k)).collect();
        let clock = svm.get_account(&address("SysvarC1ock11111111111111111111111111111111")?).context("clock sysvar")?.data;
        let rent_now = svm.get_account(&address("SysvarRent111111111111111111111111111111111")?).context("rent sysvar")?.data;
        let mut instructions = vec![ComputeBudgetInstruction::set_compute_unit_limit(1_400_000)];
        if let Some(n) = spec["heap_frame"].as_u64() {
            instructions.push(ComputeBudgetInstruction::request_heap_frame(n as u32));
        }
        instructions.push(instruction);
        let message = Message::new_with_blockhash(&instructions, Some(&payer), &svm.latest_blockhash());
        let account_keys = message.account_keys.clone();
        let (result, meta) = match svm.send_transaction(Transaction::new_unsigned(message)) {
            Ok(m) => ("ok".to_string(), m),
            Err(e) => {
                // `InstructionError(1, Custom(1095966721))` -> `Custom(1095966721)`; any other error kept whole
                let full = format!("{:?}", e.err);
                let r = match full.strip_prefix("InstructionError(").and_then(|s| s.split_once(", ")) {
                    Some((_, rest)) => rest.strip_suffix(')').unwrap_or(rest).to_string(),
                    None => format!("tx:{full}"),
                };
                (format!("err {}", r.replace(' ', "_")), e.meta)
            }
        };
        // fixture: pre-state as the program sees it (the payer after the fee)
        let mut fx = String::new();
        writeln!(fx, "name {name}")?;
        writeln!(fx, "program_id {}", hex(&pool.to_bytes()))?;
        writeln!(fx, "data {}", hex(&data))?;
        ensure!(clock.len() == 40, "clock sysvar length");
        let u = |o: usize| u64::from_le_bytes(clock[o..o + 8].try_into().unwrap());
        let i = |o: usize| i64::from_le_bytes(clock[o..o + 8].try_into().unwrap());
        writeln!(fx, "clock {} {} {} {} {}", u(0), i(8), u(16), u(24), i(32))?;
        ensure!(rent_now.len() == 17, "rent sysvar length");
        writeln!(fx, "rent {} {} {}", u64::from_le_bytes(rent_now[0..8].try_into().unwrap()), u64::from_le_bytes(rent_now[8..16].try_into().unwrap()), rent_now[16])?;
        writeln!(fx, "stack_height 1")?;
        if let Some(v) = spec["verifier"].as_object() {
            let vs = v["program"].as_str().context("verifier program")?;
            let vk = address(vs)?;
            let failed = meta.logs.iter().any(|l| l.starts_with(&format!("Program {vs} failed")));
            let oracle = if failed { result.strip_prefix("err ").unwrap_or(&result).to_string() } else { "ok".to_string() };
            writeln!(fx, "verifier {} {}", hex(&vk.to_bytes()), oracle)?;
            let ret = meta.logs.iter().rev().find_map(|l| l.strip_prefix(&format!("Program return: {vs} ")).map(|s| s.to_string()));
            if let Some(b64) = ret {
                writeln!(fx, "return_data {} {}", hex(&vk.to_bytes()), hex(&unbase64(b64.trim())?))?;
            }
        }
        for (k, s, w) in &metas {
            writeln!(fx, "ix_account {} {} {}", hex(&k.to_bytes()), *s as u8, *w as u8)?;
        }
        for (k, (l, o, x, re, d)) in keys.iter().zip(pre.iter()) {
            let l = if *k == payer { l.checked_sub(meta.fee).context("fee")? } else { *l };
            writeln!(fx, "account {} {} {} {} {} {}", hex(&k.to_bytes()), l, hex(o), *x as u8, re, hexd(d))?;
        }
        fs::write(&fx_path, fx)?;
        // Rust outcome
        let mut rs = String::new();
        writeln!(rs, "# pool elf sha256 {elf_sha}; spec {spec_path}; compute {}; fee {}", meta.compute_units_consumed, meta.fee)?;
        writeln!(rs, "result {result}")?;
        writeln!(rs, "return_data {} {}", hex(&meta.return_data.program_id.to_bytes()), hex(&meta.return_data.data))?;
        for k in &keys {
            let (l, o, x, _re, d) = view(&svm, k);
            writeln!(rs, "account {} {} {} {} {}", hex(&k.to_bytes()), l, hex(&o), x as u8, hexd(&d))?;
        }
        for group in &meta.inner_instructions {
            for inner in group {
                if inner.stack_height != 2 {
                    continue;
                }
                let ix = &inner.instruction;
                let prog = account_keys[ix.program_id_index as usize];
                let accs: Vec<String> = ix.accounts.iter().map(|i| hex(&account_keys[*i as usize].to_bytes())).collect();
                writeln!(rs, "cpi program {} data {} accounts {}", hex(&prog.to_bytes()), hex(&ix.data), accs.join(" "))?;
            }
        }
        for l in &meta.logs {
            writeln!(rs, "# log {l}")?;
        }
        fs::write(&rs_path, rs)?;
        println!("{name}: {result}; compute {}; fee {}", meta.compute_units_consumed, meta.fee);
    }
    Ok(())
}

//! F2 (tool record, not a proof): the reference side of the CPI read boundary unit tests. A boundary of
//! programs/aspis-pool/src/account_write.rs makes one call and returns copies of the owner, lamports and data of
//! given elements of its `account_infos` after the call (and, for `invoke_signed_copy_owner_and_account_v1`, the
//! owner of one element). On Solana the caller's `AccountInfo` memory holds, after the call, the account state the
//! runtime wrote back. This tool runs the boundary's call (the callee instruction) at transaction level in LiteSVM
//! from the spec's pre-state and writes:
//! (a) the Lean fixture of the unit test: the caller's account infos (the spec's `caller_accounts`, in order) with
//!     the state LiteSVM holds before the call, and the unit lines (boundary, callee, indices) that F2Main `--unit`
//!     reads;
//! (b) the reference result: `result ok` and the copies (and the owner) the boundary's text takes from the infos
//!     after the call, i.e. LiteSVM's post-state of those accounts; `result err <error>` if the call fails (the
//!     runtime then ends the caller); `result panic` if an index is outside the infos (the text's index panics).
//! LiteSVM 0.16.0, signature verification off (the callee's signers sign at transaction level), devnet rent, a
//! dedicated fee payer that is not one of the accounts (so no fee changes them).
//! usage: f2_boundary_unit <out dir> <unit-spec.json>...
use anyhow::{anyhow, ensure, Context, Result};
use litesvm::LiteSVM;
use serde_json::Value;
use solana_account::Account;
use solana_address::Address;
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
fn unhex(s: &str) -> Result<Vec<u8>> {
    ensure!(s.len() % 2 == 0, "odd hex");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| anyhow!("hex: {e}"))).collect()
}
fn view(svm: &LiteSVM, a: &Address) -> (u64, Vec<u8>, bool, u64, Vec<u8>) {
    match svm.get_account(a) {
        Some(acc) => (acc.lamports, acc.owner.to_bytes().to_vec(), acc.executable, acc.rent_epoch, acc.data),
        None => (0, vec![0u8; 32], false, 0, vec![]),
    }
}
fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build only");
    let args: Vec<_> = env::args().collect();
    ensure!(args.len() >= 3, "usage: f2_boundary_unit <out dir> <unit-spec.json>...");
    let out = Path::new(&args[1]);
    fs::create_dir_all(out)?;
    for spec_path in &args[2..] {
        let spec: Value = serde_json::from_slice(&fs::read(spec_path)?)?;
        let name = spec["name"].as_str().context("name")?.to_string();
        let fx_path = out.join(format!("{name}.fixture"));
        let rs_path = out.join(format!("{name}.rust"));
        ensure!(!fx_path.exists() && !rs_path.exists(), "unchanged rerun forbidden: {}", fx_path.display());
        let fee_payer = address(spec["fee_payer"].as_str().context("fee_payer")?)?;
        let mut svm = LiteSVM::new().with_sigverify(false).with_log_bytes_limit(None);
        svm.warp_to_slot(spec["slot"].as_u64().context("slot")?);
        let mut rent = Vec::with_capacity(17);
        rent.extend_from_slice(&2_540u64.to_le_bytes());
        rent.extend_from_slice(&2.0f64.to_le_bytes());
        rent.push(50);
        svm.set_account(address("SysvarRent111111111111111111111111111111111")?, Account { lamports: 1_009_200, data: rent, owner: address("Sysvar1111111111111111111111111111111111111")?, executable: false, rent_epoch: u64::MAX }).map_err(|e| anyhow!("rent sysvar: {e:?}"))?;
        svm.set_account(fee_payer, Account { lamports: 1_000_000_000, data: vec![], owner: address("11111111111111111111111111111111")?, executable: false, rent_epoch: u64::MAX }).map_err(|e| anyhow!("fee payer: {e:?}"))?;
        for a in spec["accounts"].as_array().context("accounts")? {
            svm.set_account(address(a["key"].as_str().context("key")?)?, Account {
                lamports: a["lamports"].as_u64().context("lamports")?,
                data: unhex(a["data_hex"].as_str().context("data_hex")?)?,
                owner: address(a["owner"].as_str().context("owner")?)?,
                executable: false,
                rent_epoch: u64::MAX,
            }).map_err(|e| anyhow!("set account: {e:?}"))?;
        }
        let caller: Vec<(Address, bool, bool)> = spec["caller_accounts"].as_array().context("caller_accounts")?.iter().map(|m| {
            Ok((address(m["key"].as_str().context("key")?)?, m["is_signer"].as_bool().unwrap_or(false), m["is_writable"].as_bool().unwrap_or(false)))
        }).collect::<Result<_>>()?;
        let callee = &spec["callee"];
        let cprog = address(callee["program"].as_str().context("callee program")?)?;
        let cmetas: Vec<(Address, bool, bool)> = callee["accounts"].as_array().context("callee accounts")?.iter().map(|m| {
            Ok((address(m["key"].as_str().context("key")?)?, m["is_signer"].as_bool().unwrap_or(false), m["is_writable"].as_bool().unwrap_or(false)))
        }).collect::<Result<_>>()?;
        let cdata = unhex(callee["data_hex"].as_str().context("callee data")?)?;
        let indices: Vec<usize> = spec["indices"].as_array().context("indices")?.iter().map(|v| v.as_u64().unwrap_or(0) as usize).collect();
        let boundary = spec["boundary"].as_str().context("boundary")?.to_string();
        // the Lean fixture: caller infos with the state before the call
        let mut keys: Vec<Address> = vec![];
        for (k, _, _) in &caller {
            if !keys.contains(k) {
                keys.push(*k);
            }
        }
        let mut fx = String::new();
        writeln!(fx, "name {name}")?;
        writeln!(fx, "program_id {}", hex(&address(spec["program_id"].as_str().context("program_id")?)?.to_bytes()))?;
        writeln!(fx, "data")?;
        writeln!(fx, "rent 2540 {} 50", 2.0f64.to_bits())?;
        writeln!(fx, "stack_height 1")?;
        for (k, s, w) in &caller {
            writeln!(fx, "ix_account {} {} {}", hex(&k.to_bytes()), *s as u8, *w as u8)?;
        }
        for k in &keys {
            let (l, o, x, re, d) = view(&svm, k);
            writeln!(fx, "account {} {} {} {} {} {}", hex(&k.to_bytes()), l, hex(&o), x as u8, re, hexd(&d))?;
        }
        writeln!(fx, "unit_boundary {boundary}")?;
        writeln!(fx, "unit_callee {} {}", hex(&cprog.to_bytes()), hexd(&cdata))?;
        for (k, s, w) in &cmetas {
            writeln!(fx, "unit_meta {} {} {}", hex(&k.to_bytes()), *s as u8, *w as u8)?;
        }
        writeln!(fx, "unit_indices {}", indices.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(" "))?;
        fs::write(&fx_path, fx)?;
        // the call at transaction level
        let ix = Instruction {
            program_id: cprog,
            accounts: cmetas.iter().map(|(k, s, w)| if *w { AccountMeta::new(*k, *s) } else { AccountMeta::new_readonly(*k, *s) }).collect(),
            data: cdata,
        };
        let message = Message::new_with_blockhash(&[ix], Some(&fee_payer), &svm.latest_blockhash());
        let result = match svm.send_transaction(Transaction::new_unsigned(message)) {
            Ok(_) => "ok".to_string(),
            Err(e) => {
                let full = format!("{:?}", e.err);
                match full.strip_prefix("InstructionError(").and_then(|s| s.split_once(", ")) {
                    Some((_, rest)) => format!("err {}", rest.strip_suffix(')').unwrap_or(rest).replace(' ', "_")),
                    None => format!("err tx:{}", full.replace(' ', "_")),
                }
            }
        };
        let mut rs = String::new();
        if result != "ok" {
            writeln!(rs, "result {result}")?;
        } else if indices.iter().any(|i| *i >= caller.len()) {
            writeln!(rs, "result panic")?;
        } else {
            writeln!(rs, "result ok")?;
            let copy_line = |i: usize| -> String {
                let (l, o, _, _, d) = view(&svm, &caller[i].0);
                format!("copy {i} {} {l} {}", hex(&o), hexd(&d))
            };
            if boundary == "invoke_signed_copy_owner_and_account_v1" {
                let (_, o, _, _, _) = view(&svm, &caller[indices[0]].0);
                writeln!(rs, "owner {} {}", indices[0], hex(&o))?;
                writeln!(rs, "{}", copy_line(indices[1]))?;
            } else {
                for i in &indices {
                    writeln!(rs, "{}", copy_line(*i))?;
                }
            }
        }
        fs::write(&rs_path, rs)?;
        println!("{name}: {result}");
    }
    Ok(())
}

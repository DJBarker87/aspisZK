// Status: target not yet established
// R2I instrumentation only: preserve complete post-state and transaction return data.
//! LANE F3 POOL SBF HARNESS (measurement only). The Pool ELF built with the measurement feature `f3-tree-log` (the
//! instruction inputs, every Poseidon2 permutation, Merkle-node compression and sponge, and the result, written with
//! `sol_log_data`) runs in LiteSVM at the Pool address of each recorded run:
//! - the Aspis devnet run of 12 November 2026 (Pool 4hxEyoU8, verifier 8EEVxFAX, registry 9pWwAcBg, upload 9DYn3ykk):
//!   pool-initialize, deposit-0, deposit-1, forest-checkpoint, from their recorded pre-states;
//! - constructed deposits from the Aspis deposit-0: its lane set to N = 1, 3, 254 and 255 leaves (deterministic leaves,
//!   honest root and frontier computed natively with the statement crate), its history page 0 holding the N + 1 roots;
//!   at N = 255 the instruction gets the fresh page 1 at account index 3 (the rollover account list); and one negative,
//!   N = 3 with the page's current root changed in one byte;
//! - the PIN2 run of 11 November 2026 (Pool 37hdATMk, verifier BLgzrkDi, registry 9pWwAcBg, upload 9DYn3ykk):
//!   pool-initialize, deposit-0, deposit-1, forest-checkpoint, and the two settlements re-packed into the
//!   one-transaction format as `one_tx_replay` does, with the given verifier ELF at BLgzrkDi (no host run for these:
//!   the Pool's settlement computes no tree digest, which the record count shows).
//! Each input also runs with the deployed-configuration Pool ELF and with the frozen Pool ELF (the devnet program of
//! 12 November), each at the raised limit and at the real 1,400,000 limit. Instrumented runs have the raised limit and
//! no log truncation. Signature verification is off. Devnet rent as in `one_tx_replay`.
//!
//! Outputs `runs.json` (per run: all logs, the Pool's own log and data lines, its cross-program calls, the result,
//! the compute, every instruction account after the run) and `inputs.txt` (the Pool's inputs per run for the host
//! runner `f3_pool_host`: program id, instruction data, clock and rent from the Pool's input record, the account
//! fields from its account records, the data from the accounts before the transaction checked against the recorded
//! SHA-256 and length).
//!
//! The constructed deposits use the account list of their page mode: same page (N = 3, 254) the eight accounts
//! without payer and System program; rollover (N = 255) eleven, page 0 read-only and page 1 inserted at index 3.
//!
//! usage: f3_pool_sbf <aspis-receipts-dir> <PIN2_TRANSACTIONS.json> <pool-f3.so> <pool-deployed.so> <pool-frozen.so> <verifier.so> <out-dir>
use anyhow::{anyhow, ensure, Context, Result};
use aspis_core::field::{M31, P};
use aspis_pool::{pool_v1_root_page_address, POOL_V1_PAIR_EMPTY_ROOTS};
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_lane_state_v1, encode_pool_v1_pair_forest_lane_state_v1,
    root_history::initialize_root_history_page_bytes_v1, IncrementalMerkleTreeV1, POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
};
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
use std::{collections::BTreeMap, env, fs, path::Path, str::FromStr};

const F3_LIMIT: u64 = 40_000_000;

fn sha(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn address(s: &str) -> Result<Address> {
    Ok(Address::new_from_array(LegacyPubkey::from_str(s).map_err(|e| anyhow!("key {s}: {e:?}"))?.to_bytes()))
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
#[derive(Clone, Copy)]
struct Sha;
impl aspis_core::Digest32 for Sha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut d = Sha256::new();
        for p in parts {
            d.update(p);
        }
        d.finalize().into()
    }
}
/// Every recorded non-executable pre-state account that exists.
fn recorded_accounts(tx: &Value) -> Result<Vec<(Address, Account)>> {
    let mut out = vec![];
    for a in tx["pre"]["accounts"].as_array().context("pre.accounts")? {
        if !a["exists"].as_bool().unwrap_or(false) || a["executable"].as_bool().unwrap_or(false) {
            continue;
        }
        let data = unbase64(a["data_base64"].as_str().context("data")?)?;
        ensure!(data.len() as u64 == a["space"].as_u64().context("space")?, "recorded data length");
        out.push((address(a["key"].as_str().context("key")?)?, Account { lamports: a["lamports"].as_u64().context("lamports")?, data, owner: address(a["owner"].as_str().context("owner")?)?, executable: false, rent_epoch: u64::MAX }));
    }
    Ok(out)
}
fn recorded_instruction(tx: &Value) -> Result<Instruction> {
    ensure!(tx["instructions"].as_array().map(|a| a.len()) == Some(1), "one recorded instruction expected");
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
/// The deterministic canonical leaf `k` of the constructed lanes.
fn leaf(k: u32) -> aspis_statement::Digest {
    core::array::from_fn(|i| M31((0x0123_4567u32.wrapping_add(97 * k).wrapping_add(13 * i as u32)) % P))
}

struct Scenario {
    name: String,
    ids: &'static str,
    instruction: Instruction,
    payer: Address,
    slot: u64,
    accounts: Vec<(Address, Account)>,
    host: bool,
}

/// A Pool program's own lines (log and data), at its own depth only, and the calls it makes, per invocation.
struct Segment {
    lines: Vec<String>,
    end: String,
}
fn pool_segment(logs: &[String], program: &str) -> Option<Segment> {
    let invoke = format!("Program {program} invoke [1]");
    let mut inside = false;
    let mut depth = 0usize;
    let mut lines = vec![];
    for l in logs {
        if !inside {
            if *l == invoke {
                inside = true;
            }
            continue;
        }
        if l.starts_with("Program ") && l.contains(" invoke [") {
            depth += 1;
            continue;
        }
        if depth > 0 {
            if l.starts_with("Program ") && (l.ends_with(" success") || l.contains(" failed: ")) && !l.starts_with("Program log:") && !l.starts_with("Program data:") {
                depth -= 1;
            }
            continue;
        }
        if *l == format!("Program {program} success") || l.starts_with(&format!("Program {program} failed: ")) {
            return Some(Segment { lines, end: l.clone() });
        }
        if l.starts_with("Program log: ") || l.starts_with("Program data: ") {
            lines.push(l.clone());
        }
    }
    if inside {
        Some(Segment { lines, end: "<no end line>".into() })
    } else {
        None
    }
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build only");
    let args: Vec<_> = env::args().collect();
    ensure!(args.len() == 8, "usage: f3_pool_sbf <aspis-receipts-dir> <PIN2_TRANSACTIONS.json> <pool-f3.so> <pool-deployed.so> <pool-frozen.so> <verifier.so> <out-dir>");
    let aspis_dir = Path::new(&args[1]);
    let pin2: Value = serde_json::from_slice(&fs::read(&args[2])?)?;
    let f3_elf = fs::read(&args[3])?;
    let deployed_elf = fs::read(&args[4])?;
    let frozen_elf = fs::read(&args[5])?;
    let verifier_elf = fs::read(&args[6])?;
    let out = Path::new(&args[7]);
    ensure!(!out.exists(), "output exists: {}", out.display());
    fs::create_dir_all(out)?;
    let mut input_hashes = BTreeMap::new();
    let mut scenarios: Vec<Scenario> = vec![];
    let aspis_ids = "Aspis devnet run 2026-11-12: Pool 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1, verifier 8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC, registry 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q, upload 9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
    let pin2_ids = "PIN2 devnet run 2026-11-11: Pool 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt, verifier BLgzrkDiCs4f7bwWrP4EBSNN5nhi2snfoLopxs2X3xNg, registry 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q, upload 9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
    let scenario = |name: String, ids: &'static str, tx: &Value, host: bool| -> Result<Scenario> {
        Ok(Scenario {
            name,
            ids,
            instruction: recorded_instruction(tx)?,
            payer: address(tx["keys"][0].as_str().context("payer")?)?,
            slot: tx["clock"]["slot"].as_u64().context("slot")?,
            accounts: recorded_accounts(tx)?,
            host,
        })
    };
    // Aspis run.
    let mut aspis_deposit0 = None;
    for step in ["pool-initialize", "deposit-0", "deposit-1", "forest-checkpoint"] {
        let path = aspis_dir.join(format!("{step}-recording.json"));
        let bytes = fs::read(&path).with_context(|| path.display().to_string())?;
        input_hashes.insert(format!("aspis/{step}-recording.json"), sha(&bytes));
        let tx: Value = serde_json::from_slice(&bytes)?;
        ensure!(tx["meta"]["err"].is_null(), "{step}: recorded transaction failed");
        let s = scenario(format!("aspis:{step}"), aspis_ids, &tx, true)?;
        if step == "deposit-0" {
            aspis_deposit0 = Some(Scenario { name: s.name.clone(), ids: s.ids, instruction: s.instruction.clone(), payer: s.payer, slot: s.slot, accounts: s.accounts.clone(), host: true });
        }
        scenarios.push(s);
    }
    // Constructed deposits from the Aspis deposit-0.
    let base = aspis_deposit0.context("deposit-0")?;
    let pool_key = LegacyPubkey::new_from_array(base.instruction.program_id.to_bytes());
    let lane_addr = base.instruction.accounts[1].pubkey;
    let lane_key = LegacyPubkey::new_from_array(lane_addr.to_bytes());
    let page0_addr = base.instruction.accounts[2].pubkey;
    ensure!(pool_v1_root_page_address(&pool_key, &lane_key, 0).0.to_bytes() == page0_addr.to_bytes(), "page 0 address");
    let lane_account = base.accounts.iter().find(|(k, _)| *k == lane_addr).context("lane account")?.1.clone();
    let recorded_lane = decode_pool_v1_pair_forest_lane_state_v1(&lane_account.data, &POOL_V1_PAIR_EMPTY_ROOTS).map_err(|e| anyhow!("lane: {e:?}"))?;
    ensure!(recorded_lane.tree.next_leaf_index == 0, "recorded lane is not at genesis");
    let page_rent = (128 + POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES as u64) * 5_080;
    for (n, negative) in [(1u64, false), (3, false), (254, false), (255, false), (3, true)] {
        let mut tree = IncrementalMerkleTreeV1 { next_leaf_index: 0, root: POOL_V1_PAIR_EMPTY_ROOTS[aspis_statement::pool_v1::POOL_V1_PAIR_TREE_DEPTH], frontier: core::array::from_fn(|l| POOL_V1_PAIR_EMPTY_ROOTS[l]) };
        ensure!(tree.root == recorded_lane.tree.root && tree.frontier == recorded_lane.tree.frontier, "genesis tree differs from the recorded lane");
        let mut roots = vec![tree.root];
        for k in 0..n as u32 {
            tree = tree.append_one_with_empty_roots(leaf(k), &POOL_V1_PAIR_EMPTY_ROOTS).map_err(|e| anyhow!("append: {e:?}"))?.0;
            roots.push(tree.root);
        }
        let lane = aspis_statement::pool_v1::PoolV1PairForestLaneStateV1 { tree, ..recorded_lane };
        let lane_image = encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS).map_err(|e| anyhow!("lane encode: {e:?}"))?;
        let mut page = vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        initialize_root_history_page_bytes_v1(&mut page, lane_key.to_bytes(), 0, &roots).map_err(|e| anyhow!("page: {e:?}"))?;
        if negative {
            // One byte of the current root (sequence N) in the page, located by value.
            let root_bytes = aspis_statement::encode_digest_canonical(&roots[n as usize]);
            let at = page.windows(32).rposition(|w| w == root_bytes).context("current root in page")?;
            page[at] ^= 1;
        }
        let mut accounts = base.accounts.clone();
        for (k, a) in accounts.iter_mut() {
            if *k == lane_addr {
                a.data = lane_image.to_vec();
            }
        }
        accounts.retain(|(k, _)| *k != page0_addr);
        accounts.push((page0_addr, Account { lamports: page_rent, data: page, owner: base.instruction.program_id, executable: false, rent_epoch: u64::MAX }));
        let mut instruction = base.instruction.clone();
        ensure!(instruction.accounts.len() == 10, "deposit-0 account list");
        if n == 255 {
            // Rollover: current page read-only, the fresh next page at index 3 (eleven accounts).
            let page1 = pool_v1_root_page_address(&pool_key, &lane_key, 1).0;
            instruction.accounts[2] = AccountMeta::new_readonly(page0_addr, false);
            instruction.accounts.insert(3, AccountMeta::new(Address::new_from_array(page1.to_bytes()), false));
        } else {
            // Same page: no page is created, so neither payer nor System program (eight accounts).
            instruction.accounts.truncate(8);
        }
        let name = format!("aspis:deposit-0:constructed-N{n}{}", if negative { ":page-root-changed" } else { "" });
        scenarios.push(Scenario { name, ids: aspis_ids, instruction, payer: base.payer, slot: base.slot, accounts, host: true });
    }
    // PIN2 run.
    input_hashes.insert("PIN2_TRANSACTIONS.json".into(), sha(&fs::read(&args[2])?));
    let find = |name: &str| pin2["transactions"].as_array().unwrap().iter().find(|t| t["name"] == name).cloned().ok_or_else(|| anyhow!("no transaction {name}"));
    for step in ["pool-initialize", "deposit-0", "deposit-1", "forest-checkpoint"] {
        scenarios.push(scenario(format!("pin2:{step}"), pin2_ids, &find(step)?, true)?);
    }
    let prefix = aspis_statement::pool_v1::POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let upload = address(pin2["upload_program"].as_str().context("upload id")?)?;
    for operation in ["transfer", "withdrawal"] {
        let stage1 = find(&format!("{operation}-stage1"))?;
        let stage2 = find(&format!("{operation}-stage2"))?;
        let mut s = scenario(format!("pin2:{operation}-settlement-one-tx"), pin2_ids, &stage2, false)?;
        let accounts1 = recorded_accounts(&stage1)?;
        let public = accounts1.iter().find(|(_, a)| a.owner == upload && a.data.len() == 1880).context("public statement")?;
        let statement = aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_statement_v1(&public.1.data).map_err(|e| anyhow!("statement: {e:?}"))?;
        let proof = s.accounts.iter_mut().find(|(_, a)| a.owner == upload && a.data.len() > 50_000).context("proof buffer")?;
        let packed = one_tx::pack(statement.semantic_public(), &proof.1.data[prefix..], Sha).map_err(|e| anyhow!("re-pack: {e:?}"))?;
        let mut buffer = proof.1.data[..prefix].to_vec();
        buffer.extend_from_slice(&packed);
        proof.1.data = buffer;
        scenarios.push(s);
    }
    let verifier_id = address(pin2["programs"]["verifier"].as_str().context("verifier id")?)?;

    let run = |s: &Scenario, elf: &[u8], raised: bool| -> Result<(Value, Option<Segment>, BTreeMap<[u8; 32], Option<Account>>)> {
        let nesting = LiteSVM::mainnet_feature_set().is_active(&agave_feature_set::raise_cpi_nesting_limit_to_8::ID);
        let mut svm = LiteSVM::new().with_sigverify(false);
        if raised {
            svm = svm.with_log_bytes_limit(None).with_compute_budget(ComputeBudget { compute_unit_limit: F3_LIMIT, heap_size: 256 * 1024, ..ComputeBudget::new_with_defaults(nesting) });
        }
        svm.warp_to_slot(s.slot);
        let mut rent = Vec::with_capacity(17);
        rent.extend_from_slice(&2_540u64.to_le_bytes());
        rent.extend_from_slice(&2.0f64.to_le_bytes());
        rent.push(50);
        svm.set_account(address("SysvarRent111111111111111111111111111111111")?, Account { lamports: 1_009_200, data: rent, owner: address("Sysvar1111111111111111111111111111111111111")?, executable: false, rent_epoch: u64::MAX }).map_err(|e| anyhow!("rent sysvar: {e:?}"))?;
        svm.add_program(s.instruction.program_id, elf).map_err(|e| anyhow!("load pool: {e:?}"))?;
        if s.name.contains("settlement") {
            svm.add_program(verifier_id, &verifier_elf).map_err(|e| anyhow!("load verifier: {e:?}"))?;
        }
        for (k, a) in &s.accounts {
            svm.set_account(*k, a.clone()).map_err(|e| anyhow!("set account: {e:?}"))?;
        }
        // The accounts as the transaction starts (the Pool's view before any change it makes).
        let mut pre = BTreeMap::new();
        for m in &s.instruction.accounts {
            pre.insert(m.pubkey.to_bytes(), svm.get_account(&m.pubkey));
        }
        let instructions = [ComputeBudgetInstruction::set_compute_unit_limit(1_400_000), ComputeBudgetInstruction::request_heap_frame(256 * 1024), s.instruction.clone()];
        let message = Message::new_with_blockhash(&instructions, Some(&s.payer), &svm.latest_blockhash());
        let keys: Vec<Address> = message.account_keys.clone();
        let tx = Transaction::new_unsigned(message);
        let (error, meta) = match svm.send_transaction(tx) {
            Ok(m) => (None, m),
            Err(e) => (Some(format!("{:?}", e.err)), e.meta),
        };
        let pool = LegacyPubkey::new_from_array(s.instruction.program_id.to_bytes()).to_string();
        let segment = pool_segment(&meta.logs, &pool);
        // The Pool's calls: inner instructions of instruction index 2 at stack height 2.
        let mut cpis = vec![];
        if let Some(list) = meta.inner_instructions.get(2) {
            for inner in list {
                if inner.stack_height != 2 {
                    continue;
                }
                let ci = &inner.instruction;
                cpis.push(format!("{} {} {}", hex(&keys[ci.program_id_index as usize].to_bytes()), hex(&ci.data), ci.accounts.iter().map(|&i| hex(&keys[i as usize].to_bytes())).collect::<Vec<_>>().join(",")));
            }
        }
        let mut post = vec![];
        let mut post_full = vec![];
        for m in &s.instruction.accounts {
            let a = svm.get_account(&m.pubkey);
            post_full.push(json!({"key": hex(&m.pubkey.to_bytes()), "account": a.as_ref().map(|v| json!({
                "lamports": v.lamports, "owner": hex(&v.owner.to_bytes()), "executable": v.executable,
                "rent_epoch": v.rent_epoch, "data_hex": hex(&v.data)
            }))}));
            let (lamports, owner, data) = match &a {
                Some(a) => (a.lamports, a.owner.to_bytes(), a.data.clone()),
                None => (0, [0u8; 32], vec![]),
            };
            post.push(format!("{} {} {} {} {}", hex(&m.pubkey.to_bytes()), lamports, hex(&owner), data.len(), sha(&data)));
        }
        let value = json!({
            "error": error, "transaction_cu": meta.compute_units_consumed, "logs": meta.logs,
            "pool_end": segment.as_ref().map(|s| s.end.clone()), "pool_lines": segment.as_ref().map(|s| s.lines.clone()),
            "cpis": cpis, "post": post, "post_full": post_full,
            "return_data": {"program": hex(&meta.return_data.program_id.to_bytes()), "data_hex": hex(&meta.return_data.data)},
        });
        Ok((value, segment, pre))
    };

    let mut inputs = String::new();
    let mut records = vec![];
    for s in &scenarios {
        let (f3, segment, pre) = run(s, &f3_elf, true)?;
        let (dep, _, _) = run(s, &deployed_elf, true)?;
        let (dep1400, _, _) = run(s, &deployed_elf, false)?;
        let (frz, _, _) = run(s, &frozen_elf, true)?;
        let (frz1400, _, _) = run(s, &frozen_elf, false)?;
        let mut host_input = "not run (settlement: no host run)".to_string();
        let mut counts = BTreeMap::new();
        if let Some(seg) = &segment {
            for l in &seg.lines {
                if let Some(rest) = l.strip_prefix("Program data: ") {
                    let first = unbase64(rest.split(' ').next().unwrap())?;
                    *counts.entry(String::from_utf8_lossy(&first).to_string()).or_insert(0usize) += 1;
                }
            }
        }
        if s.host {
            let seg = segment.as_ref().context("pool not invoked")?;
            let mut block = format!("F3RUN {}\n", s.name);
            let mut expected = None;
            let mut seen = 0usize;
            for l in &seg.lines {
                let Some(rest) = l.strip_prefix("Program data: ") else { continue };
                let fields: Vec<Vec<u8>> = rest.split(' ').map(unbase64).collect::<Result<_>>()?;
                match fields[0].as_slice() {
                    b"F3I" => {
                        ensure!(fields.len() == 6, "{}: F3I fields", s.name);
                        block.push_str(&format!("PROGRAM {}\nDATA {}\nCLOCK {}\nRENT {}\n", hex(&fields[1]), hex(&fields[2]), hex(&fields[3]), hex(&fields[4])));
                        expected = Some(u64::from_le_bytes(fields[5][..].try_into()?) as usize);
                    }
                    b"F3A" => {
                        ensure!(fields.len() == 9, "{}: F3A fields", s.name);
                        let key: [u8; 32] = fields[2][..].try_into()?;
                        let len = u64::from_le_bytes(fields[7][..].try_into()?);
                        let data = pre.get(&key).with_context(|| format!("{}: account {} not in the instruction", s.name, hex(&key)))?.as_ref().map(|a| a.data.clone()).unwrap_or_default();
                        ensure!(data.len() as u64 == len && Sha256::digest(&data)[..] == fields[8][..], "{}: account {} data differs from the pre-transaction data", s.name, hex(&key));
                        let flag = |i: usize| if fields[6][i] != 0 { "1" } else { "0" };
                        block.push_str(&format!("ACCOUNT {} {} {} {} {} {} {} {}\n", hex(&key), hex(&fields[3]), u64::from_le_bytes(fields[4][..].try_into()?), u64::from_le_bytes(fields[5][..].try_into()?), flag(0), flag(1), flag(2), hex(&data)));
                        seen += 1;
                    }
                    _ => {}
                }
            }
            ensure!(expected == Some(seen), "{}: account records {seen} of {expected:?}", s.name);
            block.push_str("END\n");
            inputs.push_str(&block);
            host_input = "written".into();
        }
        println!("{}: instrumented {:?} {:?}, deployed {:?} cu {}, deployed at 1,400,000 {:?}, frozen {:?} cu {}, frozen at 1,400,000 {:?}", s.name, f3["error"], counts, dep["error"], dep["transaction_cu"], dep1400["error"], frz["error"], frz["transaction_cu"], frz1400["error"]);
        let brief = |v: &Value| json!({"error": v["error"], "transaction_cu": v["transaction_cu"], "pool_end": v["pool_end"], "cpis": v["cpis"], "post": v["post"], "pool_lines": v["pool_lines"], "logs": v["logs"], "post_full": v["post_full"], "return_data": v["return_data"]});
        records.push(json!({"name": s.name, "ids": s.ids, "host_input": host_input, "records": counts, "instrumented": f3, "deployed": dep, "deployed_at_1400000": brief(&dep1400), "frozen": brief(&frz), "frozen_at_1400000": brief(&frz1400)}));
    }
    let value = json!({
        "label": "LANE F3 POOL MEASUREMENT - UNPROVED. Instrumented, deployed-configuration and frozen Pool ELFs in LiteSVM 0.16.0 (agave 4.2.1), signature verification off; runs at a raised compute limit (no log truncation) and, for the deployed and frozen ELFs, also at the real 1,400,000 limit",
        "source_revision": env::var("ASPIS_SOURCE_REVISION")?,
        "f3_pool_elf_sha256": sha(&f3_elf), "deployed_pool_elf_sha256": sha(&deployed_elf), "frozen_pool_elf_sha256": sha(&frozen_elf), "verifier_elf_sha256": sha(&verifier_elf),
        "input_hashes": input_hashes, "f3_compute_limit": F3_LIMIT,
        "runs": records,
    });
    fs::write(out.join("runs.json"), serde_json::to_string_pretty(&value)? + "\n")?;
    fs::write(out.join("inputs.txt"), &inputs)?;
    Ok(())
}

//! F2 v2-carrier differential replay (tool record, not a proof).
//! Reuses relayer_stage2 setup & pre-proved fixtures to emit exact F2 `.fixture` and `.rust` files
//! for the 4 real stage-2 v2 settlements, 4 legacy-v1 carrier rejections, 18 v2 carrier boundary/
//! mutation rejections, and 2 v2 withdrawal authority-hint rejections.
#[allow(dead_code, non_snake_case)]
#[path = "relayer_stage2.rs"]
mod stage2;

use anyhow::{anyhow, ensure, Context, Result};
use aspis_pool::split_pair_forest_terminal_bump_hints_v1;
const POOL_V1_NOTE_ENCRYPTED_PAYLOAD_BYTES: usize = 144;
fn validate_encrypted_note_payload_v1(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [b'A', b'S', b'N', b'E', 1, 0, 0, 0x20, 0, 1, 0, 3, 0, 96, 0, 0];
    if payload.len() == 144 && payload[..16] == HEADER { Ok(()) } else { Err(()) }
}
fn validate_recipient_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [b'A', b'S', b'N', b'E', 2, 0x01, 0x64, 0x7a, 0, 1, 0, 3, 0, 96, 0, 0];
    if payload.len() == 1232 && payload[..16] == HEADER { Ok(()) } else { Err(()) }
}
fn validate_change_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 15] = [b'A', b'S', b'N', b'E', 2, 0x02, 0, 0, 0, 1, 0, 3, 0, 96, 0];
    if payload.len() == 136 && payload[..15] == HEADER { Ok(()) } else { Err(()) }
}
use aspis_statement::pool_v1::*;
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
use std::{env, fmt::Write as _, fs, path::Path};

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
fn view(svm: &LiteSVM, a: &Address) -> (u64, Vec<u8>, bool, u64, Vec<u8>) {
    match svm.get_account(a) {
        Some(acc) => (acc.lamports, acc.owner.to_bytes().to_vec(), acc.executable, acc.rent_epoch, acc.data),
        None => (0, vec![0u8; 32], false, 0, vec![]),
    }
}
fn construct_instructions_sysvar(ixs: &[Instruction], current_index: u16) -> Vec<u8> {
    let mut out = Vec::new();
    let count = ixs.len() as u16;
    out.extend_from_slice(&count.to_le_bytes());
    let offsets_pos = out.len();
    out.resize(offsets_pos + ixs.len() * 2, 0);
    for (idx, ix) in ixs.iter().enumerate() {
        let start = out.len() as u16;
        out[offsets_pos + idx * 2..offsets_pos + idx * 2 + 2].copy_from_slice(&start.to_le_bytes());
        out.extend_from_slice(&(ix.accounts.len() as u16).to_le_bytes());
        for m in &ix.accounts {
            let flags = (m.is_signer as u8) | ((m.is_writable as u8) << 1);
            out.push(flags);
            out.extend_from_slice(&m.pubkey.to_bytes());
        }
        out.extend_from_slice(&ix.program_id.to_bytes());
        out.extend_from_slice(&(ix.data.len() as u16).to_le_bytes());
        out.extend_from_slice(&ix.data);
    }
    out.extend_from_slice(&current_index.to_le_bytes());
    out
}

#[derive(Clone, Copy)]
enum Variant {
    Normal,
    LegacyV1,
    TooShort319,
    TooLong2701,
    MinLen320Digest,
    MaxLen2700Digest,
    ZeroScheme,
    FlipChange,
    FlipRecipient,
    MissingCarrier,
    OtherProgram,
    NotAdjacent,
    AfterPool,
    WrongKind,
    WrongMagic,
    HintWrong,
    HintZero,
}

fn build_v2_carrier(ix: &Instruction, flip_recipient: bool, flip_change: bool) -> Result<Instruction> {
    let (request_bytes, _) = split_pair_forest_terminal_bump_hints_v1(&ix.data)?;
    let request = stage2::checked(decode_pool_v1_pair_forest_terminal_request_v1(request_bytes))?;
    let proof = [0x45; 32];
    let is_transfer = matches!(request.public, PoolV1PairForestTerminalPaymentV1::PrivateTransfer(_));
    let mut recipient_payload = stage2::fixture_recipient_payload_v2();
    let mut change_payload = stage2::fixture_change_payload_v2();
    if flip_recipient {
        recipient_payload[100] ^= 1;
    }
    if flip_change {
        change_payload[100] ^= 1;
    }
    let recipient = is_transfer.then_some(recipient_payload);
    let c = stage2::checked(stage2::carrier::TxV1CiphertextCarrierV2::from_terminal_pq_v2(
        &request, proof, 0, 1, recipient, change_payload,
    ))?;
    let ci = stage2::checked(stage2::carrier::build_tx_v1_ciphertext_carrier_instruction_v2(&c, stage2::PAYER))?;
    Ok(Instruction {
        program_id: stage2::address(ci.program_id),
        accounts: ci.accounts.into_iter().map(|m| AccountMeta {
            pubkey: stage2::address(m.pubkey),
            is_signer: m.is_signer,
            is_writable: m.is_writable,
        }).collect(),
        data: ci.data,
    })
}

fn build_v1_carrier(ix: &Instruction) -> Result<Instruction> {
    let (request_bytes, _) = split_pair_forest_terminal_bump_hints_v1(&ix.data)?;
    let request = stage2::checked(decode_pool_v1_pair_forest_terminal_request_v1(request_bytes))?;
    let proof = [0x45; 32];
    let is_transfer = matches!(request.public, PoolV1PairForestTerminalPaymentV1::PrivateTransfer(_));
    let v1_payload = stage2::fixture_payload();
    let recipient = is_transfer.then_some(v1_payload);
    let c = stage2::checked(stage2::carrier::TxV1CiphertextCarrierV2::from_terminal_v2(
        &request, proof, 0, 1, recipient, v1_payload,
    ))?;
    let ci = stage2::checked(stage2::carrier::build_tx_v1_ciphertext_carrier_instruction_v2(&c, stage2::PAYER))?;
    Ok(Instruction {
        program_id: stage2::address(ci.program_id),
        accounts: ci.accounts.into_iter().map(|m| AccountMeta {
            pubkey: stage2::address(m.pubkey),
            is_signer: m.is_signer,
            is_writable: m.is_writable,
        }).collect(),
        data: ci.data,
    })
}

#[allow(clippy::too_many_arguments)]
fn run_case(
    name: &str,
    f: &stage2::Fixture,
    pool_elf: &[u8],
    elf_sha: &str,
    verifier_elf: &[u8],
    noop_elf: &[u8],
    withdrawal: bool,
    fee: u32,
    variant: Variant,
    out: &Path,
) -> Result<()> {
    let fx_path = out.join(format!("{name}.fixture"));
    let rs_path = out.join(format!("{name}.rust"));
    ensure!(!fx_path.exists() && !rs_path.exists(), "exists: {}", fx_path.display());

    let (mut svm, mut pool_ix, _keys) = stage2::setup(f, pool_elf, verifier_elf, withdrawal, fee, false, noop_elf)?;
    svm = svm.with_log_bytes_limit(None);

    let mut carrier_ix = match variant {
        Variant::LegacyV1 => build_v1_carrier(&pool_ix)?,
        Variant::FlipChange => build_v2_carrier(&pool_ix, false, true)?,
        Variant::FlipRecipient => build_v2_carrier(&pool_ix, true, false)?,
        _ => build_v2_carrier(&pool_ix, false, false)?,
    };

    match variant {
        Variant::TooShort319 => {
            carrier_ix.data.truncate(319);
            ensure!(carrier_ix.data.len() == 319);
        }
        Variant::TooLong2701 => {
            carrier_ix.data.resize(2701, 0x5c);
            ensure!(carrier_ix.data.len() == 2701);
        }
        Variant::MinLen320Digest => {
            carrier_ix.data.truncate(320);
            ensure!(carrier_ix.data.len() == 320);
        }
        Variant::MaxLen2700Digest => {
            carrier_ix.data.resize(2700, 0x5c);
            ensure!(carrier_ix.data.len() == 2700);
        }
        Variant::ZeroScheme => {
            carrier_ix.data[12] = 0x00;
        }
        Variant::OtherProgram => {
            carrier_ix.program_id = stage2::address(stage2::OTHER_NOOP);
        }
        Variant::WrongKind => {
            carrier_ix.data[5] = if withdrawal { 1 } else { 2 };
        }
        Variant::WrongMagic => {
            carrier_ix.data[0] ^= 1;
        }
        Variant::HintWrong => {
            let n = pool_ix.data.len();
            pool_ix.data[n - 2] ^= 1;
        }
        Variant::HintZero => {
            let n = pool_ix.data.len();
            pool_ix.data[n - 2] = 0;
        }
        _ => {}
    }

    let filler = Instruction {
        program_id: stage2::address(stage2::OTHER_NOOP),
        accounts: vec![],
        data: vec![0],
    };
    let (instructions, pool_ix_idx): (Vec<Instruction>, u16) = match variant {
        Variant::MissingCarrier => (vec![pool_ix.clone()], 0),
        Variant::NotAdjacent => (vec![carrier_ix.clone(), filler, pool_ix.clone()], 2),
        Variant::AfterPool => (vec![pool_ix.clone(), carrier_ix.clone()], 0),
        _ => (vec![carrier_ix.clone(), pool_ix.clone()], 1),
    };

    let sysvar_ix_id = stage2::address(solana_program::sysvar::instructions::ID);
    let sysvar_owner = stage2::address(solana_program::sysvar::ID);
    let sysvar_ix_bytes = construct_instructions_sysvar(&instructions, pool_ix_idx);

    let payer = stage2::address(stage2::PAYER);
    let pool_addr = stage2::address(stage2::POOL);
    let verifier_addr = stage2::address(stage2::VERIFIER);

    // Unique instruction account keys in first-occurrence order
    let mut keys: Vec<Address> = vec![];
    for m in &pool_ix.accounts {
        if !keys.contains(&m.pubkey) {
            keys.push(m.pubkey);
        }
    }
    let pre: Vec<_> = keys.iter().map(|k| {
        if *k == sysvar_ix_id {
            (0u64, sysvar_owner.to_bytes().to_vec(), false, u64::MAX, sysvar_ix_bytes.clone())
        } else {
            view(&svm, k)
        }
    }).collect();

    let clock = svm.get_account(&stage2::address(solana_program::sysvar::clock::ID)).context("clock")?.data;
    let rent_now = svm.get_account(&stage2::address(solana_program::sysvar::rent::ID)).context("rent")?.data;

    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let message = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &payer,
        &instructions,
        svm.latest_blockhash(),
        config,
    )?);
    let account_keys: Vec<Address> = message.static_account_keys().to_vec();
    let count = message.header().num_required_signatures as usize;
    let mut sig = [0u8; 64];
    sig[..4].copy_from_slice(&(instructions.len() as u32).to_le_bytes());
    let tx = VersionedTransaction {
        signatures: (0..count).map(|_| sig.into()).collect(),
        message,
    };

    let (result, meta) = match svm.send_transaction(tx) {
        Ok(m) => ("ok".to_string(), m),
        Err(e) => {
            let full = format!("{:?}", e.err);
            let r = match full.strip_prefix("InstructionError(").and_then(|s| s.split_once(", ")) {
                Some((_, rest)) => rest.strip_suffix(')').unwrap_or(rest).to_string(),
                None => format!("tx:{full}"),
            };
            (format!("err {}", r.replace(' ', "_")), e.meta)
        }
    };

    // Write Lean fixture
    let mut fx = String::new();
    writeln!(fx, "name {name}")?;
    writeln!(fx, "program_id {}", hex(&pool_addr.to_bytes()))?;
    writeln!(fx, "data {}", hex(&pool_ix.data))?;
    ensure!(clock.len() == 40, "clock len");
    let u = |o: usize| u64::from_le_bytes(clock[o..o + 8].try_into().unwrap());
    let i = |o: usize| i64::from_le_bytes(clock[o..o + 8].try_into().unwrap());
    writeln!(fx, "clock {} {} {} {} {}", u(0), i(8), u(16), u(24), i(32))?;
    ensure!(rent_now.len() == 17, "rent len");
    writeln!(fx, "rent {} {} {}", u64::from_le_bytes(rent_now[0..8].try_into().unwrap()), u64::from_le_bytes(rent_now[8..16].try_into().unwrap()), rent_now[16])?;
    writeln!(fx, "stack_height 1")?;

    let vs = stage2::VERIFIER.to_string();
    let v_failed = meta.logs.iter().any(|l| l.starts_with(&format!("Program {vs} failed")));
    let oracle = if v_failed { result.strip_prefix("err ").unwrap_or(&result).to_string() } else { "ok".to_string() };
    writeln!(fx, "verifier {} {}", hex(&verifier_addr.to_bytes()), oracle)?;
    let ret = meta.logs.iter().rev().find_map(|l| l.strip_prefix(&format!("Program return: {vs} ")).map(|s| s.to_string()));
    if let Some(b64) = ret {
        writeln!(fx, "return_data {} {}", hex(&verifier_addr.to_bytes()), hex(&unbase64(b64.trim())?))?;
    }
    for m in &pool_ix.accounts {
        writeln!(fx, "ix_account {} {} {}", hex(&m.pubkey.to_bytes()), m.is_signer as u8, m.is_writable as u8)?;
    }
    for (k, (l, o, x, re, d)) in keys.iter().zip(pre.iter()) {
        let l = if *k == payer { l.checked_sub(meta.fee).context("fee")? } else { *l };
        writeln!(fx, "account {} {} {} {} {} {}", hex(&k.to_bytes()), l, hex(o), *x as u8, re, hexd(d))?;
    }
    fs::write(&fx_path, fx)?;

    // Write Rust outcome
    let mut rs = String::new();
    writeln!(rs, "# pool elf sha256 {elf_sha}; carrier_len {}; carrier_sha256 {}; compute {}; fee {}", carrier_ix.data.len(), stage2::sha(&carrier_ix.data), meta.compute_units_consumed, meta.fee)?;
    writeln!(rs, "result {result}")?;
    writeln!(rs, "return_data {} {}", hex(&meta.return_data.program_id.to_bytes()), hex(&meta.return_data.data))?;
    for k in &keys {
        let (l, o, x, _re, d) = if *k == sysvar_ix_id {
            (0u64, sysvar_owner.to_bytes().to_vec(), false, u64::MAX, sysvar_ix_bytes.clone())
        } else {
            view(&svm, k)
        };
        writeln!(rs, "account {} {} {} {} {}", hex(&k.to_bytes()), l, hex(&o), x as u8, hexd(&d))?;
    }
    // Only inner instructions of the Pool top-level instruction (index pool_ix_idx)
    if let Some(group) = meta.inner_instructions.get(pool_ix_idx as usize) {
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
    println!("{name}: {result}; carrier_len {}; carrier_sha256 {}; compute {}; fee {}", carrier_ix.data.len(), stage2::sha(&carrier_ix.data), meta.compute_units_consumed, meta.fee);
    Ok(())
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build only");
    let args: Vec<_> = env::args().collect();
    ensure!(args.len() == 6, "usage: f2_v2_replay <pool.so> <verifier.so> <noop.so> <fixtures-dir> <out-dir>");
    let pool_elf = fs::read(&args[1])?;
    let elf_sha = format!("{:x}", Sha256::digest(&pool_elf));
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let cache = Path::new(&args[4]);
    let out = Path::new(&args[5]);
    fs::create_dir_all(out)?;

    let f_w0 = stage2::fixture(true, 0, cache)?;
    let f_w37 = stage2::fixture(true, 37, cache)?;
    let f_t0 = stage2::fixture(false, 0, cache)?;
    let f_t37 = stage2::fixture(false, 37, cache)?;

    // 1. Four real stage-2 accepted settlements
    run_case("v2-stage2-withdrawal-0", &f_w0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 0, Variant::Normal, out)?;
    run_case("v2-stage2-withdrawal-37", &f_w37, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 37, Variant::Normal, out)?;
    run_case("v2-stage2-transfer-0", &f_t0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, false, 0, Variant::Normal, out)?;
    run_case("v2-stage2-transfer-37", &f_t37, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, false, 37, Variant::Normal, out)?;

    // 2. Four legacy v1 carrier rejections
    run_case("v2-stage2-withdrawal-0-legacy-v1", &f_w0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 0, Variant::LegacyV1, out)?;
    run_case("v2-stage2-withdrawal-37-legacy-v1", &f_w37, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 37, Variant::LegacyV1, out)?;
    run_case("v2-stage2-transfer-0-legacy-v1", &f_t0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, false, 0, Variant::LegacyV1, out)?;
    run_case("v2-stage2-transfer-37-legacy-v1", &f_t37, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, false, 37, Variant::LegacyV1, out)?;

    // 3. Eighteen v2 carrier boundary & mutation rejections
    let boundary_cases: &[(&str, &stage2::Fixture, bool, Variant)] = &[
        ("v2-withdrawal-0-too-short-319", &f_w0, true, Variant::TooShort319),
        ("v2-transfer-0-too-short-319", &f_t0, false, Variant::TooShort319),
        ("v2-withdrawal-0-too-long-2701", &f_w0, true, Variant::TooLong2701),
        ("v2-transfer-0-too-long-2701", &f_t0, false, Variant::TooLong2701),
        ("v2-withdrawal-0-min-len-320-digest", &f_w0, true, Variant::MinLen320Digest),
        ("v2-transfer-0-max-len-2700-digest", &f_t0, false, Variant::MaxLen2700Digest),
        ("v2-withdrawal-0-zero-scheme", &f_w0, true, Variant::ZeroScheme),
        ("v2-transfer-0-zero-scheme", &f_t0, false, Variant::ZeroScheme),
        ("v2-withdrawal-0-flip-change", &f_w0, true, Variant::FlipChange),
        ("v2-transfer-0-flip-recipient", &f_t0, false, Variant::FlipRecipient),
        ("v2-transfer-0-flip-change", &f_t0, false, Variant::FlipChange),
        ("v2-withdrawal-0-missing-carrier", &f_w0, true, Variant::MissingCarrier),
        ("v2-withdrawal-0-other-program", &f_w0, true, Variant::OtherProgram),
        ("v2-withdrawal-0-not-adjacent", &f_w0, true, Variant::NotAdjacent),
        ("v2-withdrawal-0-after-pool", &f_w0, true, Variant::AfterPool),
        ("v2-withdrawal-0-wrong-kind", &f_w0, true, Variant::WrongKind),
        ("v2-transfer-0-wrong-kind", &f_t0, false, Variant::WrongKind),
        ("v2-withdrawal-0-wrong-magic", &f_w0, true, Variant::WrongMagic),
    ];
    for (name, fx, w, var) in boundary_cases {
        run_case(name, fx, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, *w, 0, *var, out)?;
    }

    // 4. Two v2 withdrawal authority-hint rejections
    run_case("v2-withdrawal-0-hint-wrong", &f_w0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 0, Variant::HintWrong, out)?;
    run_case("v2-withdrawal-0-hint-zero", &f_w0, &pool_elf, &elf_sha, &verifier_elf, &noop_elf, true, 0, Variant::HintZero, out)?;

    Ok(())
}

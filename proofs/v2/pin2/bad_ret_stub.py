#!/usr/bin/env python3
"""Generate a minimal reproducible SBF v3 verifier stub (`bad_ret_verifier.so`).

Modes controlled by `accounts` and byte 0 of `accounts[6]` (`vcheck_acct`):
- Child mode (`accounts.is_empty()` and `instruction_data.len() == 888`):
  emits `instruction_data` verbatim via `set_return_data` and returns `Ok(())`.
  Used as the inner CPI target for `R03` (`ret_prog != *verifier_acct.key`).
- Mode 0 (`vcheck[0] == 0`, default):
  emits 888 bytes of malformed return data (`[0xEE; 888]`) via `set_return_data`
  and returns `Ok(())`. Kills `M12_asq2_stage4_before_stage5`.
- Mode 1 (`vcheck[0] == 1`):
  emits a valid-magic `ASR24V01` payload with a valid canonical afterstate
  (`next_pair_index = live_seq + 1`) and mismatched `binding_hash = [0x42; 32]`.
  Kills `R02_asq2_binding_hash_check`.
- Mode 2 (`vcheck[0] == 2`):
  builds a valid `ASR24V01` payload carrying `vcheck[1..33]` as `binding_hash`
  and invokes `accounts[0]` (`proof_acct`) via CPI so `accounts[0]` emits the
  return data (`ret_prog == *accounts[0].key != *verifier_acct.key`).
  Kills `R03_asq2_ret_prog_check`.
- Mode 3 (`vcheck[0] == 3`):
  emits a valid `ASR24V01` payload carrying `vcheck[1..33]` as `binding_hash`
  and valid canonical afterstate directly from `verifier_acct`, so removing any
  pre-CPI `ASQ2` check (`R04`, `R05`, `R06`, `R07`, `R08`, `R09`, `R10`, `R15`)
  allows the mutated Pool to accept and settle the invalid transaction.
"""
from pathlib import Path
import sys

CARGO_TOML = """[package]
name = "bad-ret-verifier"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib"]

[dependencies]
solana-program = "=2.3.0"
"""

LIB_RS = """use solana_program::{
    account_info::AccountInfo,
    entrypoint,
    entrypoint::ProgramResult,
    instruction::Instruction,
    program::{invoke, set_return_data},
    pubkey::Pubkey,
};

entrypoint!(process_instruction);

fn build_asr24_return(lane_data: &[u8], binding_hash: &[u8; 32]) -> [u8; 888] {
    let mut out = [0u8; 888];
    out[0..8].copy_from_slice(b"ASR24V01");
    out[8..40].copy_from_slice(binding_hash);
    // accounts[3] is lane_acct (928 bytes: 80B header + 848B IncrementalMerkleTree24)
    out[40..888].copy_from_slice(&lane_data[80..928]);
    let seq = u64::from_le_bytes(lane_data[80..88].try_into().unwrap());
    let next_seq = seq + 1;
    out[40..48].copy_from_slice(&next_seq.to_le_bytes());
    // Clear frontier[0] when next_seq is even (PAIR_EMPTY_ROOTS_24[0] = [0; 40])
    if (next_seq & 1) == 0 {
        out[40 + 48..40 + 88].fill(0);
    }
    out
}

pub fn process_instruction(
    _program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> ProgramResult {
    if accounts.is_empty() && instruction_data.len() == 888 {
        set_return_data(instruction_data);
        return Ok(());
    }
    let (mode, binding_hash) = if accounts.len() >= 7 {
        let vc = accounts[6].try_borrow_data()?;
        let m = vc.first().copied().unwrap_or(0);
        let mut bh = [0x42u8; 32];
        if vc.len() >= 33 {
            bh.copy_from_slice(&vc[1..33]);
        }
        (m, bh)
    } else {
        (0u8, [0x42u8; 32])
    };
    match mode {
        1 => {
            let lane_data = accounts[3].try_borrow_data()?;
            let out = build_asr24_return(&lane_data, &[0x42u8; 32]);
            set_return_data(&out);
            Ok(())
        }
        2 => {
            let lane_data = accounts[3].try_borrow_data()?;
            let out = build_asr24_return(&lane_data, &binding_hash);
            drop(lane_data);
            let child_ix = Instruction {
                program_id: *accounts[0].key,
                accounts: Vec::new(),
                data: out.to_vec(),
            };
            invoke(&child_ix, &[accounts[0].clone()])?;
            Ok(())
        }
        3 => {
            let lane_data = accounts[3].try_borrow_data()?;
            let out = build_asr24_return(&lane_data, &binding_hash);
            set_return_data(&out);
            Ok(())
        }
        _ => {
            set_return_data(&[0xEEu8; 888]);
            Ok(())
        }
    }
}
"""


def main() -> None:
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "bad-ret-verifier")
    (out / "src").mkdir(parents=True, exist_ok=True)
    (out / "Cargo.toml").write_text(CARGO_TOML)
    (out / "src/lib.rs").write_text(LIB_RS)
    print(f"Wrote bad-ret-verifier stub crate to {out}")


if __name__ == "__main__":
    main()

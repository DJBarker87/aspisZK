//! Minimal CPI caller test fixture for testing Aspis V2 Pool `AS2L` and the Pool CPI gate.
//!
//! Instruction format:
//! - Mode 0 (`[0, inner_ix_data...]`):
//!   Forwards `inner_ix_data` via `invoke` to `accounts[0]` with `accounts[1..]`,
//!   preserving `is_signer` and `is_writable` flags from the outer transaction.
//! - Mode 1 (`[1, bump, inner_ix_data...]`):
//!   Derives the caller's multisig authority PDA `["multisig-auth", &[bump]]` under this program,
//!   marks any forwarded account in `accounts[1..]` matching that PDA as `is_signer = true`,
//!   and calls `invoke_signed` to `accounts[0]` with `accounts[1..]`.
//! - Mode 2 (`[2, inner_ix_data...]`):
//!   Forwards `inner_ix_data` via `invoke` to `accounts[0]` with `accounts[1..]`,
//!   explicitly clearing `is_signer = false` on every forwarded account (tests unsigned CPI).

use solana_program::{
    account_info::AccountInfo,
    entrypoint,
    entrypoint::ProgramResult,
    instruction::{AccountMeta, Instruction},
    program::{invoke, invoke_signed},
    program_error::ProgramError,
    pubkey::Pubkey,
};

pub const MULTISIG_AUTH_SEED: &[u8] = b"multisig-auth";

entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    if accounts.is_empty() || instruction_data.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let target_program = *accounts[0].key;
    let inner_accounts = &accounts[1..];
    match instruction_data[0] {
        0 => {
            let metas: Vec<AccountMeta> = inner_accounts
                .iter()
                .map(|a| {
                    if a.is_writable {
                        AccountMeta::new(*a.key, a.is_signer)
                    } else {
                        AccountMeta::new_readonly(*a.key, a.is_signer)
                    }
                })
                .collect();
            let ix = Instruction {
                program_id: target_program,
                accounts: metas,
                data: instruction_data[1..].to_vec(),
            };
            invoke(&ix, inner_accounts)
        }
        1 => {
            if instruction_data.len() < 2 {
                return Err(ProgramError::InvalidInstructionData);
            }
            let bump = instruction_data[1];
            let seeds: &[&[u8]] = &[MULTISIG_AUTH_SEED, &[bump]];
            let pda = Pubkey::create_program_address(seeds, program_id)
                .map_err(|_| ProgramError::InvalidSeeds)?;
            let metas: Vec<AccountMeta> = inner_accounts
                .iter()
                .map(|a| {
                    let signer = a.is_signer || *a.key == pda;
                    if a.is_writable {
                        AccountMeta::new(*a.key, signer)
                    } else {
                        AccountMeta::new_readonly(*a.key, signer)
                    }
                })
                .collect();
            let ix = Instruction {
                program_id: target_program,
                accounts: metas,
                data: instruction_data[2..].to_vec(),
            };
            invoke_signed(&ix, inner_accounts, &[seeds])
        }
        2 => {
            let metas: Vec<AccountMeta> = inner_accounts
                .iter()
                .map(|a| {
                    if a.is_writable {
                        AccountMeta::new(*a.key, false)
                    } else {
                        AccountMeta::new_readonly(*a.key, false)
                    }
                })
                .collect();
            let ix = Instruction {
                program_id: target_program,
                accounts: metas,
                data: instruction_data[1..].to_vec(),
            };
            invoke(&ix, inner_accounts)
        }
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

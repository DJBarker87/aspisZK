#!/usr/bin/env python3
"""Overlay B4 for native quintic F width-24: on-chain verifier adapter, Pool settlement
path (`ASQ24V01` / `ASR24V01`), and signed LiteSVM eight-payment matrix runner.

Adds:
  - `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs`
  - `programs/aspis-pool/src/pair_forest_w24.rs`
  - `stage/proofs/emission/r1-cost-probe/src/bin/f5w24_matrix.rs` (when stage/ exists)

Leaves all existing V1 (`ASQ8` / `ASR8`) and Phase A (`f5_*`) paths untouched.
"""
from pathlib import Path

R1_POOL_ADAPTER_W24_RS = r'''//! On-chain SBF v3 adapter for width-24 native quintic F proofs (`ASQ24V01` -> `ASR24V01`).

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES as PROOF_BYTES_24;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_statement::pool_v1::f5w24_types::{
    terminal_result_binding_hash_24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24,
    TERMINAL_RESULT_24_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, decode_verifier_registry_entry_v2,
    decode_verifier_registry_v2, POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
};
use solana_program::{
    account_info::AccountInfo, hash::hashv, program_error::ProgramError, pubkey::Pubkey,
};

#[inline(always)]
fn sol_hash(slices: &[&[u8]]) -> [u8; 32] {
    hashv(slices).to_bytes()
}

#[inline(never)]
fn auth_master_and_registry(
    program_id: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_acct: &AccountInfo<'_>,
    registry_acct: &AccountInfo<'_>,
    entry_acct: &AccountInfo<'_>,
) -> Result<(), ProgramError> {
    let master_data = master_acct.try_borrow_data()?;
    let master = decode_pool_v1_pair_forest_master_v1(&master_data)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    drop(master_data);
    let reg_program = Pubkey::new_from_array(master.verifier_policy.registry_program);
    if registry_acct.owner != &reg_program || entry_acct.owner != &reg_program {
        return Err(ProgramError::IncorrectProgramId);
    }
    if master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0 {
        let reg_data = registry_acct.try_borrow_data()?;
        let _reg = decode_verifier_registry_v2(&reg_data)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        drop(reg_data);
        let ent_data = entry_acct.try_borrow_data()?;
        let entry = decode_verifier_registry_entry_v2(&ent_data)
            .map_err(|_| ProgramError::InvalidAccountData)?;
        drop(ent_data);
        if entry.profile_binding != req.verifier_profile
            || entry.release_binding != req.verifier_release
            || entry.verifier_program != program_id.to_bytes()
        {
            return Err(ProgramError::InvalidAccountData);
        }
    }
    Ok(())
}

#[inline(never)]
fn check_checkpoint_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    checkpoint_acct: &AccountInfo<'_>,
) -> Result<(), ProgramError> {
    let ckpt_data = checkpoint_acct.try_borrow_data()?;
    let ckpt =
        PairForestCheckpoint24::decode(&ckpt_data).map_err(|_| ProgramError::InvalidAccountData)?;
    if ckpt.master != master_key.to_bytes()
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.global_root != req.payment.anchor_root()
        || ckpt.deployment_domain != req.payment.deployment_domain()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

#[inline(never)]
fn build_stmt_boxed_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    lane_acct: &AccountInfo<'_>,
    afterstate_bytes: &[u8],
) -> Result<(Box<PairForestTerminalStatement24>, u64), ProgramError> {
    let lane_data = lane_acct.try_borrow_data()?;
    let lane =
        PairForestLaneState24::decode(&lane_data).map_err(|_| ProgramError::InvalidAccountData)?;
    if lane.master != master_key.to_bytes() || lane.lane_id != req.output_lane {
        return Err(ProgramError::InvalidAccountData);
    }
    let afterstate =
        PairVerifiedAfterstate24::decode(afterstate_bytes).map_err(|_| ProgramError::InvalidAccountData)?;
    let live_seq = lane.tree.next_leaf_index;
    let stmt = Box::new(PairForestTerminalStatement24 {
        payment: req.payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: req.pool,
                deployment_domain: req.payment.deployment_domain(),
                sequence: live_seq,
                next_pair_index: live_seq,
                current_root: lane.tree.root,
                frontier: lane.tree.frontier,
            },
            candidate_afterstate: afterstate,
            output_lane: req.output_lane,
            checkpoint_sequence: req.checkpoint_sequence,
        },
    });
    Ok((stmt, live_seq))
}

#[inline(never)]
fn encode_result_w24(
    req: &PairForestTerminalRequest24,
    live_seq: u64,
    afterstate: &PairVerifiedAfterstate24,
) -> Result<Vec<u8>, ProgramError> {
    let pay_bytes = req
        .payment
        .encode()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let binding_hash = terminal_result_binding_hash_24(
        sol_hash,
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        &pay_bytes,
    );
    let mut out = vec![0u8; TERMINAL_RESULT_24_BYTES];
    out[0..8].copy_from_slice(aspis_statement::pool_v1::f5w24_types::MAGIC_RESULT_24);
    out[8..40].copy_from_slice(&binding_hash);
    out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(&afterstate.encode());
    Ok(out)
}

/// Accounts: [0] proof, [1] master, [2] checkpoint, [3] lane, [4] registry, [5] entry, [6] vcheck.
#[inline(never)]
pub(super) fn process_w24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    data: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    if accounts.len() != 7 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let proof_acct = &accounts[0];
    let master_acct = &accounts[1];
    let checkpoint_acct = &accounts[2];
    let lane_acct = &accounts[3];
    let registry_acct = &accounts[4];
    let entry_acct = &accounts[5];
    let vcheck_acct = &accounts[6];

    if proof_acct.is_writable
        || proof_acct.executable
        || vcheck_acct.owner != program_id
        || vcheck_acct.is_writable
        || vcheck_acct.executable
    {
        return Err(ProgramError::InvalidAccountData);
    }

    let req = Box::new(
        PairForestTerminalRequest24::decode(data).map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    let pool_key = Pubkey::new_from_array(req.pool);
    if master_acct.owner != &pool_key
        || checkpoint_acct.owner != &pool_key
        || lane_acct.owner != &pool_key
    {
        return Err(ProgramError::IncorrectProgramId);
    }

    auth_master_and_registry(program_id, &req, master_acct, registry_acct, entry_acct)?;
    check_checkpoint_w24(&req, master_acct.key, checkpoint_acct)?;

    let proof_data = proof_acct.try_borrow_data()?;
    if proof_data.len() != TREE_STATE_24_BYTES + PROOF_BYTES_24 {
        return Err(ProgramError::InvalidAccountData);
    }
    let (stmt, live_seq) =
        build_stmt_boxed_w24(&req, master_acct.key, lane_acct, &proof_data[..TREE_STATE_24_BYTES])?;

    f5w24_one_tx::verify_unobserved(
        &stmt,
        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],
        super::SolanaDigest,
    )
    .map_err(super::error)?;

    encode_result_w24(&req, live_seq, &stmt.transition.candidate_afterstate)
}
'''


PAIR_FOREST_W24_RS = r'''//! On-chain Pool settlement for width-24 native quintic F proofs (`ASQ24V01` / `ASR24V01`).
//!
//! Shares Pool master, registry authentication, delivery carrier (`ASC8`), vault
//! authority, SPL Token `transfer_checked`, and native SOL lamport transfer logic
//! with V1 while operating on 10-limb (40-byte) width-24 Poseidon2 digests.

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, IncrementalMerkleTree24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalResult24, PaymentPublic24, LANE_ACCOUNT_24_BYTES, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
};
use aspis_statement::poseidon24::{encode_digest24_canonical, POSEIDON24_DIGEST_BYTES};
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    hash::hashv,
    instruction::{AccountMeta, Instruction},
    program::{get_return_data, invoke, invoke_signed, set_return_data},
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
};

use crate::account_write::transfer_lamports_v1;
use crate::error::PoolV1ProgramError;
use crate::history::pool_v1_root_page_address;
use crate::pair_forest::{
    check_delivery_carrier_bytes_v1, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
};
use crate::registry::{authenticate_verifier_selection_v1, VerifierSelectionV1};
use crate::vault::{
    is_native_sol_identity_v1, pool_v1_native_vault_address, pool_v1_vault_authority_address,
    pool_v1_vault_token_account_address, value_to_base_units_v1, LEGACY_SPL_TOKEN_PROGRAM_ID,
    POOL_V1_VAULT_AUTHORITY_SEED,
};

pub const NULLIFIER_MARKER_24_SEED: &[u8] = b"pair_nullifier24";
pub const NULLIFIER_MARKER_24_BYTES: usize = 8 + POSEIDON24_DIGEST_BYTES; // 48
pub const W24_BUMP_HINTS_BYTES: usize = 4; // [lane, page, marker, vault_auth]
const SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT: u8 = 12;

pub fn pool_v1_pair_forest_nullifier_marker_24_address(
    program_id: &Pubkey,
    master: &Pubkey,
    nullifier_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[
            NULLIFIER_MARKER_24_SEED,
            master.as_ref(),
            &nullifier_bytes[..32],
            &nullifier_bytes[32..40],
        ],
        program_id,
    )
}

#[inline(always)]
fn sol_hash(slices: &[&[u8]]) -> [u8; 32] {
    hashv(slices).to_bytes()
}

fn create_marker_account_24<'info>(
    program_id: &Pubkey,
    master: &Pubkey,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    marker_bump: u8,
    payer: &AccountInfo<'info>,
    marker: &AccountInfo<'info>,
    system_program: &AccountInfo<'info>,
    rent: &Rent,
) -> ProgramResult {
    let lamports = rent.minimum_balance(NULLIFIER_MARKER_24_BYTES);
    // SystemProgram::CreateAccount instruction (discriminant 0: u32 + lamports: u64 + space: u64 + owner: [u8; 32])
    let mut ix_data = vec![0u8; 52];
    ix_data[0..4].copy_from_slice(&0u32.to_le_bytes());
    ix_data[4..12].copy_from_slice(&lamports.to_le_bytes());
    ix_data[12..20].copy_from_slice(&(NULLIFIER_MARKER_24_BYTES as u64).to_le_bytes());
    ix_data[20..52].copy_from_slice(program_id.as_ref());
    let ix = Instruction {
        program_id: *system_program.key,
        accounts: vec![
            AccountMeta::new(*payer.key, true),
            AccountMeta::new(*marker.key, true),
        ],
        data: ix_data,
    };
    let bump = [marker_bump];
    let seeds: &[&[u8]] = &[
        NULLIFIER_MARKER_24_SEED,
        master.as_ref(),
        &nf_bytes[..32],
        &nf_bytes[32..40],
        &bump,
    ];
    invoke_signed(&ix, &[payer.clone(), marker.clone(), system_program.clone()], &[seeds])
}

fn spl_transfer_checked_24<'info>(
    program_id: &Pubkey,
    master: &Pubkey,
    vault_auth_bump: u8,
    vault: &AccountInfo<'info>,
    mint: &AccountInfo<'info>,
    dest: &AccountInfo<'info>,
    authority: &AccountInfo<'info>,
    token_program: &AccountInfo<'info>,
    amount: u64,
    decimals: u8,
) -> ProgramResult {
    let mut data = vec![0u8; 10];
    data[0] = SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;
    let ix = Instruction {
        program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(*vault.key, false),
            AccountMeta::new_readonly(*mint.key, false),
            AccountMeta::new(*dest.key, false),
            AccountMeta::new_readonly(*authority.key, true),
        ],
        data,
    };
    let bump = [vault_auth_bump];
    let seeds: &[&[u8]] = &[POOL_V1_VAULT_AUTHORITY_SEED, master.as_ref(), &bump];
    invoke_signed(
        &ix,
        &[
            vault.clone(),
            mint.clone(),
            dest.clone(),
            authority.clone(),
            token_program.clone(),
        ],
        &[seeds],
    )
}

#[inline(never)]
fn check_ckpt_and_lane_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    ckpt_acct: &AccountInfo<'_>,
    lane_acct: &AccountInfo<'_>,
) -> Result<(u64, u8), ProgramError> {
    let ckpt_data = ckpt_acct.try_borrow_data()?;
    let ckpt =
        PairForestCheckpoint24::decode(&ckpt_data).map_err(|_| ProgramError::InvalidAccountData)?;
    drop(ckpt_data);
    if ckpt.master != master_key.to_bytes()
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.global_root != req.payment.anchor_root()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane_data = lane_acct.try_borrow_data()?;
    let lane_before =
        PairForestLaneState24::decode(&lane_data).map_err(|_| ProgramError::InvalidAccountData)?;
    drop(lane_data);
    if lane_before.master != master_key.to_bytes() || lane_before.lane_id != req.output_lane {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok((lane_before.tree.next_leaf_index, lane_before.bump))
}

#[inline(never)]
fn verify_and_commit_afterstate_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    lane_bump: u8,
    live_seq: u64,
    ret_bytes: &[u8],
    lane_acct: &AccountInfo<'_>,
    page_acct: &AccountInfo<'_>,
) -> ProgramResult {
    let result = Box::new(
        PairForestTerminalResult24::decode(ret_bytes)
            .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData)?,
    );
    let pay_bytes = req
        .payment
        .encode()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let expected_binding = terminal_result_binding_hash_24(
        sol_hash,
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        &pay_bytes,
    );
    if result.binding_hash != expected_binding
        || result.afterstate.next_pair_index != live_seq + 1
    {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }
    let lane_after = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id: req.output_lane,
        bump: lane_bump,
        tree: IncrementalMerkleTree24 {
            next_leaf_index: result.afterstate.next_pair_index,
            root: result.afterstate.next_root,
            frontier: result.afterstate.next_frontier,
        },
    });
    {
        let mut ldata = lane_acct.try_borrow_mut_data()?;
        if ldata.len() != LANE_ACCOUNT_24_BYTES {
            return Err(ProgramError::InvalidAccountData);
        }
        ldata.copy_from_slice(&lane_after.encode());
    }
    {
        let mut pdata = page_acct.try_borrow_mut_data()?;
        if pdata.len() >= 48 {
            pdata[0..8].copy_from_slice(&result.afterstate.next_pair_index.to_le_bytes());
            pdata[8..48].copy_from_slice(&encode_digest24_canonical(&result.afterstate.next_root));
        }
    }
    Ok(())
}

#[inline(never)]
pub(crate) fn process_pair_forest_terminal_w24<'info>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    current_slot: u64,
    rent: &Rent,
) -> ProgramResult {
    if instruction_data.len() != TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let req_bytes = &instruction_data[..TERMINAL_REQUEST_24_BYTES];
    let hints = &instruction_data[TERMINAL_REQUEST_24_BYTES..];
    let (_lane_bump, _page_bump, marker_bump, vault_auth_bump) =
        (hints[0], hints[1], hints[2], hints[3]);

    let req = Box::new(
        PairForestTerminalRequest24::decode(req_bytes)
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    if req.pool != program_id.to_bytes() {
        return Err(ProgramError::IncorrectProgramId);
    }

    if accounts.len() < 13 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let master_acct = &accounts[0];
    let ckpt_acct = &accounts[1];
    let lane_acct = &accounts[2];
    let page_acct = &accounts[3];
    let marker_acct = &accounts[4];
    let payer_acct = &accounts[5];
    let system_acct = &accounts[6];
    let registry_acct = &accounts[7];
    let entry_acct = &accounts[8];
    let verifier_acct = &accounts[9];
    let proof_acct = &accounts[10];
    let sysvar_acct = &accounts[accounts.len() - 1];
    let vcheck_acct = &accounts[accounts.len() - 2];

    if master_acct.owner != program_id
        || ckpt_acct.owner != program_id
        || lane_acct.owner != program_id
        || !lane_acct.is_writable
        || page_acct.owner != program_id
        || !page_acct.is_writable
        || !marker_acct.is_writable
        || !payer_acct.is_signer
        || !payer_acct.is_writable
    {
        return Err(ProgramError::InvalidAccountData);
    }

    let master_data = master_acct.try_borrow_data()?;
    let master = Box::new(
        decode_pool_v1_pair_forest_master_v1(&master_data)
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    drop(master_data);

    let mint_key = Pubkey::new_from_array(master.identity.asset_mint);
    let (expected_master, _) = pool_v1_pair_forest_master_address(program_id, &mint_key);
    if *master_acct.key != expected_master {
        return Err(ProgramError::InvalidSeeds);
    }

    // Check output lane & PDAs
    let expected_lane_id =
        pair_forest_output_lane_24(&req.payment.nullifier()).map_err(|_| ProgramError::InvalidInstructionData)?;
    if expected_lane_id != req.output_lane {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (expected_ckpt, _) =
        pool_v1_pair_forest_checkpoint_address(program_id, master_acct.key, req.checkpoint_sequence);
    let (expected_lane, _) =
        pool_v1_pair_forest_lane_address(program_id, master_acct.key, req.output_lane)
            .map_err(|_| ProgramError::InvalidSeeds)?;
    let (expected_page, _) = pool_v1_root_page_address(program_id, lane_acct.key, 0);
    if *ckpt_acct.key != expected_ckpt
        || *lane_acct.key != expected_lane
        || *page_acct.key != expected_page
    {
        return Err(ProgramError::InvalidSeeds);
    }

    // Nullifier replay guard & PDA check
    let nf_bytes = encode_digest24_canonical(&req.payment.nullifier());
    let expected_marker = Pubkey::create_program_address(
        &[
            NULLIFIER_MARKER_24_SEED,
            master_acct.key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &[marker_bump],
        ],
        program_id,
    )
    .map_err(|_| ProgramError::InvalidSeeds)?;
    if *marker_acct.key != expected_marker {
        return Err(ProgramError::InvalidSeeds);
    }
    if marker_acct.owner == program_id || marker_acct.data_len() != 0 {
        return Err(PoolV1ProgramError::NullifierAlreadyConsumed.into());
    }

    let (live_seq, lane_bump) = check_ckpt_and_lane_w24(&req, master_acct.key, ckpt_acct, lane_acct)?;

    // Authenticate verifier registry & entry
    let _auth = authenticate_verifier_selection_v1(
        master_acct.key,
        &master.verifier_policy,
        &accounts[7..9],
        VerifierSelectionV1 {
            verifier_program: verifier_acct.key.to_bytes(),
            profile_binding: req.verifier_profile,
            release_binding: req.verifier_release,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        },
        current_slot,
    )?;
    if !verifier_acct.executable {
        return Err(PoolV1ProgramError::InvalidVerifierProgramAccount.into());
    }
    if vcheck_acct.owner != verifier_acct.key || vcheck_acct.is_writable {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }

    // Authenticate delivery carrier (ASC8) in Instructions sysvar
    if *sysvar_acct.key != solana_sdk_ids::sysvar::instructions::ID
        || sysvar_acct.is_writable
        || sysvar_acct.is_signer
    {
        return Err(PoolV1ProgramError::InvalidInstructionsSysvar.into());
    }
    let withdrawal = matches!(req.payment, PaymentPublic24::Withdrawal(_));
    {
        let sys_data = sysvar_acct.try_borrow_data()?;
        check_delivery_carrier_bytes_v1(
            &sys_data,
            &program_id.to_bytes(),
            withdrawal,
            &req.payment.delivery_digest(),
        )?;
    }

    // Invoke selected verifier via CPI with exact 429-byte ASQ24V01 request
    let cpi_ix = Instruction {
        program_id: *verifier_acct.key,
        accounts: vec![
            AccountMeta::new_readonly(*proof_acct.key, false),
            AccountMeta::new_readonly(*master_acct.key, false),
            AccountMeta::new_readonly(*ckpt_acct.key, false),
            AccountMeta::new_readonly(*lane_acct.key, false),
            AccountMeta::new_readonly(*registry_acct.key, false),
            AccountMeta::new_readonly(*entry_acct.key, false),
            AccountMeta::new_readonly(*vcheck_acct.key, false),
        ],
        data: req_bytes.to_vec(),
    };
    invoke(
        &cpi_ix,
        &[
            proof_acct.clone(),
            master_acct.clone(),
            ckpt_acct.clone(),
            lane_acct.clone(),
            registry_acct.clone(),
            entry_acct.clone(),
            vcheck_acct.clone(),
            verifier_acct.clone(),
        ],
    )?;

    // Read & authenticate 888-byte ASR24V01 return data and commit lane/page
    let (ret_prog, ret_bytes) =
        get_return_data().ok_or(PoolV1ProgramError::InvalidVerifierReturnData)?;
    if ret_prog != *verifier_acct.key {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }
    verify_and_commit_afterstate_w24(
        &req,
        master_acct.key,
        lane_bump,
        live_seq,
        &ret_bytes,
        lane_acct,
        page_acct,
    )?;

    // Create & write nullifier marker PDA (prevents replay)
    create_marker_account_24(
        program_id,
        master_acct.key,
        &nf_bytes,
        marker_bump,
        payer_acct,
        marker_acct,
        system_acct,
        rent,
    )?;
    {
        let mut mdata = marker_acct.try_borrow_mut_data()?;
        mdata[0..8].copy_from_slice(b"ASNF24V1");
        mdata[8..48].copy_from_slice(&nf_bytes);
    }

    // Execute settlement transfers (native SOL or SPL Token)
    let token_accounts = &accounts[11..accounts.len() - 2];
    let native = is_native_sol_identity_v1(&master.identity);
    let fee = req.payment.fee_amount();
    let fee_payout = req.payment.fee_payout_token_account();
    let (wd_amount, wd_dest) = match req.payment {
        PaymentPublic24::Withdrawal(p) => (p.amount, p.destination_token_account),
        PaymentPublic24::PrivateTransfer(_) => (0, [0u8; 32]),
    };

    if native {
        let (expected_vault, _) = pool_v1_native_vault_address(program_id, master_acct.key);
        let mut idx = 0usize;
        if withdrawal || fee > 0 {
            let vault_acct = &token_accounts[idx];
            idx += 1;
            if *vault_acct.key != expected_vault || !vault_acct.is_writable {
                return Err(ProgramError::InvalidAccountData);
            }
            if withdrawal {
                let dest_acct = &token_accounts[idx];
                idx += 1;
                if dest_acct.key.to_bytes() != wd_dest || !dest_acct.is_writable {
                    return Err(ProgramError::InvalidAccountData);
                }
                let lamports = value_to_base_units_v1(wd_amount, 9)?;
                transfer_lamports_v1(vault_acct, dest_acct, lamports)?;
            }
            if fee > 0 {
                let payout_acct = &token_accounts[idx];
                if payout_acct.key.to_bytes() != fee_payout || !payout_acct.is_writable {
                    return Err(ProgramError::InvalidAccountData);
                }
                let lamports = value_to_base_units_v1(fee, 9)?;
                transfer_lamports_v1(vault_acct, payout_acct, lamports)?;
            }
        }
    } else if withdrawal || fee > 0 {
        let mint_acct = &token_accounts[0];
        let vault_acct = &token_accounts[1];
        let (dest_opt, auth_acct, tok_prog_acct, payout_opt) = if withdrawal {
            let dest = &token_accounts[2];
            let auth = &token_accounts[3];
            let tp = &token_accounts[4];
            let po = if fee > 0 { Some(&token_accounts[5]) } else { None };
            (Some(dest), auth, tp, po)
        } else {
            let auth = &token_accounts[2];
            let tp = &token_accounts[3];
            let po = Some(&token_accounts[4]);
            (None, auth, tp, po)
        };
        let (expected_vault, _) = pool_v1_vault_token_account_address(program_id, master_acct.key);
        let (expected_auth, _) = pool_v1_vault_authority_address(program_id, master_acct.key);
        if *mint_acct.key != mint_key
            || *vault_acct.key != expected_vault
            || *auth_acct.key != expected_auth
            || *tok_prog_acct.key != LEGACY_SPL_TOKEN_PROGRAM_ID
        {
            return Err(ProgramError::InvalidAccountData);
        }
        let decimals = {
            let mdata = mint_acct.try_borrow_data()?;
            if mdata.len() < 45 {
                return Err(ProgramError::InvalidAccountData);
            }
            mdata[44]
        };
        if let Some(dest_acct) = dest_opt {
            if dest_acct.key.to_bytes() != wd_dest || !dest_acct.is_writable {
                return Err(ProgramError::InvalidAccountData);
            }
            let amt = value_to_base_units_v1(wd_amount, decimals)?;
            spl_transfer_checked_24(
                program_id,
                master_acct.key,
                vault_auth_bump,
                vault_acct,
                mint_acct,
                dest_acct,
                auth_acct,
                tok_prog_acct,
                amt,
                decimals,
            )?;
        }
        if let Some(payout_acct) = payout_opt {
            if payout_acct.key.to_bytes() != fee_payout || !payout_acct.is_writable {
                return Err(ProgramError::InvalidAccountData);
            }
            let amt = value_to_base_units_v1(fee, decimals)?;
            spl_transfer_checked_24(
                program_id,
                master_acct.key,
                vault_auth_bump,
                vault_acct,
                mint_acct,
                payout_acct,
                auth_acct,
                tok_prog_acct,
                amt,
                decimals,
            )?;
        }
    }

    set_return_data(&ret_bytes);
    Ok(())
}
'''


F5W24_MATRIX_RS = r'''//! Signed LiteSVM eight-payment matrix for width-24 native quintic F (Phase B).
//!
//! Runs SOL/SPL x transfer/withdrawal x fee 0/37 at strict 1,299,999 CU limit (or DIAG=1 -> 2,000,000),
//! checking return data, settled balances, lane account update, and state-preserving replay rejection.
//!
//! Usage: f5w24_matrix <aspis_pool_w24.so> <f5w24.so> <spl_noop.so> <out.json> [--single-spl-withdrawal]

use anyhow::{anyhow, ensure, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::{M31, P};
use aspis_pool::pair_forest_w24::pool_v1_pair_forest_nullifier_marker_24_address;
use aspis_pool::*;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{f5w24_one_tx, f5w24_prover, transport::Variant};
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, IncrementalMerkleTree24,
    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24,
    WithdrawalPublic24,
};
use aspis_statement::pool_v1::*;
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,
    note_commitment_24, pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use litesvm::LiteSVM;
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::fs;
use std::path::Path;

const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
const REGISTRY: Pubkey = Pubkey::new_from_array([0x44; 32]);
const VERIFIER: Pubkey = Pubkey::new_from_array([0x46; 32]);
const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
const PROOF_KEY: Pubkey = Pubkey::new_from_array([0x48; 32]);
const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
const DOMAIN: [u8; 32] = [0x55; 32];
const PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];
const NATIVE_RENT_MIN: u64 = 890_880;
const NATIVE_DONATION: u64 = 3_000_017;

fn address(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}

fn sha_hex(b: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(b).into();
    let mut s = String::with_capacity(64);
    for x in d {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn sha_slices(slices: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for s in slices {
        h.update(s);
    }
    h.finalize().into()
}

fn signer() -> &'static solana_keypair::Keypair {
    static KEY: std::sync::OnceLock<solana_keypair::Keypair> = std::sync::OnceLock::new();
    KEY.get_or_init(|| {
        let path = std::env::var_os("SIM_SIGNER").expect("SIM_SIGNER env var required");
        solana_keypair::read_keypair_file(path).expect("read SIM_SIGNER keypair")
    })
}

fn sim_payer() -> Pubkey {
    Pubkey::new_from_array(signer().pubkey().to_bytes())
}

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % P)
    }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO {
            d[9] = M31::ONE;
        }
        d
    }
}

fn make_carrier_payload(withdrawal: bool) -> (Vec<u8>, [u8; 32]) {
    // Valid ASC8 v2 carrier payload >= 320 bytes:
    // [0..4] = "ASC8", [4] = 2 (v2), [kind_offset] = 1 (transfer) / 2 (withdrawal), [scheme_offset] = 1
    let mut data = vec![0x33u8; 400];
    data[..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
    data[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
    data[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = if withdrawal { 2 } else { 1 };
    data[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 1;
    let digest = sha_slices(&[
        POOL_V1_DELIVERY_DIGEST_DOMAIN,
        &data[POOL_V2_DELIVERY_RANGE_START..],
    ]);
    (data, digest)
}

fn token_account_data(mint: Pubkey, authority: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(authority.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn token_balance(s: &LiteSVM, key: Pubkey, native: bool) -> u64 {
    let acct = s.get_account(&address(key)).unwrap();
    if native {
        acct.lamports
    } else {
        u64::from_le_bytes(acct.data[64..72].try_into().unwrap())
    }
}

fn run_case(
    pool_elf: &[u8],
    verifier_elf: &[u8],
    noop_elf: &[u8],
    cache_dir: &Path,
    native: bool,
    withdrawal: bool,
    fee: u32,
    seed: u64,
) -> Result<serde_json::Value> {
    let asset_label = if native { "SOL" } else { "SPL" };
    let op_label = if withdrawal { "withdrawal" } else { "transfer" };
    let case_name = format!("{asset_label}-{op_label}-fee{fee}");
    let limit: u32 = if std::env::var_os("DIAG").is_some() { 2_000_000 } else { 1_299_999 };

    let mut rng = Rng(seed);
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let token_prog = if native { NATIVE_SOL_TOKEN_PROGRAM_ID } else { LEGACY_SPL_TOKEN_PROGRAM_ID };
    let asset_id = if native { M31(1) } else { M31(77) };
    let unit: u64 = if native { 1_000_000 } else { 1_000 };
    let (master_key, master_bump) = pool_v1_pair_forest_master_address(&POOL, &asset_mint);
    let (carrier_data, delivery_digest) = make_carrier_payload(withdrawal);

    // Build width-24 deposit & super-root checkpoint
    let nk = rng.digest24();
    let owner = derive_owner_key_24(&nk);
    let in_salt = rng.digest24();
    let in_val = 1_000u32;
    let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
    let pair_leaf = PairLeafWitness24::single_output(in_cm).map_err(|_| anyhow!("leaf"))?;
    let (in_tree, _) = IncrementalMerkleTree24::empty().append_one(pair_leaf.leaf_digest()).map_err(|_| anyhow!("app"))?;
    let input_lane = 3u8;
    let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
    lane_roots[usize::from(input_lane)] = in_tree.root;
    let global_root = pair_forest_global_root_24(&lane_roots);
    let h01 = merkle_node_compress_24(&lane_roots[0], &lane_roots[1]);
    let h45 = merkle_node_compress_24(&lane_roots[4], &lane_roots[5]);
    let h67 = merkle_node_compress_24(&lane_roots[6], &lane_roots[7]);
    let super_sibs = [lane_roots[2], h01, merkle_node_compress_24(&h45, &h67)];
    let mem_sibs: [Digest24; 20] = core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]);
    let input_w = PairInputNoteWitness24 {
        nullifier_key: nk,
        value: in_val,
        salt: in_salt,
        pair_leaf,
        selected_second: false,
        membership_siblings: mem_sibs,
        membership_index: 0,
        input_lane,
        super_root_siblings: super_sibs,
    };
    let nullifier = derive_nullifier_24(&nk, &in_salt);
    let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| anyhow!("lane"))?;
    let (lane_key, lane_bump) = pool_v1_pair_forest_lane_address(&POOL, &master_key, output_lane).map_err(|e| anyhow!("{e:?}"))?;
    let (ckpt_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);
    let (page_key, page_bump) = pool_v1_root_page_address(&POOL, &lane_key, 0);
    let nf_bytes = encode_digest24_canonical(&nullifier);
    let (marker_key, marker_bump) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);

    // Output lane live snapshot (5 existing leaves)
    let mut live_tree = IncrementalMerkleTree24::empty();
    for _ in 0..5 {
        let d = rng.digest24();
        live_tree = live_tree.append_one(d).map_err(|_| anyhow!("live"))?.0;
    }
    let snapshot = PairLiveSnapshot24 {
        pool: POOL.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: live_tree.next_leaf_index,
        next_pair_index: live_tree.next_leaf_index,
        current_root: live_tree.root,
        frontier: live_tree.frontier,
    };

    let fee_payout = if fee > 0 { PAYOUT.to_bytes() } else { [0u8; 32] };
    let wd_amount = 250u32;
    let (trace, stmt) = if withdrawal {
        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - wd_amount - fee, salt: rng.digest24() };
        let pub_w = WithdrawalPublic24 {
            pool: POOL.to_bytes(),
            deployment_domain: DOMAIN,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: wd_amount,
            destination_token_account: DEST.to_bytes(),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest,
        };
        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 1).map_err(|_| anyhow!("wtrace"))?
    } else {
        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };
        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - 600 - fee, salt: rng.digest24() };
        let pub_t = PrivateTransferPublic24 {
            pool: POOL.to_bytes(),
            deployment_domain: DOMAIN,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &rec_w.salt),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest,
        };
        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).map_err(|_| anyhow!("ttrace"))?
    };

    // Prove (with disk cache keyed by statement hash)
    fs::create_dir_all(cache_dir)?;
    let stmt_sha = sha_hex(&stmt.encode_public_bytes().map_err(|_| anyhow!("enc"))?);
    let cache_path = cache_dir.join(format!("{case_name}-{}.bin", &stmt_sha[..16]));
    let proof = if cache_path.exists() {
        fs::read(&cache_path)?
    } else {
        let (p, ranks, attempt) = f5w24_prover::prove_f5w24_fixture_with_ranks(
            &stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32],
        ).map_err(|e| anyhow!("prove {case_name}: {e:?}"))?;
        eprintln!("  proved {case_name}: {} bytes, attempt={attempt}, ranks={ranks:?}", p.len());
        fs::write(&cache_path, &p)?;
        p
    };
    f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| anyhow!("host verify {case_name}: {e:?}"))?;
    let proof_sha = sha_hex(&proof);

    // Build proof account bytes: 848 B afterstate + 96,051 B proof
    let mut proof_acct_data = Vec::with_capacity(848 + proof.len());
    proof_acct_data.extend_from_slice(&stmt.transition.candidate_afterstate.encode());
    proof_acct_data.extend_from_slice(&proof);

    // Build master, checkpoint, lane, registry, entry accounts
    let master = PoolV1PairForestMasterV1 {
        bump: master_bump,
        initialized_lane_mask: 0xFF,
        has_checkpoint: true,
        next_checkpoint_sequence: 2,
        identity: PoolIdentityV1 {
            pool: master_key.to_bytes(),
            asset_mint: asset_mint.to_bytes(),
            token_program: token_prog.to_bytes(),
            deployment_domain: DOMAIN,
            asset_id,
        },
        verifier_policy: VerifierPolicyV1 {
            registry_program: REGISTRY.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: [7; 32],
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
                | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
        },
        last_checkpoint_lane_sequences: [1; 8],
    };
    let master_bytes = encode_pool_v1_pair_forest_master_v1(&master).map_err(|e| anyhow!("{e:?}"))?;

    let ckpt = PairForestCheckpoint24 {
        master: master_key.to_bytes(),
        deployment_domain: DOMAIN,
        sequence: 1,
        global_root,
        lane_sequences: [1; 8],
    };
    let lane_state = PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id: output_lane,
        bump: lane_bump,
        tree: live_tree,
    };

    let loader = solana_program::bpf_loader_upgradeable::id();
    let (reg_key, reg_bump) = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&REGISTRY, &master_key);
    let (ent_key, ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
        &REGISTRY, &master_key, &PROFILE, &RELEASE,
    );
    let (reg_pd, reg_pd_bump) = Pubkey::find_program_address(&[REGISTRY.as_ref()], &loader);
    let (ver_pd, ver_pd_bump) = Pubkey::find_program_address(&[VERIFIER.as_ref()], &loader);
    let reg_bytes = encode_verifier_registry_v2(&VerifierRegistryV2 {
        bump: reg_bump,
        programdata_bump: reg_pd_bump,
        flags: POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE,
        pool: master_key.to_bytes(),
        authority: [0; 32],
        policy_binding: [7; 32],
        generation: 1,
        minimum_activation_delay_slots: 1,
        registry_program: REGISTRY.to_bytes(),
        loader_program: loader.to_bytes(),
        programdata_address: reg_pd.to_bytes(),
        executable_hash: [0xa5; 32],
    }).map_err(|e| anyhow!("{e:?}"))?;
    let ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
        bump: ent_bump,
        programdata_bump: ver_pd_bump,
        status: VerifierEntryStatusV1::Active,
        statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        pool: master_key.to_bytes(),
        verifier_program: VERIFIER.to_bytes(),
        profile_binding: PROFILE,
        release_binding: RELEASE,
        loader_program: loader.to_bytes(),
        programdata_address: ver_pd.to_bytes(),
        executable_hash: [0x5a; 32],
        expected_upgrade_authority: [0; 32],
        activation_slot: 0,
        retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
        policy_binding: [7; 32],
    }).map_err(|e| anyhow!("{e:?}"))?;

    // Build LiteSVM world with real signature verification
    let mut s = LiteSVM::new().with_sigverify(true);
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = limit as u64;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.warp_to_slot(150);
    s.add_program(address(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)), noop_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(address(POOL), pool_elf).map_err(|e| anyhow!("{e:?}"))?;
    s.add_program(address(VERIFIER), verifier_elf).map_err(|e| anyhow!("{e:?}"))?;

    let put = |s: &mut LiteSVM, k: Pubkey, owner: Pubkey, data: Vec<u8>| -> Result<()> {
        s.set_account(address(k), Account {
            lamports: 100_000_000_000,
            data,
            owner: address(owner),
            executable: false,
            rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))
    };
    put(&mut s, sim_payer(), Pubkey::default(), vec![])?;
    put(&mut s, master_key, POOL, master_bytes.to_vec())?;
    put(&mut s, ckpt_key, POOL, ckpt.encode().to_vec())?;
    put(&mut s, lane_key, POOL, lane_state.encode().to_vec())?;
    put(&mut s, page_key, POOL, vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES])?;
    put(&mut s, reg_key, REGISTRY, reg_bytes.to_vec())?;
    put(&mut s, ent_key, REGISTRY, ent_bytes.to_vec())?;
    put(&mut s, PROOF_KEY, Pubkey::default(), proof_acct_data)?;
    put(&mut s, VCHECK, VERIFIER, vec![0u8; 1768])?;

    let (vault_key, _) = if native {
        pool_v1_native_vault_address(&POOL, &master_key)
    } else {
        pool_v1_vault_token_account_address(&POOL, &master_key)
    };
    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);

    if native {
        s.set_account(address(vault_key), Account {
            lamports: NATIVE_RENT_MIN + 1_000 * unit + NATIVE_DONATION,
            data: vec![], owner: address(POOL), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
        s.set_account(address(PAYOUT), Account {
            lamports: NATIVE_RENT_MIN + 17 * unit,
            data: vec![], owner: address(Pubkey::default()), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
        s.set_account(address(DEST), Account {
            lamports: NATIVE_RENT_MIN + 23 * unit,
            data: vec![], owner: address(Pubkey::default()), executable: false, rent_epoch: 0,
        }).map_err(|e| anyhow!("{e:?}"))?;
    } else {
        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint_data[44] = 6;
        mint_data[45] = 1;
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, mint_data)?;
        put(&mut s, vault_key, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, auth_key, 1_000 * unit))?;
        put(&mut s, PAYOUT, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 17 * unit))?;
        put(&mut s, DEST, LEGACY_SPL_TOKEN_PROGRAM_ID, token_account_data(MINT, sim_payer(), 23 * unit))?;
        put(&mut s, auth_key, Pubkey::default(), vec![])?;
    }

    // Build ASQ24V01 Pool instruction + ASC8 carrier instruction
    let meta = |k: Pubkey, w: bool| if w { AccountMeta::new(address(k), false) } else { AccountMeta::new_readonly(address(k), false) };
    let mut accounts = vec![
        meta(master_key, false),
        meta(ckpt_key, false),
        meta(lane_key, true),
        meta(page_key, true),
        meta(marker_key, true),
        AccountMeta::new(address(sim_payer()), true),
        meta(Pubkey::default(), false),
        meta(reg_key, false),
        meta(ent_key, false),
        meta(VERIFIER, false),
        meta(PROOF_KEY, false),
    ];
    if native {
        if withdrawal {
            accounts.extend([meta(vault_key, true), meta(DEST, true)]);
        } else if fee > 0 {
            accounts.push(meta(vault_key, true));
        }
        if fee > 0 {
            accounts.push(meta(PAYOUT, true));
        }
    } else if withdrawal {
        accounts.extend([
            meta(MINT, false),
            meta(vault_key, true),
            meta(DEST, true),
            meta(auth_key, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
        ]);
        if fee > 0 {
            accounts.push(meta(PAYOUT, true));
        }
    } else if fee > 0 {
        accounts.extend([
            meta(MINT, false),
            meta(vault_key, true),
            meta(auth_key, false),
            meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
            meta(PAYOUT, true),
        ]);
    }
    accounts.push(meta(VCHECK, false));
    accounts.push(meta(solana_program::sysvar::instructions::ID, false));

    let req = PairForestTerminalRequest24 {
        verifier_profile: PROFILE,
        verifier_release: RELEASE,
        pool: POOL.to_bytes(),
        output_lane,
        checkpoint_sequence: 1,
        payment: stmt.payment,
    };
    let mut ix_data = req.encode().map_err(|_| anyhow!("req enc"))?.to_vec();
    ix_data.extend_from_slice(&[lane_bump, page_bump, marker_bump, vault_auth_bump]);
    let pool_ix = Instruction { program_id: address(POOL), accounts, data: ix_data };
    let carrier_ix = Instruction {
        program_id: address(Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM)),
        accounts: vec![AccountMeta::new_readonly(address(sim_payer()), true)],
        data: carrier_data,
    };

    let build_tx = |s: &LiteSVM, cu_lim: u32| -> Result<VersionedTransaction> {
        let config = v1::TransactionConfig::empty()
            .with_priority_fee(0)
            .with_compute_unit_limit(cu_lim)
            .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
            .with_heap_size(256 * 1024);
        let msg = VersionedMessage::V1(v1::Message::try_compile_with_config(
            &address(sim_payer()),
            &[carrier_ix.clone(), pool_ix.clone()],
            s.latest_blockhash(),
            config,
        )?);
        Ok(VersionedTransaction::try_new(msg, &[signer()])?)
    };

    let tx = build_tx(&s, limit)?;
    let tx_bytes = wincode::serialize(&tx)?.len();
    let res = s.send_transaction(tx).map_err(|e| anyhow!("{case_name} tx failed: {e:?}"))?;
    let cu = res.compute_units_consumed;

    // Verify exact 888-byte ASR24V01 return data
    let pay_bytes = stmt.payment.encode().map_err(|_| anyhow!("pay enc"))?;
    let expected_binding = terminal_result_binding_hash_24(
        sha_slices,
        &PROFILE, &RELEASE, &POOL.to_bytes(), &DOMAIN,
        output_lane, 1, live_tree.next_leaf_index, &pay_bytes,
    );
    let expected_ret = PairForestTerminalResult24 {
        binding_hash: expected_binding,
        afterstate: stmt.transition.candidate_afterstate,
    }.encode();
    ensure!(res.return_data.data == expected_ret, "{case_name}: ASR24 return data mismatch");
    let ret_sha = sha_hex(&res.return_data.data);

    // Verify exact post-settlement balances
    let v_bal = token_balance(&s, vault_key, native);
    let p_bal = token_balance(&s, PAYOUT, native);
    let d_bal = token_balance(&s, DEST, native);
    let wd_u = if withdrawal { u64::from(wd_amount) } else { 0 };
    let exp_v = (if native { NATIVE_RENT_MIN + NATIVE_DONATION } else { 0 }) + (1_000 - wd_u - u64::from(fee)) * unit;
    let exp_p = (if native { NATIVE_RENT_MIN } else { 0 }) + (17 + u64::from(fee)) * unit;
    let exp_d = (if native { NATIVE_RENT_MIN } else { 0 }) + (23 + wd_u) * unit;
    ensure!(v_bal == exp_v && p_bal == exp_p && d_bal == exp_d,
        "{case_name}: balance mismatch got ({v_bal},{p_bal},{d_bal}) expected ({exp_v},{exp_p},{exp_d})");

    // Verify updated lane state
    let lane_after = PairForestLaneState24::decode(&s.get_account(&address(lane_key)).unwrap().data)
        .map_err(|_| anyhow!("lane decode"))?;
    ensure!(lane_after.tree.root == stmt.transition.candidate_afterstate.next_root);
    ensure!(lane_after.tree.next_leaf_index == stmt.transition.candidate_afterstate.next_pair_index);

    // Verify replay rejection with unchanged protected accounts!
    let protected = [master_key, ckpt_key, lane_key, page_key, marker_key, vault_key, PAYOUT, DEST];
    let snap_before: Vec<_> = protected.iter().map(|k| s.get_account(&address(*k))).collect();
    let replay_tx = build_tx(&s, limit - 1)?;
    ensure!(s.send_transaction(replay_tx).is_err(), "{case_name}: replay unexpectedly succeeded!");
    let snap_after: Vec<_> = protected.iter().map(|k| s.get_account(&address(*k))).collect();
    ensure!(snap_before == snap_after, "{case_name}: replay mutated protected account!");

    println!("ok {case_name}: CU={cu}/{limit} (headroom={}) proof_bytes={} tx_bytes={tx_bytes} ret_bytes={} replay_unchanged=true",
        1_300_000i64 - cu as i64, proof.len(), res.return_data.data.len());

    Ok(serde_json::json!({
        "case": case_name,
        "asset": asset_label,
        "operation": op_label,
        "fee": fee,
        "proof_bytes": proof.len(),
        "signed_cu_limit": limit,
        "transaction_cu": cu,
        "headroom_below_1300000": 1_300_000i64 - cu as i64,
        "transaction_bytes": tx_bytes,
        "return_data_bytes": res.return_data.data.len(),
        "return_data_sha256": ret_sha,
        "proof_sha256": proof_sha,
        "balances": { "vault": v_bal, "payout": p_bal, "destination": d_bal },
        "replay_unchanged": true
    }))
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "release build required");
    let args: Vec<String> = std::env::args().collect();
    ensure!(args.len() >= 5, "usage: f5w24_matrix <pool.so> <verifier.so> <noop.so> <out.json> [--single-spl-withdrawal]");
    let pool_elf = fs::read(&args[1])?;
    let verifier_elf = fs::read(&args[2])?;
    let noop_elf = fs::read(&args[3])?;
    let out_path = Path::new(&args[4]);
    let single = args.get(5).map(|s| s == "--single-spl-withdrawal").unwrap_or(false);
    let cache_dir = out_path.parent().unwrap_or(Path::new(".")).join("f5w24-proof-cache");

    let cases: Vec<(bool, bool, u32, u64)> = if single {
        vec![(false, true, 37, 0x24_00_01_37)]
    } else {
        vec![
            (false, false, 0,  0x24_00_00_00),
            (false, false, 37, 0x24_00_00_37),
            (false, true,  0,  0x24_00_01_00),
            (false, true,  37, 0x24_00_01_37),
            (true,  false, 0,  0x24_01_00_00),
            (true,  false, 37, 0x24_01_00_37),
            (true,  true,  0,  0x24_01_01_00),
            (true,  true,  37, 0x24_01_01_37),
        ]
    };

    let mut results = Vec::new();
    for (native, withdrawal, fee, seed) in cases {
        results.push(run_case(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, native, withdrawal, fee, seed)?);
    }
    let out = serde_json::json!({
        "pool_elf_sha256": sha_hex(&pool_elf),
        "verifier_elf_sha256": sha_hex(&verifier_elf),
        "cases": results,
    });
    fs::write(out_path, serde_json::to_string_pretty(&out)? + "\n")?;
    Ok(())
}
'''


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    if new in s:
        return
    path.write_text(rep_once(s, old, new))


def main() -> None:
    # 1. Verifier program (programs/r1-cost-probe)
    vsrc = Path("programs/r1-cost-probe/src")
    (vsrc / "r1_pool_adapter_w24.rs").write_text(R1_POOL_ADAPTER_W24_RS)
    edit_once(
        vsrc / "pool_route.rs",
        "|| (data.len() >= 4 && data[0] == b'A' && data[1] == b'S' && data[2] == b'Q' && data[3] == b'8')",
        "|| (data.len() >= 4 && data[0] == b'A' && data[1] == b'S' && data[2] == b'Q' && (data[3] == b'8' || data[3] == b'2'))",
    )
    edit_once(
        vsrc / "lib.rs",
        '#[cfg(feature="pool-adapter")]\nmod r1_pool_adapter;',
        '#[cfg(feature="pool-adapter")]\nmod r1_pool_adapter;\n#[cfg(all(feature="pool-adapter", feature="one-tx"))]\nmod r1_pool_adapter_w24;',
    )
    edit_once(
        vsrc / "lib.rs",
        '        #[cfg(feature = "one-tx")]\n        {\n            if let Some(output) = r1_pool_adapter::process(program_id,accounts,data)? {',
        '        #[cfg(feature = "one-tx")]\n        {\n            if data.len() >= 4 && &data[..4] == b"ASQ2" {\n                let output = r1_pool_adapter_w24::process_w24(program_id, accounts, data)?;\n                set_return_data_v1(&output);\n                return Ok(());\n            }\n            if let Some(output) = r1_pool_adapter::process(program_id,accounts,data)? {',
    )

    # 2. Pool program (programs/aspis-pool)
    psrc = Path("programs/aspis-pool/src")
    (psrc / "pair_forest_w24.rs").write_text(PAIR_FOREST_W24_RS)
    edit_once(
        psrc / "pair_forest.rs",
        "fn check_delivery_carrier_bytes_v1(",
        "pub(crate) fn check_delivery_carrier_bytes_v1(",
    )
    edit_once(
        psrc / "lib.rs",
        '#[cfg(feature = "pair-forest-account-evidence")]\npub mod pair_forest;',
        '#[cfg(feature = "pair-forest-account-evidence")]\npub mod pair_forest;\n#[cfg(feature = "pair-forest-account-evidence")]\npub mod pair_forest_w24;',
    )
    edit_once(
        psrc / "processor.rs",
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"ASQ8"[..] {',
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"ASQ2"[..] {\n'
        '        #[cfg(feature = "pair-forest-account-evidence")]\n'
        '        {\n'
        '            let slot = Clock::get()?.slot;\n'
        '            let rent = Rent::get()?;\n'
        '            crate::pair_forest_w24::process_pair_forest_terminal_w24(\n'
        '                program_id,\n'
        '                accounts,\n'
        '                instruction_data,\n'
        '                slot,\n'
        '                &rent,\n'
        '            )\n'
        '        }\n'
        '        #[cfg(not(feature = "pair-forest-account-evidence"))]\n'
        '        unreachable!()\n'
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"ASQ8"[..] {',
    )

    # 3. Signed LiteSVM matrix runner (stage/proofs/emission/r1-cost-probe/src/bin/f5w24_matrix.rs)
    stage_bins = Path("stage/proofs/emission/r1-cost-probe/src/bin")
    if stage_bins.exists():
        (stage_bins / "f5w24_matrix.rs").write_text(F5W24_MATRIX_RS)
    print("Applied f5w24_pool.py cleanly.")


if __name__ == "__main__":
    main()

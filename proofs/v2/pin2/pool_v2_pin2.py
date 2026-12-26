#!/usr/bin/env python3
"""V2-PIN-2 reproducible Pool overlay for Aspis V2.

Applies on top of the V2-PIN-1 reconstructed source tree
(`prepare_v2_record.sh` + `extract/rewrite.py` + `extract/legacy.py`) and
modifies ONLY three files inside `programs/aspis-pool/src/`:
  1. `programs/aspis-pool/src/pair_forest.rs`: Aeneas-translatable form of
     `append_pair_leaf_from_program_invariant_v1` so the full V1 audit Cargo
     feature set (`v7-pair-forest-one-tx-candidate,r1-split-checkpoint`)
     extracts with zero errors under strict Aeneas (`-abort-on-error`).
  2. `programs/aspis-pool/src/pair_forest_w24.rs`:
     - Moves verifier return-data authentication (`verify_return_data_w24`,
       Stage 4) strictly BEFORE custody settlement (`settle_custody_w24`,
       Stage 5), followed by state writes (`write_terminal_state_w24`, Stage 6),
       matching V1 `pair_forest.rs:2514-2550`.
     - Routes every account write, post-CPI account read, and verifier
       return-data CPI through V1's `crate::account_write` boundaries
       (`write_account_data_v1`, `invoke_signed_copy_v1`,
       `invoke_signed_copy_two_v1`, `invoke_for_return_data_v1`,
       `transfer_lamports_v1`) and V1's `PoolCpiRuntimeV1` helpers.
     - Implements full width-24 Pool lifecycle handlers (`AS2I` initialize,
       `AS2D` deposit, `AS2C` checkpoint) building `PairForestLaneState24`,
       `PairForestCheckpoint24`, and `RP24` root-history pages from genesis
       using Poseidon2-24 and the V2 empty-root convention
       (`PAIR_EMPTY_ROOTS_24[0] = [0; 10]`), porting every V1 release check
       with explicit `file:line` citations.
  3. `programs/aspis-pool/src/processor.rs`: dispatches `AS2I`, `AS2D`, and
     `AS2C` alongside existing `AS8I`, `AS8C`, `AS8D`, `ASQ8`, and `ASQ2`.

Leaves all verifier crates (`crates/*`, `programs/r1-cost-probe/*`) untouched
so the rewritten verifier SBF v3 ELF `86bd5702...` stays byte-identical.
"""
from pathlib import Path
import sys


OLD_APPEND_V1 = """#[cfg(feature = "pair-forest-deposit-invariant-audit")]
fn append_pair_leaf_from_program_invariant_v1(
    source: &IncrementalMerkleTreeV1,
    pair_leaf: Digest,
) -> Result<(IncrementalMerkleTreeV1, AppendOneV1), ProgramError> {
    if source.next_leaf_index >= POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1ProgramError::TreeFull.into());
    }
    if pair_leaf.iter().any(|limb| limb.0 >= aspis_core::field::P) {
        return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
    }
    let leaf_index = source.next_leaf_index;
    let mut frontier = source.frontier;
    let mut carry = pair_leaf;
    let mut carry_level = 0usize;
    while carry_level < POOL_V1_PAIR_TREE_DEPTH && (leaf_index >> carry_level) & 1 == 1 {
        carry = pool_v1_tree_parent(&frontier[carry_level], &carry);
        frontier[carry_level] = POOL_V1_PAIR_EMPTY_ROOTS[carry_level];
        carry_level += 1;
    }
    let next_leaf_index = match leaf_index
        .checked_add(1) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let root = if carry_level == POOL_V1_PAIR_TREE_DEPTH {
        carry
    } else {
        frontier[carry_level] = carry;
        let mut node = POOL_V1_PAIR_EMPTY_ROOTS[carry_level];
        for level in carry_level..POOL_V1_PAIR_TREE_DEPTH {
            node = if (next_leaf_index >> level) & 1 == 0 {
                pool_v1_tree_parent(&node, &POOL_V1_PAIR_EMPTY_ROOTS[level])
            } else {
                pool_v1_tree_parent(&frontier[level], &node)
            };
        }
        node
    };
    let next = IncrementalMerkleTreeV1 {
        next_leaf_index,
        root,
        frontier,
    };
    let receipt = AppendOneV1 {
        leaf_index,
        root_sequence: next_leaf_index,
        root,
        history: root_history_location(next_leaf_index),
    };
    Ok((next, receipt))
}"""


NEW_APPEND_V1 = """#[cfg(feature = "pair-forest-deposit-invariant-audit")]
fn reconstruct_pair_root_from_level_v1(
    next_leaf_index: u64,
    frontier: &[Digest; POOL_V1_PAIR_TREE_DEPTH],
    empty: &[Digest; POOL_V1_PAIR_TREE_DEPTH + 1],
    start_level: usize,
) -> Digest {
    let mut node = empty[start_level];
    let mut level = start_level;
    while level < POOL_V1_PAIR_TREE_DEPTH {
        let left = frontier[level];
        node = if (next_leaf_index >> (level as u32)) & 1 == 0 {
            pool_v1_tree_parent(&node, &empty[level])
        } else {
            pool_v1_tree_parent(&left, &node)
        };
        level += 1;
    }
    node
}

#[cfg(feature = "pair-forest-deposit-invariant-audit")]
fn append_pair_leaf_core_v1(
    leaf_index: u64,
    source_frontier: [Digest; POOL_V1_PAIR_TREE_DEPTH],
    pair_leaf: Digest,
    empty: &[Digest; POOL_V1_PAIR_TREE_DEPTH + 1],
) -> Result<(IncrementalMerkleTreeV1, AppendOneV1), ProgramError> {
    let mut frontier = source_frontier;
    let mut carry = pair_leaf;
    let mut carry_level = 0usize;
    while carry_level < POOL_V1_PAIR_TREE_DEPTH && (leaf_index >> (carry_level as u32)) & 1 == 1 {
        let left = frontier[carry_level];
        carry = pool_v1_tree_parent(&left, &carry);
        frontier[carry_level] = empty[carry_level];
        carry_level += 1;
    }
    let next_leaf_index = match leaf_index.checked_add(1) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let root = if carry_level == POOL_V1_PAIR_TREE_DEPTH {
        carry
    } else {
        frontier[carry_level] = carry;
        reconstruct_pair_root_from_level_v1(next_leaf_index, &frontier, empty, carry_level)
    };
    let next = IncrementalMerkleTreeV1 {
        next_leaf_index,
        root,
        frontier,
    };
    let receipt = AppendOneV1 {
        leaf_index,
        root_sequence: next_leaf_index,
        root,
        history: root_history_location(next_leaf_index),
    };
    Ok((next, receipt))
}

#[cfg(feature = "pair-forest-deposit-invariant-audit")]
fn append_pair_leaf_from_program_invariant_v1(
    source: &IncrementalMerkleTreeV1,
    pair_leaf: Digest,
) -> Result<(IncrementalMerkleTreeV1, AppendOneV1), ProgramError> {
    if source.next_leaf_index >= POOL_V1_PAIR_CAPACITY {
        return Err(PoolV1ProgramError::TreeFull.into());
    }
    let mut i = 0usize;
    while i < pair_leaf.len() {
        if pair_leaf[i].0 >= aspis_core::field::P {
            return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
        }
        i += 1;
    }
    append_pair_leaf_core_v1(
        source.next_leaf_index,
        source.frontier,
        pair_leaf,
        &POOL_V1_PAIR_EMPTY_ROOTS,
    )
}"""


PAIR_FOREST_W24_PIN2_RS = r'''//! Width-24 (10-limb, 40-byte Poseidon2-24 digest) pair-forest Pool handlers (`V2-PIN-2`):
//! - `AS2I`: initialize width-24 pool master, 8 genesis lanes, and native/SPL vault
//! - `AS2D`: deposit SOL or legacy SPL tokens into a deterministic width-24 lane + `RP24` page
//! - `AS2C`: publish an immutable width-24 checkpoint over all 8 lanes (`Poseidon2-24` super-root)
//! - `ASQ2`: terminal spend verification + custody settlement + state commit
//!
//! Faithfully ports every check of the release V1 `pair_forest.rs`, `processor.rs`, `history.rs`,
//! `nullifier.rs`, and `vault.rs` paths with inline `file:line` citations, routes every account
//! write, post-CPI account read, and verifier return-data read through `crate::account_write`,
//! and verifies verifier return data (Stage 4) strictly before custody settlement (Stage 5).

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use aspis_core::field::{M31, P};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, root_history_location_24, IncrementalMerkleTree24,
    PairForestCheckpoint24, PairForestLaneState24, PairForestTerminalRequest24,
    PairForestTerminalResult24, PaymentPublic24, CHECKPOINT_ACCOUNT_24_BYTES,
    LANE_ACCOUNT_24_BYTES, LANE_COUNT_24, MAGIC_CHECKPOINT_24, PAIR_CAPACITY_24,
    ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY, ROOT_PAGE_24_CAPACITY_LOG2,
    ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION,
    TERMINAL_REQUEST_24_BYTES, TREE_DEPTH_24,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, encode_pool_v1_pair_forest_master_v1, PoolIdentityV1,
    PoolV1PairForestMasterV1, POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES,
    POOL_V1_PAIR_FOREST_ALL_LANES_MASK, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    POOL_V1_PAIR_FOREST_TERMINAL_VERSION, POOL_V1_ROOT_HISTORY_PAGE_SEED,
};
use aspis_statement::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use aspis_statement::poseidon24::{
    decode_digest24_canonical, digest24_canonical, encode_digest24_canonical, Digest24,
    EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24, PAIR_EMPTY_ROOTS_24,
    POSEIDON24_DIGEST_BYTES, POSEIDON24_RATE,
};
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    hash::hashv,
    instruction::{AccountMeta, Instruction},
    program::set_return_data,
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
};
use solana_sdk_ids::{bpf_loader, bpf_loader_upgradeable, loader_v4, system_program};

use crate::account_write::{
    invoke_for_return_data_v1, invoke_signed_copy_two_v1, transfer_lamports_v1,
    write_account_data_v1, AccountCopyV1,
};
use crate::error::PoolV1ProgramError;
use crate::history::{
    page_bytes_are_zero, require_program_account, require_program_account_owner_v1,
    require_root_page_address_with_bump, RootPageHeaderV1,
};
use crate::nullifier::{
    pack_pool_v1_pair_forest_marker_seed_v1, pool_v1_pair_forest_marker_seed_str_v1,
};
use crate::pair_forest::{
    check_delivery_carrier_bytes_v1, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    POOL_V1_PAIR_FOREST_CHECKPOINT_SEED, POOL_V1_PAIR_FOREST_LANE_SEED,
    POOL_V1_PAIR_FOREST_MASTER_SEED,
};
use crate::processor::{
    create_or_allocate_pda_copy_owner_and_account_v1, create_or_allocate_pda_copy_two_v1,
    create_or_allocate_pda_copy_v1, create_or_allocate_with_seed_copy_with_rent_v1,
    initialize_native_vault_account, initialize_vault_account, plan_fresh_program_pda,
    plan_native_vault_initialization, plan_vault_initialization,
    require_payer_and_system_program, require_token_program_account, require_unique_accounts,
    FreshPdaPreparationV1, PoolCpiRuntimeV1, VaultPreparationV1,
};
use crate::registry::{
    authenticate_verifier_selection_v1, stored_bump_address_matches, VerifierSelectionV1,
};
use crate::vault::{
    exact_native_deposit_transfer_account_infos_v1, exact_transfer_account_infos_v1,
    exact_withdrawal_transfer_account_infos_v1, is_native_sol_identity_v1,
    is_native_sol_initialization_v1, plan_legacy_deposit_transfer_from_identity_v1,
    plan_legacy_withdrawal_transfer_from_identity_v1,
    plan_native_deposit_transfer_from_identity_v1,
    plan_native_withdrawal_transfer_from_identity_v1, validate_exact_deposit_delta_v1,
    validate_exact_native_deposit_delta_v1, validate_exact_withdrawal_delta_v1,
    LegacyDepositTransferPlanV1, LegacyWithdrawalTransferPlanV1, NativeDepositTransferPlanV1,
    NativeWithdrawalTransferPlanV1, VaultBumpHintsV1, LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,
    LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT, POOL_V1_VAULT_AUTHORITY_SEED,
};

/// Domain tag of the width-24 pair-forest nullifier marker seed (B1, `nullifier.rs:42-44`).
pub const NULLIFIER_MARKER_24_SEED_DOMAIN: &[u8; 20] = b"aspis-marker-seed-24";
pub const NULLIFIER_MARKER_24_MAGIC: &[u8; 8] = b"ASNF24V1";
pub const NULLIFIER_MARKER_24_BYTES: usize = 8 + POSEIDON24_DIGEST_BYTES; // 48
/// Bump hints: `[current_page_bump, next_page_bump, vault_auth_bump, vault_bump]`.
/// Nullifier marker uses deterministic B1 `create_with_seed` and carries no bump hint.
pub const W24_BUMP_HINTS_BYTES: usize = 4;
const VERIFIER_CHECKPOINT_BYTES: usize = 1_768;

pub const POOL_V24_INITIALIZE_MAGIC: [u8; 4] = *b"AS2I";
pub const POOL_V24_DEPOSIT_MAGIC: [u8; 4] = *b"AS2D";
pub const POOL_V24_CHECKPOINT_MAGIC: [u8; 4] = *b"AS2C";
pub const POOL_V24_DEPOSIT_HEADER_BYTES: usize = 96;
pub const POOL_V24_DEPOSIT_INSTRUCTION_BYTES: usize = POOL_V24_DEPOSIT_HEADER_BYTES;
pub const POOL_V24_DEPOSIT_MAX_BYTES: usize =
    POOL_V24_DEPOSIT_HEADER_BYTES + POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES;
pub const POOL_V24_CHECKPOINT_INSTRUCTION_BYTES: usize = 8;

const W24_INIT_SPL_ACCOUNTS: usize = 14;
const W24_INIT_NATIVE_ACCOUNTS: usize = 12;
const W24_CKPT_ACCOUNTS: usize = 12;
const W24_DEP_SPL_SAME_ACCOUNTS: usize = 8;
const W24_DEP_SPL_GENESIS_ACCOUNTS: usize = 10;
const W24_DEP_SPL_ROLLOVER_ACCOUNTS: usize = 11;
const W24_DEP_NATIVE_SAME_ACCOUNTS: usize = 6;
const W24_DEP_NATIVE_GENESIS_ACCOUNTS: usize = 6;
const W24_DEP_NATIVE_ROLLOVER_ACCOUNTS: usize = 7;

const PAGE_POOL_OFFSET: usize = 8;
const PAGE_NUMBER_OFFSET: usize = 40;
const PAGE_FIRST_SEQUENCE_OFFSET: usize = 48;
const PAGE_FILLED_OFFSET: usize = 56;
const PAGE_ROOTS_OFFSET: usize = ROOT_PAGE_24_HEADER_BYTES; // 64
const PAGE_ONE_ROOT_PREFIX_24: usize = PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES; // 104
const PAGE_TWO_ROOT_PREFIX_24: usize = PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES; // 144
const DOMAIN_NOTE_24: M31 = M31(0x4153_0003);

// ============================================================================
// Aeneas-translatable Plonky3 0.6.1 width-24 Poseidon2 helpers (exact constants
// imported from `aspis_statement::poseidon24`; flat loops only, bit-identical).
// ============================================================================

#[inline]
fn sbox5_pool(x: M31) -> M31 {
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}

#[inline]
fn external_linear_24_pool(st: &mut [M31; 24]) {
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let a = st[s].0 as u64;
        let b = st[s + 1].0 as u64;
        let c = st[s + 2].0 as u64;
        let d = st[s + 3].0 as u64;
        st[s] = M31::reduce_u62(2 * a + 3 * b + c + d);
        st[s + 1] = M31::reduce_u62(a + 2 * b + 3 * c + d);
        st[s + 2] = M31::reduce_u62(a + b + 2 * c + 3 * d);
        st[s + 3] = M31::reduce_u62(3 * a + b + c + 2 * d);
        g += 1;
    }
    let mut col = 0usize;
    while col < 4 {
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        st[col] = M31::reduce_u62(st[col].0 as u64 + sum);
        st[4 + col] = M31::reduce_u62(st[4 + col].0 as u64 + sum);
        st[8 + col] = M31::reduce_u62(st[8 + col].0 as u64 + sum);
        st[12 + col] = M31::reduce_u62(st[12 + col].0 as u64 + sum);
        st[16 + col] = M31::reduce_u62(st[16 + col].0 as u64 + sum);
        st[20 + col] = M31::reduce_u62(st[20 + col].0 as u64 + sum);
        col += 1;
    }
}

#[inline]
fn internal_linear_24_pool(st: &mut [M31; 24]) {
    let mut sum = 0u64;
    let mut i = 0usize;
    while i < 24 {
        sum += st[i].0 as u64;
        i += 1;
    }
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1usize;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }
}

#[inline]
fn full_round_24_pool(st: &mut [M31; 24], rc: &[u32; 24]) {
    let mut i = 0usize;
    while i < 24 {
        st[i] = sbox5_pool(st[i].add(M31(rc[i])));
        i += 1;
    }
    external_linear_24_pool(st);
}

#[inline]
fn internal_round_24_pool(st: &mut [M31; 24], rc: u32) {
    st[0] = sbox5_pool(st[0].add(M31(rc)));
    internal_linear_24_pool(st);
}

#[inline(never)]
fn permute24_pool(st: &mut [M31; 24]) {
    external_linear_24_pool(st);
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 22 {
        internal_round_24_pool(st, INTERNAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }
}

fn digest_from_state_24(st: &[M31; 24]) -> Digest24 {
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

fn note_commitment_24_pool(
    owner_key: &Digest24,
    value: u32,
    asset_id: M31,
    salt: &Digest24,
) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[0] = owner_key[0];
    st[1] = owner_key[1];
    st[2] = owner_key[2];
    st[3] = owner_key[3];
    st[4] = owner_key[4];
    st[5] = owner_key[5];
    st[6] = owner_key[6];
    st[7] = owner_key[7];
    st[8] = owner_key[8];
    st[9] = owner_key[9];
    st[10] = salt[0];
    st[11] = salt[1];
    st[12] = salt[2];
    st[13] = salt[3];
    st[POSEIDON24_RATE] = DOMAIN_NOTE_24;
    st[POSEIDON24_RATE + 1] = M31(22u32);
    permute24_pool(&mut st);
    st[0] = st[0].add(salt[4]);
    st[1] = st[1].add(salt[5]);
    st[2] = st[2].add(salt[6]);
    st[3] = st[3].add(salt[7]);
    st[4] = st[4].add(salt[8]);
    st[5] = st[5].add(salt[9]);
    st[6] = st[6].add(M31(value));
    st[7] = st[7].add(asset_id);
    permute24_pool(&mut st);
    digest_from_state_24(&st)
}

fn merkle_node_compress_24_pool(left: &Digest24, right: &Digest24) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    permute24_pool(&mut st);
    digest_from_state_24(&st)
}

fn pair_forest_global_root_24_pool(lane_roots: &[Digest24; 8]) -> Digest24 {
    let l1_0 = merkle_node_compress_24_pool(&lane_roots[0], &lane_roots[1]);
    let l1_1 = merkle_node_compress_24_pool(&lane_roots[2], &lane_roots[3]);
    let l1_2 = merkle_node_compress_24_pool(&lane_roots[4], &lane_roots[5]);
    let l1_3 = merkle_node_compress_24_pool(&lane_roots[6], &lane_roots[7]);
    let l2_0 = merkle_node_compress_24_pool(&l1_0, &l1_1);
    let l2_1 = merkle_node_compress_24_pool(&l1_2, &l1_3);
    merkle_node_compress_24_pool(&l2_0, &l2_1)
}

fn append_one_24_pool(
    tree: &IncrementalMerkleTree24,
    leaf: Digest24,
) -> Result<IncrementalMerkleTree24, ProgramError> {
    if tree.next_leaf_index >= PAIR_CAPACITY_24 || !digest24_canonical(&leaf) {
        return Err(PoolV1ProgramError::TreeFull.into());
    }
    let index = tree.next_leaf_index;
    let mut frontier = tree.frontier;
    let mut current = leaf;
    let mut carry_set = false;
    let mut level = 0usize;
    while level < TREE_DEPTH_24 {
        if ((index >> (level as u32)) & 1) == 0 {
            if !carry_set {
                frontier[level] = current;
                carry_set = true;
            }
            current = merkle_node_compress_24_pool(&current, &PAIR_EMPTY_ROOTS_24[level]);
        } else {
            if !carry_set {
                frontier[level] = PAIR_EMPTY_ROOTS_24[level];
            }
            let left = tree.frontier[level];
            current = merkle_node_compress_24_pool(&left, &current);
        }
        level += 1;
    }
    Ok(IncrementalMerkleTree24 {
        next_leaf_index: index + 1,
        root: current,
        frontier,
    })
}

/// Aeneas-translatable checkpoint encoder (byte-identical to `PairForestCheckpoint24::encode`).
fn encode_checkpoint_24(ckpt: &PairForestCheckpoint24) -> [u8; CHECKPOINT_ACCOUNT_24_BYTES] {
    let mut out = [0u8; CHECKPOINT_ACCOUNT_24_BYTES];
    out[0..8].copy_from_slice(MAGIC_CHECKPOINT_24);
    out[8..40].copy_from_slice(&ckpt.master);
    out[40..72].copy_from_slice(&ckpt.deployment_domain);
    out[72..80].copy_from_slice(&ckpt.sequence.to_le_bytes());
    out[80..120].copy_from_slice(&encode_digest24_canonical(&ckpt.global_root));
    out[120..128].copy_from_slice(&ckpt.lane_sequences[0].to_le_bytes());
    out[128..136].copy_from_slice(&ckpt.lane_sequences[1].to_le_bytes());
    out[136..144].copy_from_slice(&ckpt.lane_sequences[2].to_le_bytes());
    out[144..152].copy_from_slice(&ckpt.lane_sequences[3].to_le_bytes());
    out[152..160].copy_from_slice(&ckpt.lane_sequences[4].to_le_bytes());
    out[160..168].copy_from_slice(&ckpt.lane_sequences[5].to_le_bytes());
    out[168..176].copy_from_slice(&ckpt.lane_sequences[6].to_le_bytes());
    out[176..184].copy_from_slice(&ckpt.lane_sequences[7].to_le_bytes());
    out[184] = ckpt.bump;
    out
}

/// B1 marker seed: 7-bit packing of the first 28 bytes of
/// `SHA-256("aspis-marker-seed-24" || master || canonical 40-byte nullifier)`.
/// Release reference: `nullifier.rs:122-133`.
pub fn pool_v1_pair_forest_marker_seed_24(
    master: &Pubkey,
    canonical_nullifier_encoding: &[u8; POSEIDON24_DIGEST_BYTES],
) -> [u8; 32] {
    let digest = hashv(&[
        NULLIFIER_MARKER_24_SEED_DOMAIN,
        master.as_ref(),
        canonical_nullifier_encoding,
    ])
    .to_bytes();
    pack_pool_v1_pair_forest_marker_seed_v1(&digest)
}

/// Canonical width-24 pair-forest nullifier-marker address (B1 `create_with_seed`).
///
/// `address = Pubkey::create_with_seed(master, seed, program_id)` with
/// `seed = pool_v1_pair_forest_marker_seed_24(master, nullifier)`. There is no
/// bump and no off-curve search; each `(program_id, master, nullifier)` maps to
/// exactly one marker address.
/// Release reference: `nullifier.rs:137-166`.
pub fn pool_v1_pair_forest_nullifier_marker_24_address(
    program_id: &Pubkey,
    master: &Pubkey,
    nullifier_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
) -> Result<(Pubkey, [u8; 32]), ProgramError> {
    decode_digest24_canonical(nullifier_bytes)
        .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAccount)?;
    let seed = pool_v1_pair_forest_marker_seed_24(master, nullifier_bytes);
    let address = Pubkey::create_with_seed(
        master,
        pool_v1_pair_forest_marker_seed_str_v1(&seed)?,
        program_id,
    )
    .map_err(|_| PoolV1ProgramError::InvalidNullifierMarkerAddress)?;
    Ok((address, seed))
}

/// Supported Solana executable loader check for selected verifier programs.
/// Release reference: `pair_forest_dispatch.rs:64-68`.
fn supported_verifier_loader_24(owner: &Pubkey) -> bool {
    *owner == bpf_loader::id()
        || *owner == bpf_loader_upgradeable::id()
        || *owner == loader_v4::id()
}

#[inline(always)]
fn binding_24(
    profile: &[u8; 32],
    release: &[u8; 32],
    pool: &[u8; 32],
    domain: &[u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    live_sequence: u64,
    payment_bytes: &[u8],
) -> [u8; 32] {
    hashv(&[
        b"ASPIS:V2:F5W24:ASR24-BINDING",
        profile,
        release,
        pool,
        domain,
        &[output_lane],
        &checkpoint_sequence.to_le_bytes(),
        &live_sequence.to_le_bytes(),
        payment_bytes,
    ])
    .to_bytes()
}

#[inline(always)]
fn is_withdrawal_24(payment: &PaymentPublic24) -> bool {
    match *payment {
        PaymentPublic24::Withdrawal(_) => true,
        PaymentPublic24::PrivateTransfer(_) => false,
    }
}

/// Release reference: `pair_forest.rs:1538-1540`.
#[inline(always)]
fn write_range_fits_24(data_len: usize, start: usize, end: usize, bytes_len: usize) -> bool {
    start <= end && end - start == bytes_len && end <= data_len
}

/// Release reference: `pair_forest.rs:1547-1552`.
#[inline(always)]
fn account_data_len_24(account: &AccountInfo<'_>) -> Result<usize, ProgramError> {
    match account.try_borrow_data() {
        Ok(data) => Ok(data.len()),
        Err(err) => Err(err),
    }
}

/// Release reference: `pair_forest.rs:1558-1563`.
#[inline(always)]
fn created_or_account_data_len_24(
    created_data_len: Option<usize>,
    account: &AccountInfo<'_>,
) -> Result<usize, ProgramError> {
    match created_data_len {
        Some(len) => Ok(len),
        None => account_data_len_24(account),
    }
}

/// Release reference: `pair_forest.rs:3823-3828`.
#[inline(always)]
fn init_payer_owner_24(payer: &AccountInfo<'_>, payer_owner_after_creation: Option<Pubkey>) -> Pubkey {
    match payer_owner_after_creation {
        Some(owner) => owner,
        None => *payer.owner,
    }
}

/// Release reference: `pair_forest.rs:458-476`.
fn require_program_owned_zeroed_24(
    account: &AccountInfo<'_>,
    program_id: &Pubkey,
    exact_bytes: usize,
    rent: &Rent,
) -> ProgramResult {
    require_program_account(account, program_id, true)?;
    if account.is_signer {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    let data = match account.try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    if data.len() != exact_bytes
        || !page_bytes_are_zero(&data)
        || !rent.is_exempt(account.lamports(), exact_bytes)
    {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:483-499`.
fn require_program_owned_zeroed_copy_24(
    account: &AccountInfo<'_>,
    copy: &AccountCopyV1,
    program_id: &Pubkey,
    exact_bytes: usize,
    rent: &Rent,
) -> ProgramResult {
    require_program_account_owner_v1(account, &copy.copied_owner, program_id, true)?;
    if account.is_signer {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    let data = &copy.copied_data;
    if data.len() != exact_bytes
        || !page_bytes_are_zero(data)
        || !rent.is_exempt(copy.copied_lamports, exact_bytes)
    {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:419-428`.
fn require_exact_account_count(accounts: &[AccountInfo<'_>], expected: usize) -> ProgramResult {
    if accounts.len() != expected {
        return Err(if accounts.len() < expected {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:1877-1889`.
fn spend_layout_custody_count_w24(withdrawal: bool, has_fee: bool, is_native: bool) -> usize {
    if is_native {
        if withdrawal && has_fee {
            3
        } else if withdrawal || has_fee {
            2
        } else {
            0
        }
    } else {
        (if withdrawal { 5 } else if has_fee { 4 } else { 0 }) + usize::from(has_fee)
    }
}

/// Release reference: `pair_forest.rs:1004-1017`.
fn account_is_zeroed_program_page_24(
    account: &AccountInfo<'_>,
    program_id: &Pubkey,
) -> Result<bool, ProgramError> {
    if *account.owner != *program_id || account.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {
        return Ok(false);
    }
    let data = match account.try_borrow_data() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok(page_bytes_are_zero(&data))
}

/// Release reference: `history.rs:149-219, 279-291`.
#[inline(never)]
fn validate_root_page_24_bytes(
    data: &[u8],
    expected_lane: &Pubkey,
    expected_page_number: u64,
    current_sequence: u64,
    expected_current_root: &Digest24,
) -> Result<RootPageHeaderV1, ProgramError> {
    if data.len() != ROOT_PAGE_24_ACCOUNT_BYTES
        || data[..4] != ROOT_PAGE_24_MAGIC[..]
        || data[4] != ROOT_PAGE_24_VERSION
        || data[5] != ROOT_PAGE_24_CAPACITY_LOG2
        || data[6] != ROOT_PAGE_24_DIGEST_VER
        || data[7] != 0
        || data[58..64] != [0u8; 6][..]
    {
        return Err(PoolV1ProgramError::InvalidAccountType.into());
    }
    let pool = Pubkey::new_from_array(
        data[PAGE_POOL_OFFSET..PAGE_NUMBER_OFFSET]
            .try_into()
            .unwrap(),
    );
    let page_number = u64::from_le_bytes(
        data[PAGE_NUMBER_OFFSET..PAGE_FIRST_SEQUENCE_OFFSET]
            .try_into()
            .unwrap(),
    );
    let first_sequence = u64::from_le_bytes(
        data[PAGE_FIRST_SEQUENCE_OFFSET..PAGE_FILLED_OFFSET]
            .try_into()
            .unwrap(),
    );
    let filled = u16::from_le_bytes(data[PAGE_FILLED_OFFSET..58].try_into().unwrap());
    let expected_first = page_number
        .checked_mul(ROOT_PAGE_24_CAPACITY as u64)
        .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
    let loc = root_history_location_24(current_sequence);
    if pool != *expected_lane
        || page_number != expected_page_number
        || first_sequence != expected_first
        || usize::from(filled) > ROOT_PAGE_24_CAPACITY
        || loc.page_number != page_number
        || filled != loc.slot + 1
    {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    let cur_start = PAGE_ROOTS_OFFSET + usize::from(loc.slot) * POSEIDON24_DIGEST_BYTES;
    let retained = decode_digest24_canonical(
        data[cur_start..cur_start + POSEIDON24_DIGEST_BYTES]
            .try_into()
            .unwrap(),
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if retained != *expected_current_root {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    let unused_start = PAGE_ROOTS_OFFSET + usize::from(filled) * POSEIDON24_DIGEST_BYTES;
    if !page_bytes_are_zero(&data[unused_start..]) {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(RootPageHeaderV1 {
        pool,
        page_number,
        first_sequence,
        filled,
    })
}

/// Release reference: `pair_forest.rs:1019-1065`.
#[inline(never)]
fn validate_lane_current_page_24(
    program_id: &Pubkey,
    lane_acct: &AccountInfo<'_>,
    page_acct: &AccountInfo<'_>,
    lane: &PairForestLaneState24,
    writable: bool,
    bump_hint: u8,
) -> Result<RootPageHeaderV1, ProgramError> {
    let loc = root_history_location_24(lane.tree.next_leaf_index);
    require_program_account(page_acct, program_id, writable)?;
    if page_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    require_root_page_address_with_bump(
        program_id,
        lane_acct.key,
        loc.page_number,
        bump_hint,
        page_acct,
    )?;
    let data = match page_acct.try_borrow_data() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    validate_root_page_24_bytes(
        &data,
        lane_acct.key,
        loc.page_number,
        lane.tree.next_leaf_index,
        &lane.tree.root,
    )
}

/// Release reference: `history.rs:332-409`, `pair_forest.rs:2996-3036`.
fn write_root_page_header_24(
    dst: &mut [u8],
    lane_key: &Pubkey,
    page_number: u64,
    first_sequence: u64,
    filled: u16,
) {
    dst[..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);
    dst[4] = ROOT_PAGE_24_VERSION;
    dst[5] = ROOT_PAGE_24_CAPACITY_LOG2;
    dst[6] = ROOT_PAGE_24_DIGEST_VER;
    dst[7] = 0;
    dst[PAGE_POOL_OFFSET..PAGE_NUMBER_OFFSET].copy_from_slice(&lane_key.to_bytes());
    dst[PAGE_NUMBER_OFFSET..PAGE_FIRST_SEQUENCE_OFFSET].copy_from_slice(&page_number.to_le_bytes());
    dst[PAGE_FIRST_SEQUENCE_OFFSET..PAGE_FILLED_OFFSET].copy_from_slice(&first_sequence.to_le_bytes());
    dst[PAGE_FILLED_OFFSET..58].copy_from_slice(&filled.to_le_bytes());
    dst[58..64].copy_from_slice(&[0u8; 6]);
}

#[derive(Clone, Copy)]
enum RootPageWrite24 {
    TwoRootPrefix([u8; PAGE_TWO_ROOT_PREFIX_24]),
    AppendOne {
        root_start: usize,
        root_bytes: [u8; POSEIDON24_DIGEST_BYTES],
        next_filled: [u8; 2],
    },
    OneRootPrefix([u8; PAGE_ONE_ROOT_PREFIX_24]),
}

fn root_page_write_fits_24(write: &RootPageWrite24, page_data_len: usize) -> bool {
    if page_data_len != ROOT_PAGE_24_ACCOUNT_BYTES {
        return false;
    }
    match write {
        RootPageWrite24::TwoRootPrefix(prefix) => {
            write_range_fits_24(page_data_len, 0, PAGE_TWO_ROOT_PREFIX_24, prefix.len())
        }
        RootPageWrite24::AppendOne {
            root_start,
            root_bytes,
            next_filled,
        } => {
            write_range_fits_24(
                page_data_len,
                *root_start,
                *root_start + POSEIDON24_DIGEST_BYTES,
                root_bytes.len(),
            ) && write_range_fits_24(page_data_len, PAGE_FILLED_OFFSET, 58, next_filled.len())
        }
        RootPageWrite24::OneRootPrefix(prefix) => {
            write_range_fits_24(page_data_len, 0, PAGE_ONE_ROOT_PREFIX_24, prefix.len())
        }
    }
}

fn write_root_page_24(page: &AccountInfo<'_>, write: &RootPageWrite24) -> ProgramResult {
    match write {
        RootPageWrite24::TwoRootPrefix(prefix) => {
            write_account_data_v1(page, 0, PAGE_TWO_ROOT_PREFIX_24, prefix)
        }
        RootPageWrite24::AppendOne {
            root_start,
            root_bytes,
            next_filled,
        } => {
            match write_account_data_v1(
                page,
                *root_start,
                *root_start + POSEIDON24_DIGEST_BYTES,
                root_bytes,
            ) {
                Ok(()) => {}
                Err(err) => return Err(err),
            }
            write_account_data_v1(page, PAGE_FILLED_OFFSET, 58, next_filled)
        }
        RootPageWrite24::OneRootPrefix(prefix) => {
            write_account_data_v1(page, 0, PAGE_ONE_ROOT_PREFIX_24, prefix)
        }
    }
}

// ============================================================================
// Terminal Spend Handler: ASQ2 (Stage 4 return-data auth BEFORE Stage 5 custody)
// ============================================================================

#[derive(Clone, Copy)]
enum SpendPageMode24 {
    Genesis,
    SamePage(RootPageHeaderV1),
    Rollover { next_index: usize, page_number: u64 },
}

#[derive(Clone, Copy)]
struct SpendLayout24 {
    page: SpendPageMode24,
    marker_index: usize,
    payer_index: usize,
    system_index: usize,
    registry_start: usize,
    verifier_index: usize,
    proof_index: usize,
    token_start: usize,
    vcheck_index: usize,
    sysvar_index: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MarkerPrep24 {
    CreateOrAllocateSystemOwned,
    PopulateProgramOwnedZeroed,
}

enum CustodyPlan24 {
    Spl(Box<LegacyWithdrawalTransferPlanV1>),
    Native(NativeWithdrawalTransferPlanV1),
}

/// Release reference: `pair_forest.rs:1891-2014`.
#[inline(never)]
fn plan_spend_layout_w24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    lane: &PairForestLaneState24,
    withdrawal: bool,
    has_fee: bool,
    is_native: bool,
    current_page_bump: u8,
    next_page_bump: u8,
) -> Result<SpendLayout24, ProgramError> {
    if lane.tree.next_leaf_index >= PAIR_CAPACITY_24 {
        return Err(PoolV1ProgramError::TreeFull.into());
    }
    if accounts.len() <= 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let lane_acct = &accounts[2];
    let current = &accounts[3];
    let current_loc = root_history_location_24(lane.tree.next_leaf_index);
    let next_loc = root_history_location_24(lane.tree.next_leaf_index + 1);
    let (page, cursor) = if lane.tree.next_leaf_index == 0
        && account_is_zeroed_program_page_24(current, program_id)?
    {
        require_root_page_address_with_bump(
            program_id,
            lane_acct.key,
            0,
            current_page_bump,
            current,
        )?;
        require_program_account(current, program_id, true)?;
        if current.is_signer {
            return Err(ProgramError::InvalidAccountData);
        }
        (SpendPageMode24::Genesis, 4)
    } else if current_loc.page_number == next_loc.page_number {
        let header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current,
            lane,
            true,
            current_page_bump,
        )?;
        (SpendPageMode24::SamePage(header), 4)
    } else {
        let header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current,
            lane,
            false,
            current_page_bump,
        )?;
        if usize::from(header.filled) != ROOT_PAGE_24_CAPACITY {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let next_index = 4;
        if accounts.len() <= next_index {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        let next = &accounts[next_index];
        require_root_page_address_with_bump(
            program_id,
            lane_acct.key,
            next_loc.page_number,
            next_page_bump,
            next,
        )?;
        if !account_is_zeroed_program_page_24(next, program_id)?
            || !next.is_writable
            || next.is_signer
            || next.executable
        {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        (
            SpendPageMode24::Rollover {
                next_index,
                page_number: next_loc.page_number,
            },
            5,
        )
    };
    if cursor == 4 && next_page_bump != 0 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let marker_index: usize = cursor;
    let payer_index = cursor + 1;
    let system_index = cursor + 2;
    let registry_start = cursor + 3;
    let verifier_index = cursor + 5;
    let proof_index = cursor + 6;
    let token_start: usize = cursor + 7;
    let custody_count = spend_layout_custody_count_w24(withdrawal, has_fee, is_native);
    let vcheck_index = token_start
        .checked_add(custody_count)
        .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
    let sysvar_index = vcheck_index + 1;
    let expected = sysvar_index + 1;
    require_exact_account_count(accounts, expected)?;
    require_unique_accounts(accounts)?;
    Ok(SpendLayout24 {
        page,
        marker_index,
        payer_index,
        system_index,
        registry_start,
        verifier_index,
        proof_index,
        token_start,
        vcheck_index,
        sysvar_index,
    })
}

/// Release reference: `pair_forest.rs:2051-2075`.
#[inline(never)]
fn check_inputs_identity_w24(
    master_key: &Pubkey,
    ckpt_key: &Pubkey,
    master: &PoolV1PairForestMasterV1,
    ckpt: &PairForestCheckpoint24,
    lane: &PairForestLaneState24,
    req: &PairForestTerminalRequest24,
    expected_lane_id: u8,
) -> ProgramResult {
    let pool = req.payment.pool();
    let deployment = req.payment.deployment_domain();
    let anchor_sequence = req.payment.anchor_sequence();
    let anchor_root = req.payment.anchor_root();
    let asset_id = req.payment.asset_id();
    let bad_withdrawal_dest = match req.payment {
        PaymentPublic24::Withdrawal(p) => p.destination_token_account == [0u8; 32],
        PaymentPublic24::PrivateTransfer(_) => false,
    };
    if pool != master_key.to_bytes()
        || master.identity.pool != pool
        || deployment != master.identity.deployment_domain
        || asset_id != master.identity.asset_id
        || ckpt_key.to_bytes() == [0u8; 32]
        || ckpt.master != pool
        || ckpt.deployment_domain != deployment
        || ckpt.sequence != anchor_sequence
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.global_root != anchor_root
        || lane.master != pool
        || lane.lane_id != expected_lane_id
        || master.initialized_lane_mask & (1u8 << u32::from(expected_lane_id)) == 0
        || bad_withdrawal_dest
    {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:514-640, 2016-2077`.
#[inline(never)]
fn decode_and_validate_inputs_w24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    req: &PairForestTerminalRequest24,
) -> Result<(Box<PoolV1PairForestMasterV1>, Box<PairForestLaneState24>), ProgramError> {
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if req.pool != program_id.to_bytes() {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }
    let expected_lane_id = pair_forest_output_lane_24(&req.payment.nullifier())
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    if req.output_lane != expected_lane_id {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }

    let master_acct = &accounts[0];
    let ckpt_acct = &accounts[1];
    let lane_acct = &accounts[2];

    require_program_account(master_acct, program_id, false)?;
    if master_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let master = Box::new({
        let data = match master_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        decode_pool_v1_pair_forest_master_v1(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &[master.bump],
        ],
        program_id,
        master_acct.key,
    ) || master.identity.pool != master_acct.key.to_bytes()
    {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    require_program_account(ckpt_acct, program_id, false)?;
    if ckpt_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let ckpt = Box::new({
        let data = match ckpt_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        PairForestCheckpoint24::decode(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    let seq_bytes = ckpt.sequence.to_le_bytes();
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
            master_acct.key.as_ref(),
            &seq_bytes,
            &[ckpt.bump],
        ],
        program_id,
        ckpt_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    require_program_account(lane_acct, program_id, true)?;
    if lane_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane = Box::new({
        let data = match lane_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        PairForestLaneState24::decode(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_acct.key.as_ref(),
            &[expected_lane_id],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    check_inputs_identity_w24(
        master_acct.key,
        ckpt_acct.key,
        &master,
        &ckpt,
        &lane,
        req,
        expected_lane_id,
    )?;
    Ok((master, lane))
}

/// Release reference: `nullifier.rs:231-258`.
fn classify_marker_24(
    program_id: &Pubkey,
    marker: &AccountInfo<'_>,
) -> Result<MarkerPrep24, ProgramError> {
    if marker.executable || marker.is_signer || !marker.is_writable {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    if *marker.owner == *program_id {
        let data = match marker.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if data.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        if page_bytes_are_zero(&data) {
            Ok(MarkerPrep24::PopulateProgramOwnedZeroed)
        } else {
            let mut nf = [0u8; POSEIDON24_DIGEST_BYTES];
            nf.copy_from_slice(&data[8..48]);
            if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && decode_digest24_canonical(&nf).is_ok()
            {
                Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
            } else {
                Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
            }
        }
    } else if *marker.owner == system_program::id() && marker.data_is_empty() {
        Ok(MarkerPrep24::CreateOrAllocateSystemOwned)
    } else {
        Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
    }
}

/// Post-CPI marker classification on the value copy returned by `invoke_signed_copy_v1`
/// (matching V1 `nullifier.rs:331-354`).
fn classify_marker_copy_24(
    program_id: &Pubkey,
    marker_acct: &AccountInfo<'_>,
    marker_copy: &AccountCopyV1,
) -> Result<MarkerPrep24, ProgramError> {
    if marker_acct.executable || marker_acct.is_signer || !marker_acct.is_writable {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    if marker_copy.copied_owner == *program_id {
        let data = &marker_copy.copied_data;
        if data.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        if page_bytes_are_zero(data) {
            Ok(MarkerPrep24::PopulateProgramOwnedZeroed)
        } else {
            let mut nf = [0u8; POSEIDON24_DIGEST_BYTES];
            nf.copy_from_slice(&data[8..48]);
            if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
                && decode_digest24_canonical(&nf).is_ok()
            {
                Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
            } else {
                Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
            }
        }
    } else if marker_copy.copied_owner == system_program::id() && marker_copy.copied_data.is_empty()
    {
        Ok(MarkerPrep24::CreateOrAllocateSystemOwned)
    } else {
        Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
    }
}

/// Prepare the deterministic B1 `create_with_seed` nullifier marker account.
/// Release reference: `nullifier.rs:137-166, 289-319`, `processor.rs:850-919, 1202-1247`, `pair_forest.rs:2839-2849`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn prepare_marker_account_24<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    master_acct: &AccountInfo<'info>,
    master_asset_mint: &[u8; 32],
    master_bump: u8,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    payer: &AccountInfo<'info>,
    marker: &AccountInfo<'info>,
    system_program_acct: &AccountInfo<'info>,
    rent: &Rent,
) -> Result<Option<usize>, ProgramError> {
    let (expected_address, seed) =
        pool_v1_pair_forest_nullifier_marker_24_address(program_id, master_acct.key, nf_bytes)?;
    if *marker.key != expected_address || *marker.key == *master_acct.key {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
    }
    let prep = classify_marker_24(program_id, marker)?;
    if prep == MarkerPrep24::CreateOrAllocateSystemOwned {
        let mb = [master_bump];
        let master_signer_seeds: &[&[u8]] = &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            master_asset_mint,
            &mb,
        ];
        let marker_copy = create_or_allocate_with_seed_copy_with_rent_v1(
            runtime,
            payer,
            marker,
            master_acct,
            pool_v1_pair_forest_marker_seed_str_v1(&seed)?,
            system_program_acct,
            NULLIFIER_MARKER_24_BYTES,
            program_id,
            master_signer_seeds,
            rent,
        )?;
        if classify_marker_copy_24(program_id, marker, &marker_copy)?
            != MarkerPrep24::PopulateProgramOwnedZeroed
            || !rent.is_exempt(marker_copy.copied_lamports, NULLIFIER_MARKER_24_BYTES)
        {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        return Ok(Some(marker_copy.copied_data.len()));
    }
    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok(None)
}

/// Release reference: `pair_forest.rs:3049-3052`.
fn fee_account_indices_w24(token_start: usize, withdrawal: bool) -> [usize; 5] {
    let shift = usize::from(withdrawal);
    [
        token_start,
        token_start + 1,
        token_start + 4 + shift,
        token_start + 2 + shift,
        token_start + 3 + shift,
    ]
}

/// Release reference: `pair_forest.rs:3055-3176, 3214-3280`, `vault.rs:505-725, 997-1061`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn plan_custody_transfers_w24<'info>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    master_acct: &AccountInfo<'info>,
    master: &PoolV1PairForestMasterV1,
    req: &PairForestTerminalRequest24,
    token_start: usize,
    vault_hints: VaultBumpHintsV1,
    is_native: bool,
    rent: &Rent,
) -> Result<(Option<CustodyPlan24>, Option<CustodyPlan24>), ProgramError> {
    let withdrawal = is_withdrawal_24(&req.payment);
    let fee_amount = req.payment.fee_amount();
    let has_fee = fee_amount > 0;
    let mut native_vault_remaining: Option<u64> = None;
    let mut spl_vault_remaining: Option<u64> = None;

    let wd_plan = match req.payment {
        PaymentPublic24::Withdrawal(w) => {
            if is_native {
                let plan = plan_native_withdrawal_transfer_from_identity_v1(
                    program_id,
                    master_acct.key,
                    &master.identity,
                    &accounts[token_start],
                    &accounts[token_start + 1],
                    &Pubkey::new_from_array(w.destination_token_account),
                    w.amount,
                    Some(vault_hints),
                    rent,
                )?;
                native_vault_remaining = Some(plan.vault_after);
                Some(CustodyPlan24::Native(plan))
            } else {
                let slice = &accounts[token_start..token_start + 5];
                require_token_program_account(&slice[4])?;
                let plan = plan_legacy_withdrawal_transfer_from_identity_v1(
                    program_id,
                    master_acct.key,
                    &master.identity,
                    slice,
                    &Pubkey::new_from_array(w.destination_token_account),
                    w.amount,
                    Some(vault_hints),
                )?;
                spl_vault_remaining = Some(plan.vault_after);
                Some(CustodyPlan24::Spl(Box::new(plan)))
            }
        }
        PaymentPublic24::PrivateTransfer(_) => None,
    };

    let fee_plan = if has_fee {
        let payout_key = Pubkey::new_from_array(req.payment.fee_payout_token_account());
        if is_native {
            let payout_idx = token_start + if withdrawal { 2 } else { 1 };
            let mut plan = plan_native_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                &accounts[token_start],
                &accounts[payout_idx],
                &payout_key,
                fee_amount,
                Some(vault_hints),
                rent,
            )?;
            if let Some(rem) = native_vault_remaining {
                let rent_min = rent.minimum_balance(0).max(1);
                let after = rem
                    .checked_sub(plan.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
                if after < rent_min {
                    return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
                }
                plan.vault_before = rem;
                plan.vault_after = after;
            }
            Some(CustodyPlan24::Native(plan))
        } else {
            let i = fee_account_indices_w24(token_start, withdrawal);
            let slice = [
                accounts[i[0]].clone(),
                accounts[i[1]].clone(),
                accounts[i[2]].clone(),
                accounts[i[3]].clone(),
                accounts[i[4]].clone(),
            ];
            require_token_program_account(&slice[4])?;
            let mut plan = plan_legacy_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                &slice,
                &payout_key,
                fee_amount,
                Some(vault_hints),
            )?;
            if let Some(rem) = spl_vault_remaining {
                let after = rem
                    .checked_sub(plan.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
                plan.vault_before = rem;
                plan.vault_after = after;
            }
            Some(CustodyPlan24::Spl(Box::new(plan)))
        }
    } else {
        None
    };

    Ok((wd_plan, fee_plan))
}

/// Release reference: `pair_forest.rs:3283-3321`, `vault.rs:751-781`.
/// Uses `invoke_signed_copy_two_v1` so post-CPI vault and destination token account data come
/// back by value across the opaque CPI read boundary (matching V1 `pair_forest.rs:3305-3315`).
#[inline(never)]
fn settle_spl_plan_w24<'info>(
    master_acct: &AccountInfo<'info>,
    token_accounts: &[AccountInfo<'info>],
    plan: &LegacyWithdrawalTransferPlanV1,
) -> ProgramResult {
    let infos = match exact_withdrawal_transfer_account_infos_v1(token_accounts) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let bump = [plan.authority_bump];
    let seeds: &[&[u8]] = &[POOL_V1_VAULT_AUTHORITY_SEED, master_acct.key.as_ref(), &bump];
    // `infos` order from `exact_withdrawal_transfer_account_infos_v1`:
    // `[vault(0), mint(1), dest(2), authority(3), token_program(4)]`.
    let (vault_after, dest_after) =
        invoke_signed_copy_two_v1(&plan.instruction, &infos, &[seeds], 0, 2)?;
    validate_exact_withdrawal_delta_v1(
        token_accounts,
        plan,
        &vault_after.copied_data,
        &dest_after.copied_data,
    )
}

#[inline(never)]
fn settle_custody_w24<'info>(
    accounts: &[AccountInfo<'info>],
    master_acct: &AccountInfo<'info>,
    token_start: usize,
    withdrawal: bool,
    wd_plan: Option<CustodyPlan24>,
    fee_plan: Option<CustodyPlan24>,
) -> ProgramResult {
    if let Some(plan) = wd_plan {
        match plan {
            CustodyPlan24::Spl(spl) => {
                settle_spl_plan_w24(master_acct, &accounts[token_start..token_start + 5], &spl)?;
            }
            CustodyPlan24::Native(nat) => {
                transfer_lamports_v1(&accounts[token_start], &accounts[token_start + 1], nat.amount)?;
            }
        }
    }
    if let Some(plan) = fee_plan {
        match plan {
            CustodyPlan24::Spl(spl) => {
                let i = fee_account_indices_w24(token_start, withdrawal);
                let slice = [
                    accounts[i[0]].clone(),
                    accounts[i[1]].clone(),
                    accounts[i[2]].clone(),
                    accounts[i[3]].clone(),
                    accounts[i[4]].clone(),
                ];
                settle_spl_plan_w24(master_acct, &slice, &spl)?;
            }
            CustodyPlan24::Native(nat) => {
                let payout_idx = token_start + if withdrawal { 2 } else { 1 };
                transfer_lamports_v1(&accounts[token_start], &accounts[payout_idx], nat.amount)?;
            }
        }
    }
    Ok(())
}

/// Stage 4: authenticate verifier return data and construct the next lane image
/// BEFORE custody settlement (`pair_forest.rs:2258-2300, 2882-2913`).
#[inline(never)]
fn verify_return_data_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    lane: &PairForestLaneState24,
    ret_bytes: &[u8],
) -> Result<(Box<[u8; LANE_ACCOUNT_24_BYTES]>, Digest24, u64), ProgramError> {
    let result = Box::new(
        PairForestTerminalResult24::decode(ret_bytes)
            .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData)?,
    );
    let pay_bytes = req
        .payment
        .encode()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let live_seq = lane.tree.next_leaf_index;
    let expected_binding = binding_24(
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
        || live_seq.checked_add(1) != Some(result.afterstate.next_pair_index)
    {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }
    let lane_after = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id: req.output_lane,
        bump: lane.bump,
        tree: IncrementalMerkleTree24 {
            next_leaf_index: result.afterstate.next_pair_index,
            root: result.afterstate.next_root,
            frontier: result.afterstate.next_frontier,
        },
    });
    let lane_bytes = Box::new(lane_after.encode());
    Ok((
        lane_bytes,
        result.afterstate.next_root,
        result.afterstate.next_pair_index,
    ))
}

fn terminal_page_write_24(
    page_mode: SpendPageMode24,
    lane_key: &Pubkey,
    old_root: &Digest24,
    next_root: &Digest24,
    next_pair_index: u64,
) -> Result<(usize, RootPageWrite24, PoolV1ProgramError), ProgramError> {
    let next_root_bytes = encode_digest24_canonical(next_root);
    match page_mode {
        SpendPageMode24::Genesis => {
            let mut prefix = [0u8; PAGE_TWO_ROOT_PREFIX_24];
            write_root_page_header_24(&mut prefix, lane_key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(old_root);
            prefix[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            prefix[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES..PAGE_TWO_ROOT_PREFIX_24]
                .copy_from_slice(&next_root_bytes);
            Ok((
                3usize,
                RootPageWrite24::TwoRootPrefix(prefix),
                PoolV1ProgramError::InvalidAccountType,
            ))
        }
        SpendPageMode24::SamePage(header) => {
            if usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let root_start =
                PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            Ok((
                3usize,
                RootPageWrite24::AppendOne {
                    root_start,
                    root_bytes: next_root_bytes,
                    next_filled: (header.filled + 1).to_le_bytes(),
                },
                PoolV1ProgramError::InvalidAccountType,
            ))
        }
        SpendPageMode24::Rollover {
            next_index,
            page_number,
        } => {
            let mut prefix = [0u8; PAGE_ONE_ROOT_PREFIX_24];
            write_root_page_header_24(&mut prefix, lane_key, page_number, next_pair_index, 1);
            prefix[PAGE_ROOTS_OFFSET..PAGE_ONE_ROOT_PREFIX_24].copy_from_slice(&next_root_bytes);
            Ok((
                next_index,
                RootPageWrite24::OneRootPrefix(prefix),
                PoolV1ProgramError::InvalidFreshAccount,
            ))
        }
    }
}

/// Stage 6: write updated lane, root-history page, and nullifier marker through
/// `write_account_data_v1` with pre-write length checks (`pair_forest.rs:2935-3036`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn write_terminal_state_w24(
    accounts: &[AccountInfo<'_>],
    lane_old_root: &Digest24,
    lane_bytes: &[u8; LANE_ACCOUNT_24_BYTES],
    next_root: &Digest24,
    next_pair_index: u64,
    page_mode: SpendPageMode24,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    marker_index: usize,
    created_marker_len: Option<usize>,
) -> ProgramResult {
    let lane_acct = &accounts[2];
    let (page_idx, page_write, page_err) =
        terminal_page_write_24(page_mode, lane_acct.key, lane_old_root, next_root, next_pair_index)?;
    let page_acct = &accounts[page_idx];
    let marker_acct = &accounts[marker_index];

    let lane_data_len = match account_data_len_24(lane_acct) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };
    let page_data_len = match account_data_len_24(page_acct) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };
    let marker_data_len = match created_or_account_data_len_24(created_marker_len, marker_acct) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };

    if lane_data_len != LANE_ACCOUNT_24_BYTES
        || !write_range_fits_24(lane_data_len, 0, LANE_ACCOUNT_24_BYTES, lane_bytes.len())
    {
        return Err(PoolV1ProgramError::InvalidAccountType.into());
    }
    if !root_page_write_fits_24(&page_write, page_data_len) {
        return Err(page_err.into());
    }
    if marker_data_len != NULLIFIER_MARKER_24_BYTES
        || !write_range_fits_24(
            marker_data_len,
            0,
            NULLIFIER_MARKER_24_BYTES,
            NULLIFIER_MARKER_24_BYTES,
        )
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }

    match write_account_data_v1(lane_acct, 0, LANE_ACCOUNT_24_BYTES, lane_bytes) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_root_page_24(page_acct, &page_write) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let mut mimg = [0u8; NULLIFIER_MARKER_24_BYTES];
    mimg[0..8].copy_from_slice(NULLIFIER_MARKER_24_MAGIC);
    mimg[8..48].copy_from_slice(nf_bytes);
    write_account_data_v1(marker_acct, 0, NULLIFIER_MARKER_24_BYTES, &mimg)
}

/// Validate fee bound and canonical zero-fee unused vault bump hints (`pair_forest.rs:2602`).
/// Factored out of `process_pair_forest_terminal_w24` so Aeneas symbolic execution sees a single
/// continuation path instead of splitting the remainder of `ASQ2` across three boolean branches.
#[inline(always)]
fn validate_terminal_fee_and_hints_w24(
    withdrawal: bool,
    fee_amount: u32,
    vault_auth_bump: u8,
    vault_bump: u8,
) -> Result<bool, ProgramError> {
    if fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(ProgramError::InvalidInstructionData);
    }
    let has_fee = fee_amount > 0;
    // Canonical encoding: a zero-fee private transfer carries no custody bump hints (`pair_forest.rs:2602`).
    if !withdrawal && !has_fee && (vault_auth_bump != 0 || vault_bump != 0) {
        return Err(ProgramError::InvalidInstructionData);
    }
    Ok(has_fee)
}

/// Validate the delivery-carrier sysvar account and `ASC8` carrier bytes (`pair_forest.rs:2788`).
#[inline(always)]
fn validate_delivery_carrier_w24(
    program_id: &Pubkey,
    sysvar_acct: &AccountInfo<'_>,
    withdrawal: bool,
    delivery_digest: &[u8; 32],
) -> ProgramResult {
    if *sysvar_acct.key != solana_sdk_ids::sysvar::instructions::ID
        || sysvar_acct.is_writable
        || sysvar_acct.is_signer
    {
        return Err(PoolV1ProgramError::InvalidInstructionsSysvar.into());
    }
    let sys_data = match sysvar_acct.try_borrow_data() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    check_delivery_carrier_bytes_v1(
        &sys_data,
        &program_id.to_bytes(),
        withdrawal,
        delivery_digest,
    )
}

/// Authenticate verifier selection, loader, policy owner, proof account, and vcheck account
/// (`pair_forest_dispatch.rs:64-75, 221-244`).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn validate_verifier_and_proof_accounts_w24(
    master_acct: &AccountInfo<'_>,
    master: &PoolV1PairForestMasterV1,
    registry_slice: &[AccountInfo<'_>],
    verifier_acct: &AccountInfo<'_>,
    proof_acct: &AccountInfo<'_>,
    vcheck_acct: &AccountInfo<'_>,
    req: &PairForestTerminalRequest24,
    current_slot: u64,
) -> ProgramResult {
    let auth = authenticate_verifier_selection_v1(
        master_acct.key,
        &master.verifier_policy,
        registry_slice,
        VerifierSelectionV1 {
            verifier_program: verifier_acct.key.to_bytes(),
            profile_binding: req.verifier_profile,
            release_binding: req.verifier_release,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        },
        current_slot,
    )?;
    if !verifier_acct.executable
        || verifier_acct.is_signer
        || verifier_acct.is_writable
        || !supported_verifier_loader_24(verifier_acct.owner)
        || !auth.matches_verifier_owner(verifier_acct.owner)
    {
        return Err(PoolV1ProgramError::InvalidVerifierProgramAccount.into());
    }
    if !auth.matches(
        master_acct.key.to_bytes(),
        verifier_acct.key.to_bytes(),
        req.verifier_profile,
        req.verifier_release,
        POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    ) {
        return Err(PoolV1ProgramError::VerifierSelectionMismatch.into());
    }
    if proof_acct.is_signer || proof_acct.is_writable || proof_acct.executable {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }
    if *vcheck_acct.owner != *verifier_acct.key
        || vcheck_acct.is_writable
        || vcheck_acct.is_signer
        || vcheck_acct.executable
        || vcheck_acct.data_len() != VERIFIER_CHECKPOINT_BYTES
    {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }
    Ok(())
}

/// Top-level `ASQ2` handler (`pair_forest.rs:2501-2551, 2597-2605, 2740-3045`, `pair_forest_dispatch.rs:64-75, 221-244`).
#[inline(never)]
pub(crate) fn process_pair_forest_terminal_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    current_slot: u64,
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    if instruction_data.len() != TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let req_bytes = &instruction_data[..TERMINAL_REQUEST_24_BYTES];
    let hints = &instruction_data[TERMINAL_REQUEST_24_BYTES..];
    let (current_page_bump, next_page_bump, vault_auth_bump, vault_bump) =
        (hints[0], hints[1], hints[2], hints[3]);

    let req = Box::new(
        PairForestTerminalRequest24::decode(req_bytes)
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );

    // Stage 1: decode & authenticate master, checkpoint, lane, and identity bindings
    let (master, lane) = decode_and_validate_inputs_w24(program_id, accounts, &req)?;

    let withdrawal = is_withdrawal_24(&req.payment);
    let fee_amount = req.payment.fee_amount();
    let has_fee =
        validate_terminal_fee_and_hints_w24(withdrawal, fee_amount, vault_auth_bump, vault_bump)?;
    let is_native = is_native_sol_identity_v1(&master.identity);

    // Stage 2: page layout, exact account count, global uniqueness, payer/system, carrier, custody plan, marker prep
    let layout = plan_spend_layout_w24(
        program_id,
        accounts,
        &lane,
        withdrawal,
        has_fee,
        is_native,
        current_page_bump,
        next_page_bump,
    )?;

    let master_acct = &accounts[0];
    let ckpt_acct = &accounts[1];
    let lane_acct = &accounts[2];
    let marker_acct = &accounts[layout.marker_index];
    let payer_acct = &accounts[layout.payer_index];
    let system_acct = &accounts[layout.system_index];
    let registry_acct = &accounts[layout.registry_start];
    let entry_acct = &accounts[layout.registry_start + 1];
    let verifier_acct = &accounts[layout.verifier_index];
    let proof_acct = &accounts[layout.proof_index];
    let vcheck_acct = &accounts[layout.vcheck_index];
    let sysvar_acct = &accounts[layout.sysvar_index];

    require_payer_and_system_program(payer_acct, system_acct)?;

    // Delivery carrier (`ASC8`) before any CPI/writes (`pair_forest.rs:2788`)
    validate_delivery_carrier_w24(
        program_id,
        sysvar_acct,
        withdrawal,
        &req.payment.delivery_digest(),
    )?;

    // Plan custody transfers BEFORE CPI (`pair_forest.rs:2806-2831`)
    let vault_hints = VaultBumpHintsV1 {
        vault_authority: vault_auth_bump,
        vault_token_account: vault_bump,
    };
    let (wd_plan, fee_plan) = plan_custody_transfers_w24(
        program_id,
        accounts,
        master_acct,
        &master,
        &req,
        layout.token_start,
        vault_hints,
        is_native,
        rent,
    )?;

    // Reserve/prepare deterministic B1 `create_with_seed` nullifier marker (`nullifier.rs:137-166, 289-319`, `pair_forest.rs:2839-2849`)
    let nf_bytes = encode_digest24_canonical(&req.payment.nullifier());
    let created_marker_len = prepare_marker_account_24(
        runtime,
        program_id,
        master_acct,
        &master.identity.asset_mint,
        master.bump,
        &nf_bytes,
        payer_acct,
        marker_acct,
        system_acct,
        rent,
    )?;

    // Stage 3: authenticate verifier selection, loader & policy owner (`pair_forest_dispatch.rs:64-75, 221-244`), invoke verifier CPI
    validate_verifier_and_proof_accounts_w24(
        master_acct,
        &master,
        &accounts[layout.registry_start..layout.registry_start + 2],
        verifier_acct,
        proof_acct,
        vcheck_acct,
        &req,
        current_slot,
    )?;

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
    let (ret_prog, ret_bytes) = invoke_for_return_data_v1(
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
    )?
    .ok_or(PoolV1ProgramError::InvalidVerifierReturnData)?;
    if ret_prog != *verifier_acct.key {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }

    // Stage 4 (V2-PIN-2): authenticate verifier return data & prepare afterstate BEFORE custody settlement
    let (lane_bytes, next_root, next_pair_index) =
        verify_return_data_w24(&req, master_acct.key, &lane, &ret_bytes)?;

    // Stage 5: settle custody transfers + post-CPI exact SPL delta checks via `invoke_signed_copy_two_v1`
    settle_custody_w24(
        accounts,
        master_acct,
        layout.token_start,
        withdrawal,
        wd_plan,
        fee_plan,
    )?;

    // Stage 6: commit updated lane, root-history page, and nullifier marker via `write_account_data_v1`
    write_terminal_state_w24(
        accounts,
        &lane.tree.root,
        &lane_bytes,
        &next_root,
        next_pair_index,
        layout.page,
        &nf_bytes,
        layout.marker_index,
        created_marker_len,
    )?;

    set_return_data(&ret_bytes);
    Ok(())
}

// ============================================================================
// Width-24 Lifecycle Codecs: AS2I (initialize), AS2D (deposit), AS2C (checkpoint)
// ============================================================================

/// Encode a width-24 initialize instruction (184 bytes, magic `AS2I`, digest version 24).
pub fn encode_pair_forest_initialize_w24_instruction(
    initialization: &crate::state::PoolInitializationV1,
) -> Result<
    [u8; crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_BYTES],
    crate::instruction::PoolInstructionFormatErrorV1,
> {
    let mut out = crate::instruction::encode_initialize_instruction_v1(initialization)?;
    out[..4].copy_from_slice(&POOL_V24_INITIALIZE_MAGIC);
    out[5] = LANE_COUNT_24 as u8;
    out[6] = ROOT_PAGE_24_DIGEST_VER;
    out[7] = 0;
    Ok(out)
}

/// Decode `AS2I` initialize instruction (`pair_forest.rs:279-304`).
pub fn decode_pair_forest_initialize_w24_instruction(
    bytes: &[u8],
) -> Result<crate::state::PoolInitializationV1, ProgramError> {
    if bytes.len() != crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_BYTES
        || bytes[..4] != POOL_V24_INITIALIZE_MAGIC[..]
        || bytes[4] != crate::instruction::POOL_V1_INSTRUCTION_VERSION
        || bytes[5] != LANE_COUNT_24 as u8
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut legacy = [0u8; crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_BYTES];
    legacy.copy_from_slice(bytes);
    legacy[..4].copy_from_slice(&crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_MAGIC);
    legacy[5..8].fill(0);
    match crate::instruction::decode_initialize_instruction_v1(&legacy) {
        Ok(v) => Ok(v),
        Err(err) => Err(err.into()),
    }
}

/// Encode a width-24 deposit instruction with optional opaque encrypted-note payload
/// (`0..=POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES`, parity with V1 `deposit_transport.rs`).
pub fn encode_pair_forest_deposit_w24_instruction_with_payload(
    owner_key: &Digest24,
    salt: &Digest24,
    amount: u32,
    encrypted_note_payload: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    if encrypted_note_payload.len() > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if !digest24_canonical(owner_key) || !digest24_canonical(salt) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payload_len = encrypted_note_payload.len() as u16;
    let mut out = vec![0u8; POOL_V24_DEPOSIT_HEADER_BYTES + encrypted_note_payload.len()];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_MAGIC);
    out[4] = crate::instruction::POOL_V1_INSTRUCTION_VERSION;
    out[5] = 0;
    out[6] = ROOT_PAGE_24_DIGEST_VER;
    out[7] = 0;
    out[8..48].copy_from_slice(&encode_digest24_canonical(owner_key));
    out[48..88].copy_from_slice(&encode_digest24_canonical(salt));
    out[88..92].copy_from_slice(&amount.to_le_bytes());
    out[92..94].copy_from_slice(&payload_len.to_le_bytes());
    out[94..96].copy_from_slice(&[0u8; 2]);
    if !encrypted_note_payload.is_empty() {
        out[POOL_V24_DEPOSIT_HEADER_BYTES..].copy_from_slice(encrypted_note_payload);
    }
    Ok(out)
}

/// Encode a width-24 deposit instruction with empty encrypted-note payload (96 bytes, magic `AS2D`).
pub fn encode_pair_forest_deposit_w24_instruction(
    owner_key: &Digest24,
    salt: &Digest24,
    amount: u32,
) -> Result<[u8; POOL_V24_DEPOSIT_HEADER_BYTES], ProgramError> {
    let encoded =
        encode_pair_forest_deposit_w24_instruction_with_payload(owner_key, salt, amount, &[])?;
    let mut out = [0u8; POOL_V24_DEPOSIT_HEADER_BYTES];
    out.copy_from_slice(&encoded);
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestDepositW24Request {
    pub owner_key: Digest24,
    pub salt: Digest24,
    pub amount: u32,
    pub encrypted_note_payload_len: u16,
}

/// Decode `AS2D` deposit instruction with optional opaque encrypted-note payload
/// (`pair_forest.rs:335-339`, `deposit_transport.rs:107-167`).
pub fn decode_pair_forest_deposit_w24_instruction(
    bytes: &[u8],
) -> Result<PairForestDepositW24Request, ProgramError> {
    if bytes.len() < POOL_V24_DEPOSIT_HEADER_BYTES
        || bytes[0..4] != POOL_V24_DEPOSIT_MAGIC[..]
        || bytes[4] != crate::instruction::POOL_V1_INSTRUCTION_VERSION
        || bytes[5] != 0
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
        || bytes[94] != 0
        || bytes[95] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let declared_payload_len_u16 = u16::from_le_bytes([bytes[92], bytes[93]]);
    let declared_payload_len = usize::from(declared_payload_len_u16);
    if declared_payload_len > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if bytes.len() != POOL_V24_DEPOSIT_HEADER_BYTES + declared_payload_len
        || bytes.len() > POOL_V24_DEPOSIT_MAX_BYTES
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owner_key = decode_digest24_canonical(bytes[8..48].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let salt = decode_digest24_canonical(bytes[48..88].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u32::from_le_bytes(bytes[88..92].try_into().unwrap());
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    Ok(PairForestDepositW24Request {
        owner_key,
        salt,
        amount,
        encrypted_note_payload_len: declared_payload_len_u16,
    })
}

/// Encode `AS2C` checkpoint instruction (8 bytes).
pub fn encode_pair_forest_checkpoint_w24_instruction() -> [u8; POOL_V24_CHECKPOINT_INSTRUCTION_BYTES]
{
    [
        POOL_V24_CHECKPOINT_MAGIC[0],
        POOL_V24_CHECKPOINT_MAGIC[1],
        POOL_V24_CHECKPOINT_MAGIC[2],
        POOL_V24_CHECKPOINT_MAGIC[3],
        crate::instruction::POOL_V1_INSTRUCTION_VERSION,
        LANE_COUNT_24 as u8,
        ROOT_PAGE_24_DIGEST_VER,
        0,
    ]
}

/// Decode `AS2C` checkpoint instruction (`pair_forest.rs:319-329`).
pub fn decode_pair_forest_checkpoint_w24_instruction(bytes: &[u8]) -> ProgramResult {
    if bytes != encode_pair_forest_checkpoint_w24_instruction() {
        return Err(ProgramError::InvalidInstructionData);
    }
    Ok(())
}

// ============================================================================
// Width-24 Initialize Handler: AS2I (`pair_forest.rs:3524-4329`)
// ============================================================================

/// Release reference: `pair_forest.rs:430-456`.
#[inline(never)]
fn require_forest_mint_account_w24(
    initialization: &crate::state::PoolInitializationV1,
    mint: &AccountInfo<'_>,
) -> ProgramResult {
    if mint.key.to_bytes() != initialization.asset_mint
        || initialization.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
        || *mint.owner != LEGACY_SPL_TOKEN_PROGRAM_ID
        || mint.executable
        || mint.is_signer
        || mint.is_writable
        || mint.data_len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES
    {
        return Err(PoolV1ProgramError::InvalidMint.into());
    }
    let data = match mint.try_borrow_data() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let parsed = crate::vault::parse_legacy_mint_v1(&data)?;
    crate::vault::value_to_base_units_v1(aspis_statement::VALUE_LIMIT - 1, parsed.decimals)?;
    Ok(())
}

struct InitPlan24 {
    expected_master: Pubkey,
    master_bump: u8,
    master_prep: FreshPdaPreparationV1,
    vault_prep: VaultPreparationV1,
    lane_preps: [FreshPdaPreparationV1; 8],
    lane_bumps: [u8; 8],
}

struct InitCreated24 {
    created: [Option<AccountCopyV1>; 9],
}

/// Release reference: `pair_forest.rs:3891-3905`.
fn plan_init_lane_24(
    program_id: &Pubkey,
    expected_master: &Pubkey,
    lane_account: &AccountInfo<'_>,
    lane: u8,
) -> Result<(FreshPdaPreparationV1, u8), ProgramError> {
    let (expected_lane, bump) = pool_v1_pair_forest_lane_address(program_id, expected_master, lane)?;
    let prep = plan_fresh_program_pda(lane_account, program_id, &expected_lane, LANE_ACCOUNT_24_BYTES)?;
    Ok((prep, bump))
}

/// Release reference: `pair_forest.rs:3614-3672, 3831-3888`.
#[inline(never)]
fn plan_initialize_accounts_24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    asset_mint_key: &Pubkey,
    is_native: bool,
    vault_idx: usize,
    rent: &Rent,
) -> Result<InitPlan24, ProgramError> {
    let (expected_master, master_bump) =
        pool_v1_pair_forest_master_address(program_id, asset_mint_key);
    let master_prep = plan_fresh_program_pda(
        &accounts[0],
        program_id,
        &expected_master,
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    )?;
    let vault_prep = if is_native {
        plan_native_vault_initialization(program_id, &expected_master, &accounts[vault_idx], rent)?
    } else {
        plan_vault_initialization(program_id, &expected_master, asset_mint_key, &accounts[vault_idx])?
    };
    let (lp0, lb0) = match plan_init_lane_24(program_id, &expected_master, &accounts[1], 0) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp1, lb1) = match plan_init_lane_24(program_id, &expected_master, &accounts[2], 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp2, lb2) = match plan_init_lane_24(program_id, &expected_master, &accounts[3], 2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp3, lb3) = match plan_init_lane_24(program_id, &expected_master, &accounts[4], 3) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp4, lb4) = match plan_init_lane_24(program_id, &expected_master, &accounts[5], 4) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp5, lb5) = match plan_init_lane_24(program_id, &expected_master, &accounts[6], 5) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp6, lb6) = match plan_init_lane_24(program_id, &expected_master, &accounts[7], 6) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (lp7, lb7) = match plan_init_lane_24(program_id, &expected_master, &accounts[8], 7) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok(InitPlan24 {
        expected_master,
        master_bump,
        master_prep,
        vault_prep,
        lane_preps: [lp0, lp1, lp2, lp3, lp4, lp5, lp6, lp7],
        lane_bumps: [lb0, lb1, lb2, lb3, lb4, lb5, lb6, lb7],
    })
}

#[inline(never)]
fn genesis_lane_image_box_24(
    expected_master: &Pubkey,
    lane_id: u8,
    bump: u8,
) -> Box<[u8; LANE_ACCOUNT_24_BYTES]> {
    let lane = Box::new(PairForestLaneState24 {
        master: expected_master.to_bytes(),
        lane_id,
        bump,
        tree: IncrementalMerkleTree24::empty(),
    });
    Box::new(lane.encode())
}

/// Release reference: `pair_forest.rs:3908-3946`.
#[inline(never)]
fn genesis_lane_images_24(
    expected_master: &Pubkey,
    lane_bumps: &[u8; 8],
) -> Vec<Box<[u8; LANE_ACCOUNT_24_BYTES]>> {
    let mut out = Vec::with_capacity(8);
    out.push(genesis_lane_image_box_24(expected_master, 0, lane_bumps[0]));
    out.push(genesis_lane_image_box_24(expected_master, 1, lane_bumps[1]));
    out.push(genesis_lane_image_box_24(expected_master, 2, lane_bumps[2]));
    out.push(genesis_lane_image_box_24(expected_master, 3, lane_bumps[3]));
    out.push(genesis_lane_image_box_24(expected_master, 4, lane_bumps[4]));
    out.push(genesis_lane_image_box_24(expected_master, 5, lane_bumps[5]));
    out.push(genesis_lane_image_box_24(expected_master, 6, lane_bumps[6]));
    out.push(genesis_lane_image_box_24(expected_master, 7, lane_bumps[7]));
    out
}

/// Release reference: `pair_forest.rs:3769-3802`.
#[allow(clippy::too_many_arguments)]
fn create_init_lane_if_needed_24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    plan: &InitPlan24,
    lane: usize,
    payer_idx: usize,
    sys_idx: usize,
    payer_owner_after: Option<Pubkey>,
    runtime: &mut R,
) -> Result<(Option<Pubkey>, Option<AccountCopyV1>), ProgramError> {
    if plan.lane_preps[lane] == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
        let lid = [lane as u8];
        let lb = [plan.lane_bumps[lane]];
        let seeds: &[&[u8]] = &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            plan.expected_master.as_ref(),
            &lid,
            &lb,
        ];
        let payer = &accounts[payer_idx];
        let (payer_owner, copy) = create_or_allocate_pda_copy_owner_and_account_v1(
            runtime,
            payer,
            &init_payer_owner_24(payer, payer_owner_after),
            &accounts[1 + lane],
            &accounts[sys_idx],
            LANE_ACCOUNT_24_BYTES,
            program_id,
            seeds,
        )?;
        return Ok((Some(payer_owner), Some(copy)));
    }
    Ok((payer_owner_after, None))
}

/// Release reference: `pair_forest.rs:3674-3767, 3951-4050`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn create_initialize_accounts_24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    plan: &InitPlan24,
    asset_mint_key: &Pubkey,
    is_native: bool,
    vault_idx: usize,
    payer_idx: usize,
    sys_idx: usize,
    rent: &Rent,
    runtime: &mut R,
) -> Result<InitCreated24, ProgramError> {
    let payer = &accounts[payer_idx];
    let sys_acct = &accounts[sys_idx];
    let (po0, mc) = if plan.master_prep == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
        let asset_bytes = asset_mint_key.to_bytes();
        let mb = [plan.master_bump];
        let seeds: &[&[u8]] = &[POOL_V1_PAIR_FOREST_MASTER_SEED, &asset_bytes, &mb];
        let (po, copy) = create_or_allocate_pda_copy_owner_and_account_v1(
            runtime,
            payer,
            &init_payer_owner_24(payer, None),
            &accounts[0],
            sys_acct,
            POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
            program_id,
            seeds,
        )?;
        (Some(po), Some(copy))
    } else {
        (None, None)
    };
    let (po1, lc0) = match create_init_lane_if_needed_24(program_id, accounts, plan, 0, payer_idx, sys_idx, po0, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po2, lc1) = match create_init_lane_if_needed_24(program_id, accounts, plan, 1, payer_idx, sys_idx, po1, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po3, lc2) = match create_init_lane_if_needed_24(program_id, accounts, plan, 2, payer_idx, sys_idx, po2, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po4, lc3) = match create_init_lane_if_needed_24(program_id, accounts, plan, 3, payer_idx, sys_idx, po3, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po5, lc4) = match create_init_lane_if_needed_24(program_id, accounts, plan, 4, payer_idx, sys_idx, po4, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po6, lc5) = match create_init_lane_if_needed_24(program_id, accounts, plan, 5, payer_idx, sys_idx, po5, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po7, lc6) = match create_init_lane_if_needed_24(program_id, accounts, plan, 6, payer_idx, sys_idx, po6, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (po8, lc7) = match create_init_lane_if_needed_24(program_id, accounts, plan, 7, payer_idx, sys_idx, po7, runtime) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let final_payer_owner = init_payer_owner_24(payer, po8);
    if is_native {
        match initialize_native_vault_account(
            runtime,
            program_id,
            &plan.expected_master,
            &accounts[vault_idx],
            payer,
            &final_payer_owner,
            sys_acct,
            plan.vault_prep,
            rent,
        ) {
            Ok(()) => {}
            Err(err) => return Err(err),
        }
    } else {
        match initialize_vault_account(
            runtime,
            program_id,
            &plan.expected_master,
            &accounts[9],
            &accounts[vault_idx],
            &accounts[11],
            payer,
            &final_payer_owner,
            sys_acct,
            plan.vault_prep,
        ) {
            Ok(()) => {}
            Err(err) => return Err(err),
        }
    }
    Ok(InitCreated24 {
        created: [mc, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7],
    })
}

fn require_init_account_zeroed_24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    created: &InitCreated24,
    idx: usize,
    exact_bytes: usize,
    rent: &Rent,
) -> ProgramResult {
    let account = &accounts[idx];
    match &created.created[idx] {
        Some(copy) => require_program_owned_zeroed_copy_24(account, copy, program_id, exact_bytes, rent),
        None => require_program_owned_zeroed_24(account, program_id, exact_bytes, rent),
    }
}

/// Release reference: `pair_forest.rs:4120-4189`.
#[inline(never)]
fn require_initialize_accounts_zeroed_24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    created: &InitCreated24,
    rent: &Rent,
) -> ProgramResult {
    require_init_account_zeroed_24(
        program_id,
        accounts,
        created,
        0,
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        rent,
    )?;
    require_init_account_zeroed_24(program_id, accounts, created, 1, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 2, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 3, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 4, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 5, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 6, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 7, LANE_ACCOUNT_24_BYTES, rent)?;
    require_init_account_zeroed_24(program_id, accounts, created, 8, LANE_ACCOUNT_24_BYTES, rent)?;
    Ok(())
}

fn init_data_len_24(
    accounts: &[AccountInfo<'_>],
    created: &InitCreated24,
    idx: usize,
) -> Result<usize, ProgramError> {
    match &created.created[idx] {
        Some(copy) => Ok(copy.copied_data.len()),
        None => account_data_len_24(&accounts[idx]),
    }
}

/// Release reference: `pair_forest.rs:4295-4329`.
fn init_writes_fit_24(
    accounts: &[AccountInfo<'_>],
    created: &InitCreated24,
    master_image: &[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
    lane_images: &[Box<[u8; LANE_ACCOUNT_24_BYTES]>],
) -> Result<bool, ProgramError> {
    if !write_range_fits_24(
        init_data_len_24(accounts, created, 0)?,
        0,
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        master_image.len(),
    ) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 1)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[0].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 2)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[1].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 3)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[2].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 4)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[3].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 5)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[4].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 6)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[5].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 7)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[6].len()) {
        return Ok(false);
    }
    if !write_range_fits_24(init_data_len_24(accounts, created, 8)?, 0, LANE_ACCOUNT_24_BYTES, lane_images[7].len()) {
        return Ok(false);
    }
    Ok(true)
}

/// Release reference: `pair_forest.rs:4196-4289`.
#[inline(never)]
fn write_initialize_accounts_24(
    accounts: &[AccountInfo<'_>],
    created: &InitCreated24,
    master_image: &[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
    lane_images: &[Box<[u8; LANE_ACCOUNT_24_BYTES]>],
) -> ProgramResult {
    match init_writes_fit_24(accounts, created, master_image, lane_images) {
        Ok(true) => {}
        Ok(false) => return Err(PoolV1ProgramError::InvalidFreshAccount.into()),
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[0], 0, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, master_image) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[1], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[0]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[2], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[1]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[3], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[2]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[4], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[3]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[5], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[4]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[6], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[5]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    match write_account_data_v1(&accounts[7], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[6]) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    write_account_data_v1(&accounts[8], 0, LANE_ACCOUNT_24_BYTES, &*lane_images[7])
}

#[inline(always)]
fn is_native_init_24(init: &crate::state::PoolInitializationV1) -> bool {
    is_native_sol_initialization_v1(&init.asset_mint, &init.token_program)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn finalize_initialize_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    init: &crate::state::PoolInitializationV1,
    asset_mint_key: &Pubkey,
    is_native: bool,
    vault_idx: usize,
    payer_idx: usize,
    sys_idx: usize,
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let plan = match plan_initialize_accounts_24(
        program_id,
        accounts,
        asset_mint_key,
        is_native,
        vault_idx,
        rent,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };

    // Freeze master and all 8 genesis lane images before any CPI (`pair_forest.rs:3557, 3595`)
    let master_state = PoolV1PairForestMasterV1 {
        bump: plan.master_bump,
        initialized_lane_mask: POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
        has_checkpoint: false,
        next_checkpoint_sequence: 0,
        identity: PoolIdentityV1 {
            pool: plan.expected_master.to_bytes(),
            asset_mint: init.asset_mint,
            token_program: init.token_program,
            deployment_domain: init.deployment_domain,
            asset_id: init.asset_id,
        },
        verifier_policy: init.verifier_policy,
        last_checkpoint_lane_sequences: [0u64; 8],
    };
    let master_image = Box::new(
        encode_pool_v1_pair_forest_master_v1(&master_state)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?,
    );
    let lane_images = genesis_lane_images_24(&plan.expected_master, &plan.lane_bumps);

    let created = match create_initialize_accounts_24(
        program_id,
        accounts,
        &plan,
        asset_mint_key,
        is_native,
        vault_idx,
        payer_idx,
        sys_idx,
        rent,
        runtime,
    ) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    match require_initialize_accounts_zeroed_24(program_id, accounts, &created, rent) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    write_initialize_accounts_24(accounts, &created, &master_image, &lane_images)
}

/// Release reference: `pair_forest.rs:3524-3612` (`AS8I`).
///
/// Accounts (SPL, 14): `[master, lane_0..7, mint, vault_token, token_program, payer, system_program]`.
/// Accounts (Native, 12): `[master, lane_0..7, native_vault, payer, system_program]`.
#[inline(never)]
pub(crate) fn process_pair_forest_initialize_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let init = Box::new(decode_pair_forest_initialize_w24_instruction(instruction_data)?);
    if is_native_init_24(&init) {
        require_exact_account_count(accounts, W24_INIT_NATIVE_ACCOUNTS)?;
        require_unique_accounts(accounts)?;
        require_payer_and_system_program(&accounts[10], &accounts[11])?;
        let native_mint = NATIVE_SOL_ASSET_MINT;
        finalize_initialize_w24(
            program_id,
            accounts,
            &init,
            &native_mint,
            true,
            9,
            10,
            11,
            rent,
            runtime,
        )
    } else {
        require_exact_account_count(accounts, W24_INIT_SPL_ACCOUNTS)?;
        require_unique_accounts(accounts)?;
        require_payer_and_system_program(&accounts[12], &accounts[13])?;
        require_token_program_account(&accounts[11])?;
        require_forest_mint_account_w24(&init, &accounts[9])?;
        let mint_key = *accounts[9].key;
        finalize_initialize_w24(
            program_id,
            accounts,
            &init,
            &mint_key,
            false,
            10,
            12,
            13,
            rent,
            runtime,
        )
    }
}

// ============================================================================
// Width-24 Deposit Handler: AS2D (`pair_forest.rs:1208-1854`)
// ============================================================================

#[derive(Clone, Copy)]
enum DepositPageMode24 {
    FreshGenesis {
        prep: FreshPdaPreparationV1,
        bump: u8,
    },
    SamePage {
        header: RootPageHeaderV1,
    },
    FreshRollover {
        prep: FreshPdaPreparationV1,
        next_page_number: u64,
        bump: u8,
    },
}

enum DepositTransferPlan24 {
    Spl(Box<LegacyDepositTransferPlanV1>),
    Native(NativeDepositTransferPlanV1),
}

struct DepositInputs24 {
    amount: u32,
    master: Box<PoolV1PairForestMasterV1>,
    lane: Box<PairForestLaneState24>,
    next_seq: u64,
    next_root: Digest24,
    next_lane_image: Box<[u8; LANE_ACCOUNT_24_BYTES]>,
}

/// Helper to compute deposit append in its own SBF stack frame (`pair_forest.rs:1126-1158`).
#[inline(never)]
fn compute_deposit_append_w24(
    master_key: &Pubkey,
    lane: &PairForestLaneState24,
    owner_key: &Digest24,
    amount: u32,
    asset_id: aspis_core::field::M31,
    salt: &Digest24,
) -> Result<(u8, u64, Digest24, Box<[u8; LANE_ACCOUNT_24_BYTES]>), ProgramError> {
    let commitment = note_commitment_24_pool(owner_key, amount, asset_id, salt);
    let lane_id = pair_forest_output_lane_24(&commitment)
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    if !digest24_canonical(&commitment) {
        return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
    }
    let zero_digest = [M31::ZERO; 10];
    let leaf_digest = merkle_node_compress_24_pool(&commitment, &zero_digest);
    let next_tree = append_one_24_pool(&lane.tree, leaf_digest)?;
    let next_seq = next_tree.next_leaf_index;
    let next_root = next_tree.root;
    let next_lane = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id,
        bump: lane.bump,
        tree: next_tree,
    });
    let next_lane_image = Box::new(next_lane.encode());
    Ok((lane_id, next_seq, next_root, next_lane_image))
}

/// Deposit stage 1 (`pair_forest.rs:1281-1330`).
#[inline(never)]
fn load_deposit_inputs_24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> Result<DepositInputs24, ProgramError> {
    let req = Box::new(decode_pair_forest_deposit_w24_instruction(instruction_data)?);
    if accounts.len() < 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let master_acct = &accounts[0];
    let lane_acct = &accounts[1];

    require_program_account(master_acct, program_id, false)?;
    if master_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let master = Box::new({
        let data = match master_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        decode_pool_v1_pair_forest_master_v1(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &[master.bump],
        ],
        program_id,
        master_acct.key,
    ) || master.identity.pool != master_acct.key.to_bytes()
    {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    require_program_account(lane_acct, program_id, true)?;
    if lane_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane = Box::new({
        let data = match lane_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        PairForestLaneState24::decode(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if lane.tree.next_leaf_index >= PAIR_CAPACITY_24 {
        return Err(PoolV1ProgramError::TreeFull.into());
    }

    let (lane_id, next_seq, next_root, next_lane_image) = compute_deposit_append_w24(
        master_acct.key,
        &lane,
        &req.owner_key,
        req.amount,
        master.identity.asset_id,
        &req.salt,
    )?;
    if master.initialized_lane_mask & (1u8 << u32::from(lane_id)) == 0 {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_acct.key.as_ref(),
            &[lane_id],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }
    if lane.master != master_acct.key.to_bytes() || lane.lane_id != lane_id {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    Ok(DepositInputs24 {
        amount: req.amount,
        master,
        lane,
        next_seq,
        next_root,
        next_lane_image,
    })
}

/// Deposit stage 2 (`pair_forest.rs:1636-1713`).
#[inline(never)]
fn select_deposit_page_mode_24<'info>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    lane_acct: &AccountInfo<'info>,
    current_page: &AccountInfo<'info>,
    lane: &PairForestLaneState24,
    next_seq: u64,
    is_native: bool,
) -> Result<(DepositPageMode24, usize, usize), ProgramError> {
    let cur_loc = root_history_location_24(lane.tree.next_leaf_index);
    let next_loc = root_history_location_24(next_seq);
    let fresh_genesis = lane.tree.next_leaf_index == 0
        && ((*current_page.owner == system_program::id() && current_page.data_is_empty())
            || account_is_zeroed_program_page_24(current_page, program_id)?);

    let selected = if fresh_genesis {
        let (expected, bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, 0);
        let prep = plan_fresh_program_pda(
            current_page,
            program_id,
            &expected,
            ROOT_PAGE_24_ACCOUNT_BYTES,
        )?;
        (
            DepositPageMode24::FreshGenesis { prep, bump },
            3usize,
            if is_native {
                W24_DEP_NATIVE_GENESIS_ACCOUNTS
            } else {
                W24_DEP_SPL_GENESIS_ACCOUNTS
            },
        )
    } else if next_loc.page_number == cur_loc.page_number {
        let (_, cur_bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, cur_loc.page_number);
        let header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current_page,
            lane,
            true,
            cur_bump,
        )?;
        (
            DepositPageMode24::SamePage { header },
            3usize,
            if is_native {
                W24_DEP_NATIVE_SAME_ACCOUNTS
            } else {
                W24_DEP_SPL_SAME_ACCOUNTS
            },
        )
    } else {
        let (_, cur_bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, cur_loc.page_number);
        let cur_header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current_page,
            lane,
            false,
            cur_bump,
        )?;
        if usize::from(cur_header.filled) != ROOT_PAGE_24_CAPACITY {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        if accounts.len() <= 3 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
        let next_page = &accounts[3];
        let (expected, bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, next_loc.page_number);
        let prep = plan_fresh_program_pda(
            next_page,
            program_id,
            &expected,
            ROOT_PAGE_24_ACCOUNT_BYTES,
        )?;
        (
            DepositPageMode24::FreshRollover {
                prep,
                next_page_number: next_loc.page_number,
                bump,
            },
            4usize,
            if is_native {
                W24_DEP_NATIVE_ROLLOVER_ACCOUNTS
            } else {
                W24_DEP_SPL_ROLLOVER_ACCOUNTS
            },
        )
    };
    Ok(selected)
}

/// Deposit stage 3 (`pair_forest.rs:1356-1390`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn plan_deposit_transfer_24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    inputs: &DepositInputs24,
    token_start: usize,
    expected_accounts: usize,
    is_native: bool,
    rent: &Rent,
) -> Result<DepositTransferPlan24, ProgramError> {
    require_exact_account_count(accounts, expected_accounts)?;
    require_unique_accounts(accounts)?;
    if is_native {
        let native_accounts = &accounts[token_start..token_start + 3];
        let plan = plan_native_deposit_transfer_from_identity_v1(
            program_id,
            accounts[0].key,
            &inputs.master.identity,
            native_accounts,
            inputs.amount,
            rent,
        )?;
        Ok(DepositTransferPlan24::Native(plan))
    } else {
        let token_accounts = &accounts[token_start..token_start + 5];
        require_token_program_account(&token_accounts[4])?;
        let plan = plan_legacy_deposit_transfer_from_identity_v1(
            program_id,
            accounts[0].key,
            &inputs.master.identity,
            token_accounts,
            inputs.amount,
        )?;
        Ok(DepositTransferPlan24::Spl(Box::new(plan)))
    }
}

/// Deposit stage 4a (`pair_forest.rs:1716-1785`).
#[allow(clippy::too_many_arguments)]
fn prepare_fresh_deposit_page_24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    payer: &AccountInfo<'info>,
    page: &AccountInfo<'info>,
    system_acct: &AccountInfo<'info>,
    lane_key: &Pubkey,
    page_number: u64,
    bump: u8,
    prep: FreshPdaPreparationV1,
    is_native: bool,
    rent: &Rent,
    runtime: &mut R,
) -> Result<(Option<usize>, Option<u64>), ProgramError> {
    require_payer_and_system_program(payer, system_acct)?;
    if prep == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
        let pnum = page_number.to_le_bytes();
        let b = [bump];
        let seeds: &[&[u8]] = &[
            POOL_V1_ROOT_HISTORY_PAGE_SEED,
            lane_key.as_ref(),
            &pnum,
            &b,
        ];
        if is_native {
            let (payer_copy, page_copy) = create_or_allocate_pda_copy_two_v1(
                runtime,
                payer,
                page,
                system_acct,
                ROOT_PAGE_24_ACCOUNT_BYTES,
                program_id,
                seeds,
            )?;
            require_program_owned_zeroed_copy_24(
                page,
                &page_copy,
                program_id,
                ROOT_PAGE_24_ACCOUNT_BYTES,
                rent,
            )?;
            Ok((Some(page_copy.copied_data.len()), Some(payer_copy.copied_lamports)))
        } else {
            let page_copy = create_or_allocate_pda_copy_v1(
                runtime,
                payer,
                page,
                system_acct,
                ROOT_PAGE_24_ACCOUNT_BYTES,
                program_id,
                seeds,
            )?;
            require_program_owned_zeroed_copy_24(
                page,
                &page_copy,
                program_id,
                ROOT_PAGE_24_ACCOUNT_BYTES,
                rent,
            )?;
            Ok((Some(page_copy.copied_data.len()), None))
        }
    } else {
        require_program_owned_zeroed_24(page, program_id, ROOT_PAGE_24_ACCOUNT_BYTES, rent)?;
        Ok((None, None))
    }
}

/// Deposit stage 4b (`pair_forest.rs:1789-1853`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn prepare_deposit_writable_page_24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    lane_acct: &AccountInfo<'info>,
    current_page: &AccountInfo<'info>,
    mode: DepositPageMode24,
    is_native: bool,
    token_start: usize,
    rent: &Rent,
    runtime: &mut R,
) -> Result<(usize, Option<usize>, Option<u64>), ProgramError> {
    let prepared = match mode {
        DepositPageMode24::FreshGenesis { prep, bump } => {
            let (payer_idx, sys_idx) = if is_native { (token_start, token_start + 2) } else { (8, 9) };
            let (created_len, updated_lamports) = prepare_fresh_deposit_page_24(
                program_id,
                &accounts[payer_idx],
                current_page,
                &accounts[sys_idx],
                lane_acct.key,
                0,
                bump,
                prep,
                is_native,
                rent,
                runtime,
            )?;
            (2usize, created_len, updated_lamports)
        }
        DepositPageMode24::SamePage { .. } => (2usize, None, None),
        DepositPageMode24::FreshRollover {
            prep,
            next_page_number,
            bump,
        } => {
            let (payer_idx, sys_idx) = if is_native { (token_start, token_start + 2) } else { (9, 10) };
            let (created_len, updated_lamports) = prepare_fresh_deposit_page_24(
                program_id,
                &accounts[payer_idx],
                &accounts[3],
                &accounts[sys_idx],
                lane_acct.key,
                next_page_number,
                bump,
                prep,
                is_native,
                rent,
                runtime,
            )?;
            (3usize, created_len, updated_lamports)
        }
    };
    Ok(prepared)
}

/// Deposit stage 4c (`pair_forest.rs:1337-1352`).
fn adjust_deposit_transfer_plan_24(
    plan: DepositTransferPlan24,
    updated_source_lamports: Option<u64>,
) -> Result<DepositTransferPlan24, ProgramError> {
    match (plan, updated_source_lamports) {
        (DepositTransferPlan24::Native(mut native_plan), Some(post_page_lamports)) => {
            native_plan.source_before = post_page_lamports;
            native_plan.source_after = match post_page_lamports.checked_sub(native_plan.amount) {
                Some(v) => v,
                None => return Err(PoolV1ProgramError::InsufficientDepositFunds.into()),
            };
            Ok(DepositTransferPlan24::Native(native_plan))
        }
        (plan, _) => Ok(plan),
    }
}

/// Deposit stage 5 (`pair_forest.rs:1393-1436`).
#[inline(never)]
fn settle_deposit_transfer_24<R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    runtime: &mut R,
    accounts: &[AccountInfo<'_>],
    token_start: usize,
    transfer_plan: &DepositTransferPlan24,
) -> ProgramResult {
    match transfer_plan {
        DepositTransferPlan24::Spl(plan) => {
            let slice = &accounts[token_start..token_start + 5];
            let infos = match exact_transfer_account_infos_v1(slice) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (src_after, vault_after) =
                runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 2)?;
            validate_exact_deposit_delta_v1(
                slice,
                plan,
                &src_after.copied_data,
                &vault_after.copied_data,
            )
        }
        DepositTransferPlan24::Native(plan) => {
            let slice = &accounts[token_start..token_start + 3];
            let infos = match exact_native_deposit_transfer_account_infos_v1(slice) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (src_after, vault_after) =
                runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 1)?;
            validate_exact_native_deposit_delta_v1(
                program_id,
                slice,
                plan,
                &src_after,
                &vault_after,
            )
        }
    }
}

fn deposit_page_write_24(
    mode: DepositPageMode24,
    writable_page_idx: usize,
    lane_key: &Pubkey,
    old_root: &Digest24,
    next_root: &Digest24,
    next_seq: u64,
) -> Result<(usize, RootPageWrite24, PoolV1ProgramError), ProgramError> {
    let next_root_bytes = encode_digest24_canonical(next_root);
    match mode {
        DepositPageMode24::FreshGenesis { .. } => {
            let mut prefix = [0u8; PAGE_TWO_ROOT_PREFIX_24];
            write_root_page_header_24(&mut prefix, lane_key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(old_root);
            prefix[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            prefix[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES..PAGE_TWO_ROOT_PREFIX_24]
                .copy_from_slice(&next_root_bytes);
            Ok((
                writable_page_idx,
                RootPageWrite24::TwoRootPrefix(prefix),
                PoolV1ProgramError::InvalidFreshAccount,
            ))
        }
        DepositPageMode24::SamePage { header } => {
            if usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let root_start =
                PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            Ok((
                writable_page_idx,
                RootPageWrite24::AppendOne {
                    root_start,
                    root_bytes: next_root_bytes,
                    next_filled: (header.filled + 1).to_le_bytes(),
                },
                PoolV1ProgramError::InvalidAccountType,
            ))
        }
        DepositPageMode24::FreshRollover { next_page_number, .. } => {
            let mut prefix = [0u8; PAGE_ONE_ROOT_PREFIX_24];
            write_root_page_header_24(&mut prefix, lane_key, next_page_number, next_seq, 1);
            prefix[PAGE_ROOTS_OFFSET..PAGE_ONE_ROOT_PREFIX_24].copy_from_slice(&next_root_bytes);
            Ok((
                writable_page_idx,
                RootPageWrite24::OneRootPrefix(prefix),
                PoolV1ProgramError::InvalidFreshAccount,
            ))
        }
    }
}

/// Deposit stage 6 (`pair_forest.rs:1456-1491`).
#[inline(never)]
fn write_deposit_accounts_24(
    accounts: &[AccountInfo<'_>],
    writable_page_idx: usize,
    created_page_data_len: Option<usize>,
    mode: DepositPageMode24,
    inputs: &DepositInputs24,
) -> ProgramResult {
    let lane_acct = &accounts[1];
    let (page_idx, page_write, page_err) = deposit_page_write_24(
        mode,
        writable_page_idx,
        lane_acct.key,
        &inputs.lane.tree.root,
        &inputs.next_root,
        inputs.next_seq,
    )?;
    let page_acct = &accounts[page_idx];
    let lane_data_len = match account_data_len_24(lane_acct) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };
    let page_data_len = match created_or_account_data_len_24(created_page_data_len, page_acct) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };
    if lane_data_len != LANE_ACCOUNT_24_BYTES
        || !write_range_fits_24(
            lane_data_len,
            0,
            LANE_ACCOUNT_24_BYTES,
            inputs.next_lane_image.len(),
        )
    {
        return Err(PoolV1ProgramError::InvalidAccountType.into());
    }
    if !root_page_write_fits_24(&page_write, page_data_len) {
        return Err(page_err.into());
    }
    match write_account_data_v1(
        lane_acct,
        0,
        LANE_ACCOUNT_24_BYTES,
        &*inputs.next_lane_image,
    ) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    write_root_page_24(page_acct, &page_write)
}

/// Top-level `AS2D` handler (`pair_forest.rs:1208-1278`).
#[inline(never)]
pub(crate) fn process_pair_forest_deposit_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let inputs = match load_deposit_inputs_24(program_id, accounts, instruction_data) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let lane_acct = &accounts[1];
    let current_page = &accounts[2];
    let is_native = is_native_sol_identity_v1(&inputs.master.identity);
    let (mode, token_start, expected_accounts) = match select_deposit_page_mode_24(
        program_id,
        accounts,
        lane_acct,
        current_page,
        &inputs.lane,
        inputs.next_seq,
        is_native,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let transfer_plan = match plan_deposit_transfer_24(
        program_id,
        accounts,
        &inputs,
        token_start,
        expected_accounts,
        is_native,
        rent,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (writable_page_idx, created_page_data_len, updated_native_source_lamports) =
        match prepare_deposit_writable_page_24(
            program_id,
            accounts,
            lane_acct,
            current_page,
            mode,
            is_native,
            token_start,
            rent,
            runtime,
        ) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let transfer_plan =
        match adjust_deposit_transfer_plan_24(transfer_plan, updated_native_source_lamports) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    match settle_deposit_transfer_24(program_id, runtime, accounts, token_start, &transfer_plan) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    write_deposit_accounts_24(
        accounts,
        writable_page_idx,
        created_page_data_len,
        mode,
        &inputs,
    )
}

// ============================================================================
// Width-24 Checkpoint Handler: AS2C (`pair_forest.rs:865-986, 4334-4505`)
// ============================================================================

/// Authenticate one readonly width-24 lane for checkpointing (`pair_forest.rs:892-938`).
#[inline(never)]
fn decode_checkpoint_lane_one_24(
    program_id: &Pubkey,
    master_key: &Pubkey,
    lane_acct: &AccountInfo<'_>,
    expected_lane_id: u8,
) -> Result<(Digest24, u64), ProgramError> {
    require_program_account(lane_acct, program_id, false)?;
    if lane_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane = Box::new({
        let data = match lane_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        PairForestLaneState24::decode(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_key.as_ref(),
            &[expected_lane_id],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }
    if lane.master != master_key.to_bytes() || lane.lane_id != expected_lane_id {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    Ok((lane.tree.root, lane.tree.next_leaf_index))
}

/// Pure progress check over two `[u64; 8]` arrays (`pair_forest_accounts.rs:575-585`).
/// Returns `0` = no progress, `1` = regressed, `2` = advanced.
fn checkpoint_lane_progress_24(current: &[u64; 8], previous: &[u64; 8]) -> u8 {
    let mut advanced = false;
    let mut i = 0usize;
    while i < 8 {
        if current[i] < previous[i] {
            return 1;
        }
        if current[i] > previous[i] {
            advanced = true;
        }
        i += 1;
    }
    if advanced { 2 } else { 0 }
}

/// Unrolled decode of all 8 readonly width-24 lanes + Poseidon2-24 super-root (`pair_forest.rs:892-968`).
#[inline(never)]
fn read_checkpoint_lanes_w24(
    program_id: &Pubkey,
    master_key: &Pubkey,
    master: &PoolV1PairForestMasterV1,
    lane_accounts: &[AccountInfo<'_>],
) -> Result<(Digest24, [u64; 8]), ProgramError> {
    let (r0, s0) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[0], 0) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r1, s1) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[1], 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r2, s2) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[2], 2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r3, s3) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[3], 3) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r4, s4) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[4], 4) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r5, s5) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[5], 5) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r6, s6) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[6], 6) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (r7, s7) = match decode_checkpoint_lane_one_24(program_id, master_key, &lane_accounts[7], 7) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let lane_seqs = [s0, s1, s2, s3, s4, s5, s6, s7];
    if master.has_checkpoint {
        let progress = checkpoint_lane_progress_24(&lane_seqs, &master.last_checkpoint_lane_sequences);
        if progress != 2 {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
    }
    let lane_roots = Box::new([r0, r1, r2, r3, r4, r5, r6, r7]);
    let global_root = pair_forest_global_root_24_pool(&lane_roots);
    if !digest24_canonical(&global_root) {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    Ok((global_root, lane_seqs))
}

/// Checkpoint zeroed + rent-exempt verification returning checkpoint data length (`pair_forest.rs:4422-4455`).
fn checkpoint_zeroed_data_len_24(
    program_id: &Pubkey,
    checkpoint: &AccountInfo<'_>,
    created: &Option<AccountCopyV1>,
    rent: &Rent,
) -> Result<usize, ProgramError> {
    match created {
        Some(copy) => {
            match require_program_owned_zeroed_copy_24(
                checkpoint,
                copy,
                program_id,
                CHECKPOINT_ACCOUNT_24_BYTES,
                rent,
            ) {
                Ok(()) => {}
                Err(err) => return Err(err),
            }
            Ok(copy.copied_data.len())
        }
        None => {
            match require_program_owned_zeroed_24(
                checkpoint,
                program_id,
                CHECKPOINT_ACCOUNT_24_BYTES,
                rent,
            ) {
                Ok(()) => {}
                Err(err) => return Err(err),
            }
            account_data_len_24(checkpoint)
        }
    }
}

/// Checkpoint write stage (`pair_forest.rs:4470-4504`).
#[inline(never)]
fn write_checkpoint_accounts_24(
    checkpoint: &AccountInfo<'_>,
    master: &AccountInfo<'_>,
    checkpoint_data_len: usize,
    checkpoint_image: &[u8; CHECKPOINT_ACCOUNT_24_BYTES],
    next_master_image: &[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
) -> ProgramResult {
    let master_data_len = match account_data_len_24(master) {
        Ok(len) => len,
        Err(err) => return Err(err),
    };
    if !write_range_fits_24(
        checkpoint_data_len,
        0,
        CHECKPOINT_ACCOUNT_24_BYTES,
        checkpoint_image.len(),
    ) {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    if !write_range_fits_24(
        master_data_len,
        0,
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        next_master_image.len(),
    ) {
        return Err(PoolV1ProgramError::InvalidAccountType.into());
    }
    match write_account_data_v1(checkpoint, 0, CHECKPOINT_ACCOUNT_24_BYTES, checkpoint_image) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    write_account_data_v1(
        master,
        0,
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        next_master_image,
    )
}

/// Release reference: `pair_forest.rs:4371-4505, 942-986` (`AS8C`).
///
/// Accounts (12): `[master (w), lane_0..7 (ro), checkpoint (w), payer (sw), system_program (ro)]`.
#[inline(never)]
pub(crate) fn process_pair_forest_checkpoint_w24<'info, R: PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    decode_pair_forest_checkpoint_w24_instruction(instruction_data)?;
    require_exact_account_count(accounts, W24_CKPT_ACCOUNTS)?;
    require_unique_accounts(accounts)?;

    let master_acct = &accounts[0];
    let ckpt_acct = &accounts[9];
    let payer = &accounts[10];
    let system_acct = &accounts[11];
    require_payer_and_system_program(payer, system_acct)?;

    // Authenticate writable master (`pair_forest.rs:875-884, 956`)
    require_program_account(master_acct, program_id, true)?;
    if master_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let master = Box::new({
        let data = match master_acct.try_borrow_data() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        decode_pool_v1_pair_forest_master_v1(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_MASTER_SEED,
            &master.identity.asset_mint,
            &[master.bump],
        ],
        program_id,
        master_acct.key,
    ) || master.identity.pool != master_acct.key.to_bytes()
        || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK
    {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    let (global_root, lane_seqs) =
        match read_checkpoint_lanes_w24(program_id, master_acct.key, &master, &accounts[1..9]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let ckpt_seq = master.next_checkpoint_sequence;
    let next_ckpt_seq = match ckpt_seq.checked_add(1) {
        Some(v) => v,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let (expected_ckpt, ckpt_bump) =
        pool_v1_pair_forest_checkpoint_address(program_id, master_acct.key, ckpt_seq);
    let prep = plan_fresh_program_pda(
        ckpt_acct,
        program_id,
        &expected_ckpt,
        CHECKPOINT_ACCOUNT_24_BYTES,
    )?;

    let ckpt_image = Box::new(encode_checkpoint_24(&PairForestCheckpoint24 {
        master: master_acct.key.to_bytes(),
        deployment_domain: master.identity.deployment_domain,
        sequence: ckpt_seq,
        global_root,
        lane_sequences: lane_seqs,
        bump: ckpt_bump,
    }));
    let next_master = Box::new(PoolV1PairForestMasterV1 {
        has_checkpoint: true,
        next_checkpoint_sequence: next_ckpt_seq,
        last_checkpoint_lane_sequences: lane_seqs,
        ..*master
    });
    let next_master_image = Box::new(
        encode_pool_v1_pair_forest_master_v1(&next_master)
            .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
    );

    // Create/verify checkpoint PDA via V1 CPI read boundary (`pair_forest.rs:4334-4365`)
    let created_ckpt = if prep == FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
        let seq_bytes = ckpt_seq.to_le_bytes();
        let cb = [ckpt_bump];
        let seeds: &[&[u8]] = &[
            POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
            master_acct.key.as_ref(),
            &seq_bytes,
            &cb,
        ];
        let copy = create_or_allocate_pda_copy_v1(
            runtime,
            payer,
            ckpt_acct,
            system_acct,
            CHECKPOINT_ACCOUNT_24_BYTES,
            program_id,
            seeds,
        )?;
        Some(copy)
    } else {
        None
    };

    let ckpt_data_len =
        match checkpoint_zeroed_data_len_24(program_id, ckpt_acct, &created_ckpt, rent) {
            Ok(len) => len,
            Err(err) => return Err(err),
        };
    write_checkpoint_accounts_24(
        ckpt_acct,
        master_acct,
        ckpt_data_len,
        &ckpt_image,
        &next_master_image,
    )
}
'''


def rep_once(s: str, old: str, new: str) -> str:
    if new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def apply_pin2(root: Path) -> None:
    # 1. Patch pair_forest.rs (minimal Aeneas fix for v7-pair-forest-one-tx-candidate)
    pf_path = root / "programs/aspis-pool/src/pair_forest.rs"
    pf = pf_path.read_text()
    pf = rep_once(pf, OLD_APPEND_V1, NEW_APPEND_V1)
    pf_path.write_text(pf)

    # 2. Replace pair_forest_w24.rs with complete V2-PIN-2 implementation
    w24_path = root / "programs/aspis-pool/src/pair_forest_w24.rs"
    assert w24_path.exists(), "missing V2-PIN-1 pair_forest_w24.rs"
    w24_path.write_text(PAIR_FOREST_W24_PIN2_RS)

    # 3. Patch processor.rs to dispatch AS2I, AS2D, AS2C alongside AS8I/AS8C/AS8D/ASQ8/ASQ2
    proc_path = root / "programs/aspis-pool/src/processor.rs"
    ps = proc_path.read_text()
    anchor = '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"ASQ2"[..] {'
    addition = (
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2I"[..] {\n'
        '        #[cfg(feature = "pair-forest-account-evidence")]\n'
        '        {\n'
        '            let rent = Rent::get()?;\n'
        '            crate::pair_forest_w24::process_pair_forest_initialize_w24(\n'
        '                program_id,\n'
        '                accounts,\n'
        '                instruction_data,\n'
        '                &rent,\n'
        '                &mut runtime,\n'
        '            )\n'
        '        }\n'
        '        #[cfg(not(feature = "pair-forest-account-evidence"))]\n'
        '        unreachable!()\n'
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2D"[..] {\n'
        '        #[cfg(feature = "pair-forest-account-evidence")]\n'
        '        {\n'
        '            let rent = Rent::get()?;\n'
        '            crate::pair_forest_w24::process_pair_forest_deposit_w24(\n'
        '                program_id,\n'
        '                accounts,\n'
        '                instruction_data,\n'
        '                &rent,\n'
        '                &mut runtime,\n'
        '            )\n'
        '        }\n'
        '        #[cfg(not(feature = "pair-forest-account-evidence"))]\n'
        '        unreachable!()\n'
        '    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2C"[..] {\n'
        '        #[cfg(feature = "pair-forest-account-evidence")]\n'
        '        {\n'
        '            let rent = Rent::get()?;\n'
        '            crate::pair_forest_w24::process_pair_forest_checkpoint_w24(\n'
        '                program_id,\n'
        '                accounts,\n'
        '                instruction_data,\n'
        '                &rent,\n'
        '                &mut runtime,\n'
        '            )\n'
        '        }\n'
        '        #[cfg(not(feature = "pair-forest-account-evidence"))]\n'
        '        unreachable!()\n'
    ) + anchor
    ps = rep_once(ps, anchor, addition)
    old_asq2_call = (
        "            crate::pair_forest_w24::process_pair_forest_terminal_w24(\n"
        "                program_id,\n"
        "                accounts,\n"
        "                instruction_data,\n"
        "                slot,\n"
        "                &rent,\n"
        "            )"
    )
    new_asq2_call = (
        "            crate::pair_forest_w24::process_pair_forest_terminal_w24(\n"
        "                program_id,\n"
        "                accounts,\n"
        "                instruction_data,\n"
        "                slot,\n"
        "                &rent,\n"
        "                &mut runtime,\n"
        "            )"
    )
    ps = rep_once(ps, old_asq2_call, new_asq2_call)
    proc_path.write_text(ps)
    print(f"Applied V2-PIN-2 Pool overlay cleanly to {root}")


if __name__ == "__main__":
    apply_pin2(Path(sys.argv[1] if len(sys.argv) > 1 else "."))

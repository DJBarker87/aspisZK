#!/usr/bin/env python3
"""Overlay H1 for hardened native quintic V2: settlement and verifier-adapter hardening.

Restores in `f5w24_types.rs`, `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs`, and
`programs/aspis-pool/src/pair_forest_w24.rs` every identity, registry, PDA, account-bounds,
custody, post-CPI delta, and circular root-history page append/rollover check performed by
the release `r1_pool_adapter.rs` and `pair_forest.rs` paths (REVIEW-F5.md items 2, 4, 5, 6).

Applies cleanly on top of the Phase B (`prepare_f5w24.sh`) source tree.
Leaves all release files and Phase A (`f5_*`) modules untouched.
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    if new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


TYPES_PATCHES = [
    # 1. Add W24 root-history page constants (128 x 40 B roots + 64 B header = 5,184 B < 10 KiB)
    (
        "/// Checkpoint account layout: 80-byte header + 40-byte global_root + 64-byte lane_seqs + 16 pad = 200 bytes.\n"
        "pub const CHECKPOINT_ACCOUNT_24_BYTES: usize = 200;",
        "/// Checkpoint account layout: 80-byte header + 40-byte global_root + 64-byte lane_seqs + 1 bump + 15 zero pad = 200 bytes.\n"
        "pub const CHECKPOINT_ACCOUNT_24_BYTES: usize = 200;\n\n"
        "/// Width-24 root-history page layout: 64-byte header + 128 * 40-byte roots = 5,184 bytes (< 10 KiB).\n"
        "pub const ROOT_PAGE_24_MAGIC: [u8; 4] = *b\"ASP2\";\n"
        "pub const ROOT_PAGE_24_VERSION: u8 = 1;\n"
        "pub const ROOT_PAGE_24_CAPACITY_LOG2: u8 = 7;\n"
        "pub const ROOT_PAGE_24_CAPACITY: usize = 1 << ROOT_PAGE_24_CAPACITY_LOG2;\n"
        "pub const ROOT_PAGE_24_DIGEST_VER: u8 = 24;\n"
        "pub const ROOT_PAGE_24_HEADER_BYTES: usize = 64;\n"
        "pub const ROOT_PAGE_24_ACCOUNT_BYTES: usize =\n"
        "    ROOT_PAGE_24_HEADER_BYTES + POSEIDON24_DIGEST_BYTES * ROOT_PAGE_24_CAPACITY;\n\n"
        "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n"
        "pub struct RootHistoryLocation24 {\n"
        "    pub page_number: u64,\n"
        "    pub slot: u16,\n"
        "}\n\n"
        "pub fn root_history_location_24(sequence: u64) -> RootHistoryLocation24 {\n"
        "    RootHistoryLocation24 {\n"
        "        page_number: sequence / (ROOT_PAGE_24_CAPACITY as u64),\n"
        "        slot: (sequence % (ROOT_PAGE_24_CAPACITY as u64)) as u16,\n"
        "    }\n"
        "}",
    ),
    # 2. Check reserved zero bytes in PairForestLaneState24::decode
    (
        "        if bytes.len() != LANE_ACCOUNT_24_BYTES || &bytes[0..8] != MAGIC_LANE_24 || bytes[8] != 1 {\n"
        "            return Err(());\n"
        "        }",
        "        if bytes.len() != LANE_ACCOUNT_24_BYTES\n"
        "            || &bytes[0..8] != MAGIC_LANE_24\n"
        "            || bytes[8] != 1\n"
        "            || bytes[11..40] != [0u8; 29]\n"
        "            || bytes[72..80] != [0u8; 8]\n"
        "        {\n"
        "            return Err(());\n"
        "        }",
    ),
    # 3. Add stored canonical `bump: u8` to PairForestCheckpoint24 (byte 184, bytes 185..200 zero)
    (
        "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n"
        "pub struct PairForestCheckpoint24 {\n"
        "    pub master: [u8; 32],\n"
        "    pub deployment_domain: [u8; 32],\n"
        "    pub sequence: u64,\n"
        "    pub global_root: Digest24,\n"
        "    pub lane_sequences: [u64; LANE_COUNT_24],\n"
        "}\n\n"
        "impl PairForestCheckpoint24 {\n"
        "    pub fn encode(&self) -> [u8; CHECKPOINT_ACCOUNT_24_BYTES] {\n"
        "        let mut out = [0u8; CHECKPOINT_ACCOUNT_24_BYTES];\n"
        "        out[0..8].copy_from_slice(MAGIC_CHECKPOINT_24);\n"
        "        out[8..40].copy_from_slice(&self.master);\n"
        "        out[40..72].copy_from_slice(&self.deployment_domain);\n"
        "        out[72..80].copy_from_slice(&self.sequence.to_le_bytes());\n"
        "        out[80..120].copy_from_slice(&encode_digest24_canonical(&self.global_root));\n"
        "        let mut i = 0;\n"
        "        while i < LANE_COUNT_24 {\n"
        "            let s = 120 + 8 * i;\n"
        "            out[s..s + 8].copy_from_slice(&self.lane_sequences[i].to_le_bytes());\n"
        "            i += 1;\n"
        "        }\n"
        "        out\n"
        "    }\n\n"
        "    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {\n"
        "        if bytes.len() != CHECKPOINT_ACCOUNT_24_BYTES || &bytes[0..8] != MAGIC_CHECKPOINT_24 {\n"
        "            return Err(());\n"
        "        }\n"
        "        let master: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;\n"
        "        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;\n"
        "        let sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);\n"
        "        let global_root = decode_digest24_canonical(bytes[80..120].try_into().map_err(|_| ())?)?;\n"
        "        let mut lane_sequences = [0u64; LANE_COUNT_24];\n"
        "        let mut i = 0;\n"
        "        while i < LANE_COUNT_24 {\n"
        "            let s = 120 + 8 * i;\n"
        "            lane_sequences[i] = u64::from_le_bytes(bytes[s..s + 8].try_into().map_err(|_| ())?);\n"
        "            i += 1;\n"
        "        }\n"
        "        Ok(Self {\n"
        "            master,\n"
        "            deployment_domain,\n"
        "            sequence,\n"
        "            global_root,\n"
        "            lane_sequences,\n"
        "        })\n"
        "    }\n"
        "}",
        "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n"
        "pub struct PairForestCheckpoint24 {\n"
        "    pub master: [u8; 32],\n"
        "    pub deployment_domain: [u8; 32],\n"
        "    pub sequence: u64,\n"
        "    pub global_root: Digest24,\n"
        "    pub lane_sequences: [u64; LANE_COUNT_24],\n"
        "    pub bump: u8,\n"
        "}\n\n"
        "impl PairForestCheckpoint24 {\n"
        "    pub fn encode(&self) -> [u8; CHECKPOINT_ACCOUNT_24_BYTES] {\n"
        "        let mut out = [0u8; CHECKPOINT_ACCOUNT_24_BYTES];\n"
        "        out[0..8].copy_from_slice(MAGIC_CHECKPOINT_24);\n"
        "        out[8..40].copy_from_slice(&self.master);\n"
        "        out[40..72].copy_from_slice(&self.deployment_domain);\n"
        "        out[72..80].copy_from_slice(&self.sequence.to_le_bytes());\n"
        "        out[80..120].copy_from_slice(&encode_digest24_canonical(&self.global_root));\n"
        "        let mut i = 0;\n"
        "        while i < LANE_COUNT_24 {\n"
        "            let s = 120 + 8 * i;\n"
        "            out[s..s + 8].copy_from_slice(&self.lane_sequences[i].to_le_bytes());\n"
        "            i += 1;\n"
        "        }\n"
        "        out[184] = self.bump;\n"
        "        out\n"
        "    }\n\n"
        "    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {\n"
        "        if bytes.len() != CHECKPOINT_ACCOUNT_24_BYTES\n"
        "            || &bytes[0..8] != MAGIC_CHECKPOINT_24\n"
        "            || bytes[185..200] != [0u8; 15]\n"
        "        {\n"
        "            return Err(());\n"
        "        }\n"
        "        let master: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;\n"
        "        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;\n"
        "        if master == [0u8; 32] || deployment_domain == [0u8; 32] {\n"
        "            return Err(());\n"
        "        }\n"
        "        let sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);\n"
        "        let global_root = decode_digest24_canonical(bytes[80..120].try_into().map_err(|_| ())?)?;\n"
        "        let mut lane_sequences = [0u64; LANE_COUNT_24];\n"
        "        let mut i = 0;\n"
        "        while i < LANE_COUNT_24 {\n"
        "            let s = 120 + 8 * i;\n"
        "            lane_sequences[i] = u64::from_le_bytes(bytes[s..s + 8].try_into().map_err(|_| ())?);\n"
        "            i += 1;\n"
        "        }\n"
        "        let bump = bytes[184];\n"
        "        Ok(Self {\n"
        "            master,\n"
        "            deployment_domain,\n"
        "            sequence,\n"
        "            global_root,\n"
        "            lane_sequences,\n"
        "            bump,\n"
        "        })\n"
        "    }\n"
        "}",
    ),
    # 4. Add PairForestTerminalStatement24::validate()
    (
        "impl PairForestTerminalStatement24 {\n"
        "    pub fn encode_public_bytes(&self) -> Result<Vec<u8>, ()> {",
        "impl PairForestTerminalStatement24 {\n"
        "    pub fn validate(&self) -> Result<(), ()> {\n"
        "        self.payment.validate()?;\n"
        "        let lane = pair_forest_output_lane_24(&self.payment.nullifier())?;\n"
        "        let live = &self.transition.live_snapshot;\n"
        "        let after = &self.transition.candidate_afterstate;\n"
        "        if self.transition.output_lane != lane\n"
        "            || self.payment.anchor_sequence() != self.transition.checkpoint_sequence\n"
        "            || self.payment.pool() != live.pool\n"
        "            || self.payment.deployment_domain() != live.deployment_domain\n"
        "            || live.sequence != live.next_pair_index\n"
        "            || live.next_pair_index >= PAIR_CAPACITY_24\n"
        "            || live.next_pair_index.checked_add(1) != Some(after.next_pair_index)\n"
        "        {\n"
        "            return Err(());\n"
        "        }\n"
        "        IncrementalMerkleTree24 {\n"
        "            next_leaf_index: live.next_pair_index,\n"
        "            root: live.current_root,\n"
        "            frontier: live.frontier,\n"
        "        }\n"
        "        .validate()?;\n"
        "        IncrementalMerkleTree24 {\n"
        "            next_leaf_index: after.next_pair_index,\n"
        "            root: after.next_root,\n"
        "            frontier: after.next_frontier,\n"
        "        }\n"
        "        .validate()?;\n"
        "        Ok(())\n"
        "    }\n\n"
        "    pub fn encode_public_bytes(&self) -> Result<Vec<u8>, ()> {",
    ),
]


R1_POOL_ADAPTER_W24_HARDENED_RS = r'''//! Hardened on-chain SBF v3 adapter for width-24 native quintic F proofs (`ASQ24V01` -> `ASR24V01`).
//!
//! Faithfully ports every identity, registry (both V1 and V2 branches, never skipped),
//! stored-bump PDA, account-metadata, distinctness, length, canonicality, and statement
//! validation check from the release `r1_pool_adapter.rs` path.

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES as PROOF_BYTES_24;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::{transport::Variant, verifier};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24,
    TERMINAL_REQUEST_24_BYTES, TERMINAL_RESULT_24_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, decode_verifier_registry_entry_v1,
    decode_verifier_registry_entry_v2, decode_verifier_registry_v1, decode_verifier_registry_v2,
    validate_verifier_policy_v1, PoolV1PairForestMasterV1, POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
    POOL_V1_PAIR_FOREST_TERMINAL_VERSION, POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
};
use solana_program::{
    account_info::AccountInfo, bpf_loader_upgradeable, clock::Clock, entrypoint::ProgramResult,
    hash::hashv, program_error::ProgramError, pubkey::Pubkey, sysvar::Sysvar,
};

// Deployment bindings matching release `r1_pool_adapter.rs:68-105`.
#[cfg(not(feature = "private-leaf-salts"))]
const PROFILE_BINDING: [u8; 32] = [
    0x08, 0xa0, 0x5d, 0x51, 0x66, 0x4f, 0x91, 0xf7, 0x5d, 0x85, 0x51, 0xb8, 0xfc, 0x6f, 0xf6, 0x36,
    0xb8, 0x6b, 0x17, 0xb9, 0x32, 0x26, 0xaa, 0x9d, 0x4b, 0xf8, 0x75, 0x11, 0x4a, 0xd2, 0xbf, 0xe4,
];
#[cfg(not(feature = "private-leaf-salts"))]
const RELEASE_BINDING: [u8; 32] = [
    0x5c, 0x6c, 0x5c, 0xd1, 0xf8, 0x44, 0x8b, 0x6e, 0xb5, 0x30, 0xa8, 0xdd, 0xf0, 0x07, 0x38, 0x01,
    0x86, 0xb7, 0x51, 0xdb, 0x5f, 0x0f, 0x9a, 0xdf, 0xf9, 0x3d, 0x12, 0x5b, 0x51, 0xfe, 0xcb, 0x55,
];
#[cfg(feature = "private-leaf-salts")]
const PROFILE_BINDING: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
#[cfg(feature = "private-leaf-salts")]
const RELEASE_BINDING: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];
const AUDIT_POLICY_BINDING: [u8; 32] = [7; 32];

const PAIR_FOREST_MASTER_SEED: &[u8] = b"aspis-pair-forest-master-v1";
const PAIR_FOREST_LANE_SEED: &[u8] = b"aspis-pair-forest-lane-v1";
const PAIR_FOREST_CHECKPOINT_SEED: &[u8] = b"aspis-pair-forest-checkpoint-v1";
const VERIFIER_REGISTRY_SEED: &[u8] = b"aspis-verifier-registry-v1";
const VERIFIER_ENTRY_SEED: &[u8] = b"aspis-verifier-entry-v1";
const VERIFIER_REGISTRY_V2_SEED: &[u8] = b"aspis-verifier-registry-v2";
const VERIFIER_ENTRY_V2_SEED: &[u8] = b"aspis-verifier-entry-v2";

#[path = "deployment_ids.rs"]
mod deployment_ids;

static AUDIT_POOL_PROGRAM_W24: [u8; 32] = deployment_ids::deployment_id(
    option_env!("ASPIS_R1_POOL_PROGRAM_ID"),
    [0x41; 32],
);
static AUDIT_REGISTRY_PROGRAM_W24: [u8; 32] = deployment_ids::deployment_id(
    option_env!("ASPIS_R1_REGISTRY_PROGRAM_ID"),
    [0x44; 32],
);

#[inline(always)]
fn pool_program_id() -> [u8; 32] {
    *core::hint::black_box(&AUDIT_POOL_PROGRAM_W24)
}

#[inline(always)]
fn registry_program_id() -> [u8; 32] {
    *core::hint::black_box(&AUDIT_REGISTRY_PROGRAM_W24)
}

#[inline(always)]
fn sol_hash(slices: &[&[u8]]) -> [u8; 32] {
    hashv(slices).to_bytes()
}

/// Release reference: `r1_pool_adapter.rs:170-185`.
fn require_readonly_account(account: &AccountInfo<'_>, owner: &Pubkey) -> ProgramResult {
    if account.owner != owner || account.is_signer || account.is_writable || account.executable {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:191-204`.
fn require_readonly_buffer(account: &AccountInfo<'_>) -> ProgramResult {
    if account.is_signer || account.is_writable || account.executable {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:210-222`.
fn require_verifier_checkpoint(
    account: &AccountInfo<'_>,
    program_id: &Pubkey,
) -> ProgramResult {
    if account.owner != program_id
        || account.is_signer
        || account.executable
        || account.is_writable
        || account.try_data_len()? != verifier::checkpoint_size(Variant::S2)
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:224-234`.
fn require_distinct_accounts(accounts: &[&AccountInfo<'_>; 7]) -> ProgramResult {
    for (index, account) in accounts.iter().enumerate() {
        if accounts[..index].iter().any(|prev| prev.key == account.key) {
            return Err(ProgramError::InvalidArgument);
        }
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:555-701` (both V2 immutable-deployment and V1 branches).
#[inline(never)]
fn authenticate_registry_w24(
    verifier_program: &Pubkey,
    pool_program: &Pubkey,
    master_acct: &AccountInfo<'_>,
    master: &PoolV1PairForestMasterV1,
    registry_acct: &AccountInfo<'_>,
    entry_acct: &AccountInfo<'_>,
    current_slot: u64,
) -> ProgramResult {
    if pool_program.to_bytes() != pool_program_id()
        || master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY == 0
        || master.verifier_policy.registry_program != registry_program_id()
        || master.verifier_policy.registry_authority != [0u8; 32]
        || master.verifier_policy.policy_binding != AUDIT_POLICY_BINDING
    {
        return Err(ProgramError::InvalidAccountData);
    }
    validate_verifier_policy_v1(&master.verifier_policy)
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let reg_program = Pubkey::new_from_array(registry_program_id());
    require_readonly_account(registry_acct, &reg_program)?;
    require_readonly_account(entry_acct, &reg_program)?;

    let immutable_deployment =
        master.verifier_policy.flags & POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT != 0;
    if immutable_deployment {
        let loader = bpf_loader_upgradeable::id();
        let reg = {
            let reg_data = registry_acct.try_borrow_data()?;
            decode_verifier_registry_v2(&reg_data)
                .map_err(|_| ProgramError::InvalidAccountData)?
        };
        let expected_reg = Pubkey::create_program_address(
            &[
                VERIFIER_REGISTRY_V2_SEED,
                master_acct.key.as_ref(),
                &[reg.bump],
            ],
            &reg_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if registry_acct.key != &expected_reg {
            return Err(ProgramError::InvalidAccountData);
        }
        let reg_programdata = Pubkey::create_program_address(
            &[reg_program.as_ref(), &[reg.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if reg.pool != master_acct.key.to_bytes()
            || reg.authority != master.verifier_policy.registry_authority
            || reg.policy_binding != master.verifier_policy.policy_binding
            || reg.registry_program != reg_program.to_bytes()
            || reg.loader_program != loader.to_bytes()
            || reg.programdata_address != reg_programdata.to_bytes()
            || !reg.is_immutable()
            || reg.is_paused()
        {
            return Err(ProgramError::InvalidAccountData);
        }

        let entry = {
            let ent_data = entry_acct.try_borrow_data()?;
            decode_verifier_registry_entry_v2(&ent_data)
                .map_err(|_| ProgramError::InvalidAccountData)?
        };
        let expected_entry = Pubkey::create_program_address(
            &[
                VERIFIER_ENTRY_V2_SEED,
                master_acct.key.as_ref(),
                &PROFILE_BINDING,
                &RELEASE_BINDING,
                &[entry.bump],
            ],
            &reg_program,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry_acct.key != &expected_entry {
            return Err(ProgramError::InvalidAccountData);
        }
        let ver_programdata = Pubkey::create_program_address(
            &[verifier_program.as_ref(), &[entry.programdata_bump]],
            &loader,
        )
        .map_err(|_| ProgramError::InvalidAccountData)?;
        if entry.pool != master_acct.key.to_bytes()
            || entry.policy_binding != AUDIT_POLICY_BINDING
            || entry.verifier_program != verifier_program.to_bytes()
            || entry.profile_binding != PROFILE_BINDING
            || entry.release_binding != RELEASE_BINDING
            || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
            || entry.loader_program != loader.to_bytes()
            || entry.programdata_address != ver_programdata.to_bytes()
            || entry.expected_upgrade_authority != [0u8; 32]
            || !entry.is_active_at(current_slot)
        {
            return Err(ProgramError::InvalidAccountData);
        }
        return Ok(());
    }

    // V1 registry branch (`r1_pool_adapter.rs:651-700`): ALWAYS enforced when IMMUTABLE_DEPLOYMENT is 0.
    let reg = {
        let reg_data = registry_acct.try_borrow_data()?;
        decode_verifier_registry_v1(&reg_data).map_err(|_| ProgramError::InvalidAccountData)?
    };
    let expected_reg = Pubkey::create_program_address(
        &[VERIFIER_REGISTRY_SEED, master_acct.key.as_ref(), &[reg.bump]],
        &reg_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if registry_acct.key != &expected_reg {
        return Err(ProgramError::InvalidAccountData);
    }
    if reg.pool != master_acct.key.to_bytes()
        || reg.authority != master.verifier_policy.registry_authority
        || reg.policy_binding != master.verifier_policy.policy_binding
        || !reg.is_immutable()
        || reg.is_paused()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let entry = {
        let ent_data = entry_acct.try_borrow_data()?;
        decode_verifier_registry_entry_v1(&ent_data)
            .map_err(|_| ProgramError::InvalidAccountData)?
    };
    let expected_entry = Pubkey::create_program_address(
        &[
            VERIFIER_ENTRY_SEED,
            master_acct.key.as_ref(),
            &PROFILE_BINDING,
            &RELEASE_BINDING,
            &[entry.bump],
        ],
        &reg_program,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if entry_acct.key != &expected_entry {
        return Err(ProgramError::InvalidAccountData);
    }
    if entry.pool != master_acct.key.to_bytes()
        || entry.policy_binding != AUDIT_POLICY_BINDING
        || entry.verifier_program != verifier_program.to_bytes()
        || entry.profile_binding != PROFILE_BINDING
        || entry.release_binding != RELEASE_BINDING
        || entry.statement_version != POOL_V1_PAIR_FOREST_TERMINAL_VERSION
        || !entry.is_active_at(current_slot)
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:735-758, 933-939`.
#[inline(never)]
fn auth_master_and_registry_w24(
    program_id: &Pubkey,
    pool_key: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_acct: &AccountInfo<'_>,
    registry_acct: &AccountInfo<'_>,
    entry_acct: &AccountInfo<'_>,
    current_slot: u64,
) -> Result<[u8; 32], ProgramError> {
    let master = Box::new({
        let master_data = master_acct.try_borrow_data()?;
        decode_pool_v1_pair_forest_master_v1(&master_data)
            .map_err(|_| ProgramError::InvalidAccountData)?
    });
    let expected_master = Pubkey::create_program_address(
        &[
            PAIR_FOREST_MASTER_SEED,
            master.identity.asset_mint.as_ref(),
            &[master.bump],
        ],
        pool_key,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if master.identity.pool != master_acct.key.to_bytes()
        || master.initialized_lane_mask != POOL_V1_PAIR_FOREST_ALL_LANES_MASK
        || expected_master != *master_acct.key
    {
        return Err(ProgramError::InvalidAccountData);
    }
    if req.payment.pool() != master.identity.pool
        || req.payment.deployment_domain() != master.identity.deployment_domain
        || req.payment.asset_id() != master.identity.asset_id
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    authenticate_registry_w24(
        program_id,
        pool_key,
        master_acct,
        &master,
        registry_acct,
        entry_acct,
        current_slot,
    )?;
    Ok(master.identity.deployment_domain)
}

/// Release reference: `r1_pool_adapter.rs:760-775`.
#[inline(never)]
fn check_checkpoint_w24(
    pool_key: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    deployment_domain: &[u8; 32],
    checkpoint_acct: &AccountInfo<'_>,
) -> ProgramResult {
    let ckpt = Box::new({
        let ckpt_data = checkpoint_acct.try_borrow_data()?;
        PairForestCheckpoint24::decode(&ckpt_data)
            .map_err(|_| ProgramError::InvalidAccountData)?
    });
    let expected_ckpt = Pubkey::create_program_address(
        &[
            PAIR_FOREST_CHECKPOINT_SEED,
            master_key.as_ref(),
            &ckpt.sequence.to_le_bytes(),
            &[ckpt.bump],
        ],
        pool_key,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if ckpt.master != master_key.to_bytes()
        || ckpt.deployment_domain != *deployment_domain
        || ckpt.sequence != req.checkpoint_sequence
        || ckpt.sequence != req.payment.anchor_sequence()
        || ckpt.global_root != req.payment.anchor_root()
        || expected_ckpt != *checkpoint_acct.key
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

/// Release reference: `r1_pool_adapter.rs:776-791`.
#[inline(never)]
fn decode_lane_boxed_w24(
    pool_key: &Pubkey,
    master_key: &Pubkey,
    output_lane: u8,
    lane_acct: &AccountInfo<'_>,
) -> Result<Box<PairForestLaneState24>, ProgramError> {
    let lane = Box::new({
        let lane_data = lane_acct.try_borrow_data()?;
        PairForestLaneState24::decode(&lane_data)
            .map_err(|_| ProgramError::InvalidAccountData)?
    });
    let expected_lane = Pubkey::create_program_address(
        &[
            PAIR_FOREST_LANE_SEED,
            master_key.as_ref(),
            &[output_lane],
            &[lane.bump],
        ],
        pool_key,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if lane.master != master_key.to_bytes()
        || lane.lane_id != output_lane
        || expected_lane != *lane_acct.key
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(lane)
}

/// Release reference: `r1_pool_adapter.rs:844-872`.
#[inline(never)]
fn decode_afterstate_boxed_w24(
    proof_data: &[u8],
) -> Result<Box<PairVerifiedAfterstate24>, ProgramError> {
    if proof_data.len() != TREE_STATE_24_BYTES + PROOF_BYTES_24
        || proof_data[TREE_STATE_24_BYTES + 8] != Variant::S2.tag()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let afterstate_bytes = &proof_data[..TREE_STATE_24_BYTES];
    let afterstate = Box::new(
        PairVerifiedAfterstate24::decode(afterstate_bytes)
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    if afterstate.encode().as_ref() != afterstate_bytes {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(afterstate)
}

/// Release reference: `r1_pool_adapter.rs:792-799, 922-949`.
#[inline(never)]
fn build_stmt_boxed_w24(
    pool_key: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    deployment_domain: &[u8; 32],
    lane_acct: &AccountInfo<'_>,
    proof_data: &[u8],
) -> Result<(Box<PairForestTerminalStatement24>, u64), ProgramError> {
    let lane = decode_lane_boxed_w24(pool_key, master_key, req.output_lane, lane_acct)?;
    let afterstate = decode_afterstate_boxed_w24(proof_data)?;
    let live_seq = lane.tree.next_leaf_index;
    if live_seq.checked_add(1) != Some(afterstate.next_pair_index) {
        return Err(ProgramError::InvalidAccountData);
    }
    let stmt = Box::new(PairForestTerminalStatement24 {
        payment: req.payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: master_key.to_bytes(),
                deployment_domain: *deployment_domain,
                sequence: live_seq,
                next_pair_index: live_seq,
                current_root: lane.tree.root,
                frontier: lane.tree.frontier,
            },
            candidate_afterstate: *afterstate,
            output_lane: req.output_lane,
            checkpoint_sequence: req.checkpoint_sequence,
        },
    });
    stmt.validate()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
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
/// Release reference: `r1_pool_adapter.rs:704-734, 952-990`.
#[inline(never)]
pub(super) fn process_w24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    data: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    if accounts.len() != 7 {
        return Err(if accounts.len() < 7 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let proof_acct = &accounts[0];
    let master_acct = &accounts[1];
    let checkpoint_acct = &accounts[2];
    let lane_acct = &accounts[3];
    let registry_acct = &accounts[4];
    let entry_acct = &accounts[5];
    let vcheck_acct = &accounts[6];

    if data.len() != TERMINAL_REQUEST_24_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    let req = Box::new(
        PairForestTerminalRequest24::decode(data)
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    if req.verifier_profile != PROFILE_BINDING
        || req.verifier_release != RELEASE_BINDING
        || req.pool != pool_program_id()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let expected_lane = pair_forest_output_lane_24(&req.payment.nullifier())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    if req.output_lane != expected_lane
        || req.payment.anchor_sequence() != req.checkpoint_sequence
    {
        return Err(ProgramError::InvalidInstructionData);
    }

    let pool_key = Pubkey::new_from_array(req.pool);
    require_readonly_buffer(proof_acct)?;
    require_verifier_checkpoint(vcheck_acct, program_id)?;
    require_readonly_account(master_acct, &pool_key)?;
    require_readonly_account(checkpoint_acct, &pool_key)?;
    require_readonly_account(lane_acct, &pool_key)?;
    require_distinct_accounts(&[
        proof_acct,
        master_acct,
        checkpoint_acct,
        lane_acct,
        registry_acct,
        entry_acct,
        vcheck_acct,
    ])?;

    let current_slot = Clock::get()?.slot;
    let deployment_domain = auth_master_and_registry_w24(
        program_id,
        &pool_key,
        &req,
        master_acct,
        registry_acct,
        entry_acct,
        current_slot,
    )?;
    check_checkpoint_w24(&pool_key, &req, master_acct.key, &deployment_domain, checkpoint_acct)?;

    let proof_data = proof_acct.try_borrow_data()?;
    let (stmt, live_seq) = build_stmt_boxed_w24(
        &pool_key,
        &req,
        master_acct.key,
        &deployment_domain,
        lane_acct,
        &proof_data,
    )?;

    f5w24_one_tx::verify_unobserved(
        &stmt,
        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],
        super::SolanaDigest,
    )
    .map_err(super::error)?;

    encode_result_w24(&req, live_seq, &stmt.transition.candidate_afterstate)
}
'''


PAIR_FOREST_W24_HARDENED_RS = r'''//! Hardened on-chain Pool settlement for width-24 native quintic F proofs (`ASQ24V01` / `ASR24V01`).
//!
//! Faithfully ports every identity, stored-bump PDA, circular root-history page append and
//! rollover, exact account count/uniqueness, payer/system-program, marker owner/prefunding,
//! native vault rent-exemption, SPL mint/account validation, and post-CPI exact SPL withdrawal
//! delta check from the release `pair_forest.rs`, `processor.rs`, `history.rs`, `nullifier.rs`,
//! and `vault.rs` paths.

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, root_history_location_24, terminal_result_binding_hash_24,
    IncrementalMerkleTree24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalResult24, PaymentPublic24,
    LANE_ACCOUNT_24_BYTES, PAIR_CAPACITY_24, ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY,
    ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES,
    ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_master_v1, PoolV1PairForestMasterV1,
    POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, encode_digest24_canonical, Digest24, POSEIDON24_DIGEST_BYTES,
};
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
#[allow(deprecated)]
use solana_program::system_instruction;
use solana_sdk_ids::system_program;

use crate::account_write::transfer_lamports_v1;
use crate::error::PoolV1ProgramError;
use crate::history::{
    page_bytes_are_zero, require_program_account, require_root_page_address_with_bump,
    RootPageHeaderV1,
};
use crate::pair_forest::{
    check_delivery_carrier_bytes_v1, POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    POOL_V1_PAIR_FOREST_LANE_SEED, POOL_V1_PAIR_FOREST_MASTER_SEED,
};
use crate::processor::{
    require_payer_and_system_program, require_token_program_account, require_unique_accounts,
};
use crate::registry::{
    authenticate_verifier_selection_v1, stored_bump_address_matches, VerifierSelectionV1,
};
use crate::vault::{
    exact_withdrawal_transfer_account_infos_v1, is_native_sol_identity_v1,
    plan_legacy_withdrawal_transfer_from_identity_v1,
    plan_native_withdrawal_transfer_from_identity_v1, validate_exact_withdrawal_delta_v1,
    LegacyWithdrawalTransferPlanV1, NativeWithdrawalTransferPlanV1, VaultBumpHintsV1,
    POOL_V1_VAULT_AUTHORITY_SEED,
};

pub const NULLIFIER_MARKER_24_SEED: &[u8] = b"pair_nullifier24";
pub const NULLIFIER_MARKER_24_MAGIC: &[u8; 8] = b"ASNF24V1";
pub const NULLIFIER_MARKER_24_BYTES: usize = 8 + POSEIDON24_DIGEST_BYTES; // 48
/// Bump hints: `[current_page_bump, next_page_bump, marker_bump, vault_auth_bump, vault_bump]`.
pub const W24_BUMP_HINTS_BYTES: usize = 5;
const VERIFIER_CHECKPOINT_BYTES: usize = 1_768;

const PAGE_POOL_OFFSET: usize = 8;
const PAGE_NUMBER_OFFSET: usize = 40;
const PAGE_FIRST_SEQUENCE_OFFSET: usize = 48;
const PAGE_FILLED_OFFSET: usize = 56;
const PAGE_ROOTS_OFFSET: usize = ROOT_PAGE_24_HEADER_BYTES; // 64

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
    if account.owner != program_id || account.data_len() != ROOT_PAGE_24_ACCOUNT_BYTES {
        return Ok(false);
    }
    let data = account.try_borrow_data()?;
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
    // Check retained current root matches lane.tree.root and is canonical.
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
    // Check unused tail bytes are all zero (`history.rs:209-212`).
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
    let data = page_acct.try_borrow_data()?;
    validate_root_page_24_bytes(
        &data,
        lane_acct.key,
        loc.page_number,
        lane.tree.next_leaf_index,
        &lane.tree.root,
    )
}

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
    let master_acct = &accounts[0];
    let ckpt_acct = &accounts[1];
    let lane_acct = &accounts[2];

    // Master account (`pair_forest.rs:514-540`)
    require_program_account(master_acct, program_id, false)?;
    if master_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let master = Box::new({
        let data = master_acct.try_borrow_data()?;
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

    // Output lane derivation (`pair_forest.rs:2048-2050`)
    let expected_lane_id = pair_forest_output_lane_24(&req.payment.nullifier())
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    if expected_lane_id != req.output_lane {
        return Err(PoolV1ProgramError::VerifierDispatchIdentityMismatch.into());
    }

    // Checkpoint account (`pair_forest.rs:2055-2059`)
    require_program_account(ckpt_acct, program_id, false)?;
    if ckpt_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let ckpt = Box::new({
        let data = ckpt_acct.try_borrow_data()?;
        PairForestCheckpoint24::decode(&data).map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
            master_acct.key.as_ref(),
            &ckpt.sequence.to_le_bytes(),
            &[ckpt.bump],
        ],
        program_id,
        ckpt_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    // Lane account (`pair_forest.rs:597-640`)
    require_program_account(lane_acct, program_id, true)?;
    if lane_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane = Box::new({
        let data = lane_acct.try_borrow_data()?;
        PairForestLaneState24::decode(&data).map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_acct.key.as_ref(),
            &[req.output_lane],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    // Identity cross-checks (`pair_forest.rs:2051-2075`)
    let pool = req.payment.pool();
    let deployment = req.payment.deployment_domain();
    let anchor_sequence = req.payment.anchor_sequence();
    let anchor_root = req.payment.anchor_root();
    let asset_id = req.payment.asset_id();
    let bad_withdrawal_dest = match req.payment {
        PaymentPublic24::Withdrawal(p) => p.destination_token_account == [0u8; 32],
        PaymentPublic24::PrivateTransfer(_) => false,
    };
    if pool != master_acct.key.to_bytes()
        || master.identity.pool != pool
        || deployment != master.identity.deployment_domain
        || asset_id != master.identity.asset_id
        || ckpt_acct.key.to_bytes() == [0u8; 32]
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
    Ok((master, lane))
}

/// Release reference: `nullifier.rs:231-258`.
#[inline(never)]
fn classify_marker_24(
    program_id: &Pubkey,
    marker_acct: &AccountInfo<'_>,
) -> Result<MarkerPrep24, ProgramError> {
    if marker_acct.executable || marker_acct.is_signer || !marker_acct.is_writable {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    if *marker_acct.owner == *program_id {
        let data = marker_acct.try_borrow_data()?;
        if data.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        if page_bytes_are_zero(&data) {
            Ok(MarkerPrep24::PopulateProgramOwnedZeroed)
        } else if &data[0..8] == NULLIFIER_MARKER_24_MAGIC
            && decode_digest24_canonical(data[8..48].try_into().unwrap()).is_ok()
        {
            Err(PoolV1ProgramError::NullifierAlreadyConsumed.into())
        } else {
            Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
        }
    } else if *marker_acct.owner == system_program::id() && marker_acct.data_is_empty() {
        Ok(MarkerPrep24::CreateOrAllocateSystemOwned)
    } else {
        Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into())
    }
}

/// Release reference: `processor.rs:627-657, 1202-1247`.
#[inline(never)]
fn prepare_marker_account_24<'info>(
    program_id: &Pubkey,
    master_key: &Pubkey,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    marker_bump: u8,
    payer: &AccountInfo<'info>,
    marker: &AccountInfo<'info>,
    system_program_acct: &AccountInfo<'info>,
    rent: &Rent,
) -> ProgramResult {
    if !stored_bump_address_matches(
        &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &[marker_bump],
        ],
        program_id,
        marker.key,
    ) || marker.key == master_key
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAddress.into());
    }
    let prep = classify_marker_24(program_id, marker)?;
    if prep == MarkerPrep24::CreateOrAllocateSystemOwned {
        let required_lamports = rent.minimum_balance(NULLIFIER_MARKER_24_BYTES).max(1);
        let account_lamports = marker.lamports();
        let infos = [
            payer.clone(),
            marker.clone(),
            system_program_acct.clone(),
        ];
        let bump = [marker_bump];
        let seeds: &[&[u8]] = &[
            NULLIFIER_MARKER_24_SEED,
            master_key.as_ref(),
            &nf_bytes[..32],
            &nf_bytes[32..40],
            &bump,
        ];
        if account_lamports == 0 {
            invoke_signed(
                &system_instruction::create_account(
                    payer.key,
                    marker.key,
                    required_lamports,
                    NULLIFIER_MARKER_24_BYTES as u64,
                    program_id,
                ),
                &infos,
                &[seeds],
            )?;
        } else {
            // Prefunded fresh PDA: top up any rent deficit, allocate, and assign (`processor.rs:639-657`).
            let deficit = required_lamports.saturating_sub(account_lamports);
            if deficit != 0 {
                invoke(
                    &system_instruction::transfer(payer.key, marker.key, deficit),
                    &infos,
                )?;
            }
            invoke_signed(
                &system_instruction::allocate(marker.key, NULLIFIER_MARKER_24_BYTES as u64),
                &infos,
                &[seeds],
            )?;
            invoke_signed(
                &system_instruction::assign(marker.key, program_id),
                &infos,
                &[seeds],
            )?;
        }
    }
    // Recheck post-creation / pre-existing marker (`processor.rs:1226-1246`).
    if classify_marker_24(program_id, marker)? != MarkerPrep24::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.lamports(), NULLIFIER_MARKER_24_BYTES)
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:3049-3052`.
fn fee_account_indices_w24(start: usize, withdrawal: bool) -> [usize; 5] {
    let shift = usize::from(withdrawal);
    [start, start + 1, start + 4 + shift, start + 2 + shift, start + 3 + shift]
}

/// Release reference: `pair_forest.rs:3055-3176, 3214-3280`, `vault.rs:505-725, 997-1061`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn plan_custody_transfers_w24(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    master_acct: &AccountInfo<'_>,
    master: &PoolV1PairForestMasterV1,
    req: &PairForestTerminalRequest24,
    token_start: usize,
    vault_hints: VaultBumpHintsV1,
    is_native: bool,
    rent: &Rent,
) -> Result<(Option<CustodyPlan24>, Option<CustodyPlan24>), ProgramError> {
    let withdrawal = matches!(req.payment, PaymentPublic24::Withdrawal(_));
    let fee = req.payment.fee_amount();
    let has_fee = fee > 0;
    if !withdrawal && !has_fee {
        if vault_hints.vault_authority != 0 || vault_hints.vault_token_account != 0 {
            return Err(ProgramError::InvalidInstructionData);
        }
        return Ok((None, None));
    }

    let wd_plan = if let PaymentPublic24::Withdrawal(p) = req.payment {
        if is_native {
            let plan = plan_native_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                &accounts[token_start],
                &accounts[token_start + 1],
                &Pubkey::new_from_array(p.destination_token_account),
                p.amount,
                Some(vault_hints),
                rent,
            )?;
            Some(CustodyPlan24::Native(plan))
        } else {
            let slice = &accounts[token_start..token_start + 5];
            require_token_program_account(&slice[4])?;
            let plan = plan_legacy_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                slice,
                &Pubkey::new_from_array(p.destination_token_account),
                p.amount,
                Some(vault_hints),
            )?;
            Some(CustodyPlan24::Spl(Box::new(plan)))
        }
    } else {
        None
    };

    let fee_plan = if has_fee {
        let payout = Pubkey::new_from_array(req.payment.fee_payout_token_account());
        let mut plan = if is_native {
            let vault_acct = &accounts[token_start];
            let payout_acct = &accounts[token_start + if withdrawal { 2 } else { 1 }];
            CustodyPlan24::Native(plan_native_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                vault_acct,
                payout_acct,
                &payout,
                fee,
                Some(vault_hints),
                rent,
            )?)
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
            CustodyPlan24::Spl(Box::new(plan_legacy_withdrawal_transfer_from_identity_v1(
                program_id,
                master_acct.key,
                &master.identity,
                &slice,
                &payout,
                fee,
                Some(vault_hints),
            )?))
        };
        // Adjust vault balance after withdrawal (`pair_forest.rs:3084-3115`)
        match (&wd_plan, &mut plan) {
            (Some(CustodyPlan24::Spl(w)), CustodyPlan24::Spl(f)) => {
                f.vault_before = f
                    .vault_before
                    .checked_sub(w.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
                f.vault_after = f
                    .vault_before
                    .checked_sub(f.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
            }
            (Some(CustodyPlan24::Native(w)), CustodyPlan24::Native(f)) => {
                f.vault_before = f
                    .vault_before
                    .checked_sub(w.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
                f.vault_after = f
                    .vault_before
                    .checked_sub(f.amount)
                    .ok_or(PoolV1ProgramError::InsufficientVaultFunds)?;
                if f.vault_after < rent.minimum_balance(0) {
                    return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
                }
            }
            _ => {}
        }
        Some(plan)
    } else {
        None
    };

    Ok((wd_plan, fee_plan))
}

/// Release reference: `pair_forest.rs:3283-3321`, `vault.rs:751-781`.
#[inline(never)]
fn settle_spl_plan_w24<'info>(
    master_acct: &AccountInfo<'info>,
    token_accounts: &[AccountInfo<'info>],
    plan: &LegacyWithdrawalTransferPlanV1,
) -> ProgramResult {
    let infos = exact_withdrawal_transfer_account_infos_v1(token_accounts)?;
    let bump = [plan.authority_bump];
    let seeds: &[&[u8]] = &[POOL_V1_VAULT_AUTHORITY_SEED, master_acct.key.as_ref(), &bump];
    invoke_signed(&plan.instruction, &infos, &[seeds])?;
    // Post-CPI exact SPL withdrawal delta check (`vault.rs:751-781`, `pair_forest.rs:3307-3312`)
    let vault_data = token_accounts[1].try_borrow_data()?;
    let dest_data = token_accounts[2].try_borrow_data()?;
    validate_exact_withdrawal_delta_v1(token_accounts, plan, &vault_data, &dest_data)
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

/// Release reference: `pair_forest.rs:2258-2300, 2935-3036`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn verify_return_and_write_state_w24(
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    lane: &PairForestLaneState24,
    ret_bytes: &[u8],
    page_mode: SpendPageMode24,
    nf_bytes: &[u8; POSEIDON24_DIGEST_BYTES],
    accounts: &[AccountInfo<'_>],
    marker_index: usize,
) -> ProgramResult {
    let result = Box::new(
        PairForestTerminalResult24::decode(ret_bytes)
            .map_err(|_| PoolV1ProgramError::InvalidVerifierReturnData)?,
    );
    let pay_bytes = req
        .payment
        .encode()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let live_seq = lane.tree.next_leaf_index;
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

    // 1. Write updated lane account
    let lane_acct = &accounts[2];
    {
        let mut ldata = lane_acct.try_borrow_mut_data()?;
        if ldata.len() != LANE_ACCOUNT_24_BYTES {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        ldata.copy_from_slice(&lane_after.encode());
    }

    // 2. Write circular root-history page (Genesis / SamePage append / Rollover)
    let next_root_bytes = encode_digest24_canonical(&result.afterstate.next_root);
    match page_mode {
        SpendPageMode24::Genesis => {
            let mut pdata = accounts[3].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            write_root_page_header_24(&mut pdata, lane_acct.key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(&lane.tree.root);
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            pdata[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES
                ..PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
        SpendPageMode24::SamePage(header) => {
            let mut pdata = accounts[3].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES
                || usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY
            {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let start = PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            pdata[start..start + POSEIDON24_DIGEST_BYTES].copy_from_slice(&next_root_bytes);
            pdata[PAGE_FILLED_OFFSET..58].copy_from_slice(&(header.filled + 1).to_le_bytes());
        }
        SpendPageMode24::Rollover {
            next_index,
            page_number,
        } => {
            let mut pdata = accounts[next_index].try_borrow_mut_data()?;
            if pdata.len() != ROOT_PAGE_24_ACCOUNT_BYTES {
                return Err(PoolV1ProgramError::InvalidFreshAccount.into());
            }
            write_root_page_header_24(
                &mut pdata,
                lane_acct.key,
                page_number,
                result.afterstate.next_pair_index,
                1,
            );
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
    }

    // 3. Write nullifier marker image
    {
        let mut mdata = accounts[marker_index].try_borrow_mut_data()?;
        if mdata.len() != NULLIFIER_MARKER_24_BYTES {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        mdata[0..8].copy_from_slice(NULLIFIER_MARKER_24_MAGIC);
        mdata[8..48].copy_from_slice(nf_bytes);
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
    let (current_page_bump, next_page_bump, marker_bump, vault_auth_bump, vault_bump) =
        (hints[0], hints[1], hints[2], hints[3], hints[4]);

    let req = Box::new(
        PairForestTerminalRequest24::decode(req_bytes)
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );

    // Stage 1: decode & authenticate master, checkpoint, lane, and identity bindings
    let (master, lane) = decode_and_validate_inputs_w24(program_id, accounts, &req)?;

    let withdrawal = matches!(req.payment, PaymentPublic24::Withdrawal(_));
    let has_fee = req.payment.fee_amount() > 0;
    let is_native = is_native_sol_identity_v1(&master.identity);

    // Stage 2: page layout, exact account count, global uniqueness, payer/system, carrier, marker, custody plan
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
    if *sysvar_acct.key != solana_sdk_ids::sysvar::instructions::ID
        || sysvar_acct.is_writable
        || sysvar_acct.is_signer
    {
        return Err(PoolV1ProgramError::InvalidInstructionsSysvar.into());
    }
    {
        let sys_data = sysvar_acct.try_borrow_data()?;
        check_delivery_carrier_bytes_v1(
            &sys_data,
            &program_id.to_bytes(),
            withdrawal,
            &req.payment.delivery_digest(),
        )?;
    }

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

    // Reserve/prepare nullifier marker (`pair_forest.rs:2839-2849`)
    let nf_bytes = encode_digest24_canonical(&req.payment.nullifier());
    prepare_marker_account_24(
        program_id,
        master_acct.key,
        &nf_bytes,
        marker_bump,
        payer_acct,
        marker_acct,
        system_acct,
        rent,
    )?;

    // Stage 3: authenticate verifier selection & accounts, invoke verifier CPI
    let _auth = authenticate_verifier_selection_v1(
        master_acct.key,
        &master.verifier_policy,
        &accounts[layout.registry_start..layout.registry_start + 2],
        VerifierSelectionV1 {
            verifier_program: verifier_acct.key.to_bytes(),
            profile_binding: req.verifier_profile,
            release_binding: req.verifier_release,
            statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        },
        current_slot,
    )?;
    if !verifier_acct.executable || verifier_acct.is_signer || verifier_acct.is_writable {
        return Err(PoolV1ProgramError::InvalidVerifierProgramAccount.into());
    }
    if proof_acct.is_signer || proof_acct.is_writable || proof_acct.executable {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }
    if vcheck_acct.owner != verifier_acct.key
        || vcheck_acct.is_writable
        || vcheck_acct.is_signer
        || vcheck_acct.executable
        || vcheck_acct.data_len() != VERIFIER_CHECKPOINT_BYTES
    {
        return Err(PoolV1ProgramError::InvalidVerifierProofAccount.into());
    }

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

    let (ret_prog, ret_bytes) =
        get_return_data().ok_or(PoolV1ProgramError::InvalidVerifierReturnData)?;
    if ret_prog != *verifier_acct.key {
        return Err(PoolV1ProgramError::InvalidVerifierReturnData.into());
    }

    // Stage 4: settle custody transfers + post-CPI exact SPL delta checks BEFORE state writes
    settle_custody_w24(
        accounts,
        master_acct,
        layout.token_start,
        withdrawal,
        wd_plan,
        fee_plan,
    )?;

    // Stage 5: authenticate return data & commit lane, root-history page, and nullifier marker
    verify_return_and_write_state_w24(
        &req,
        master_acct.key,
        &lane,
        &ret_bytes,
        layout.page,
        &nf_bytes,
        accounts,
        layout.marker_index,
    )?;

    set_return_data(&ret_bytes);
    Ok(())
}
'''


def patch_matrix_rs(path: Path) -> None:
    s = path.read_text()
    # Add root page helper + fix snapshot.pool / payment.pool = master_key + ckpt.bump + 5-byte hints
    s = rep_once(
        s,
        "use aspis_statement::pool_v1::f5w24_types::{\n"
        "    pair_forest_output_lane_24, terminal_result_binding_hash_24, IncrementalMerkleTree24,\n"
        "    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,\n"
        "    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,\n"
        "    PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24,\n"
        "    WithdrawalPublic24,\n"
        "};",
        "use aspis_statement::pool_v1::f5w24_types::{\n"
        "    pair_forest_output_lane_24, terminal_result_binding_hash_24, IncrementalMerkleTree24,\n"
        "    OutputNoteWitness24, PairForestCheckpoint24, PairForestLaneState24,\n"
        "    PairForestTerminalRequest24, PairForestTerminalResult24, PairInputNoteWitness24,\n"
        "    PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24,\n"
        "    WithdrawalPublic24, ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY_LOG2,\n"
        "    ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES, ROOT_PAGE_24_MAGIC,\n"
        "    ROOT_PAGE_24_VERSION,\n"
        "};",
    )
    s = rep_once(
        s,
        "    let (ckpt_key, _) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);",
        "    let (ckpt_key, ckpt_bump) = pool_v1_pair_forest_checkpoint_address(&POOL, &master_key, 1);",
    )
    s = rep_once(
        s,
        "    // Output lane live snapshot (5 existing leaves)\n"
        "    let mut live_tree = IncrementalMerkleTree24::empty();\n"
        "    for _ in 0..5 {\n"
        "        let d = rng.digest24();\n"
        "        live_tree = live_tree.append_one(d).map_err(|_| anyhow!(\"live\"))?.0;\n"
        "    }\n"
        "    let snapshot = PairLiveSnapshot24 {\n"
        "        pool: POOL.to_bytes(),",
        "    // Output lane live snapshot (5 existing leaves, retaining roots 0..=5 in page 0)\n"
        "    let mut live_tree = IncrementalMerkleTree24::empty();\n"
        "    let mut retained_roots = vec![live_tree.root];\n"
        "    for _ in 0..5 {\n"
        "        let d = rng.digest24();\n"
        "        live_tree = live_tree.append_one(d).map_err(|_| anyhow!(\"live\"))?.0;\n"
        "        retained_roots.push(live_tree.root);\n"
        "    }\n"
        "    let mut page_data = vec![0u8; ROOT_PAGE_24_ACCOUNT_BYTES];\n"
        "    page_data[..4].copy_from_slice(&ROOT_PAGE_24_MAGIC);\n"
        "    page_data[4] = ROOT_PAGE_24_VERSION;\n"
        "    page_data[5] = ROOT_PAGE_24_CAPACITY_LOG2;\n"
        "    page_data[6] = ROOT_PAGE_24_DIGEST_VER;\n"
        "    page_data[8..40].copy_from_slice(lane_key.as_ref());\n"
        "    page_data[40..48].copy_from_slice(&0u64.to_le_bytes());\n"
        "    page_data[48..56].copy_from_slice(&0u64.to_le_bytes());\n"
        "    page_data[56..58].copy_from_slice(&(retained_roots.len() as u16).to_le_bytes());\n"
        "    for (slot, root) in retained_roots.iter().enumerate() {\n"
        "        let start = ROOT_PAGE_24_HEADER_BYTES + slot * 40;\n"
        "        page_data[start..start + 40].copy_from_slice(&encode_digest24_canonical(root));\n"
        "    }\n"
        "    let snapshot = PairLiveSnapshot24 {\n"
        "        pool: master_key.to_bytes(),",
    )
    s = rep_once(
        s,
        "        let pub_w = WithdrawalPublic24 {\n"
        "            pool: POOL.to_bytes(),",
        "        let pub_w = WithdrawalPublic24 {\n"
        "            pool: master_key.to_bytes(),",
    )
    s = rep_once(
        s,
        "        let pub_t = PrivateTransferPublic24 {\n"
        "            pool: POOL.to_bytes(),",
        "        let pub_t = PrivateTransferPublic24 {\n"
        "            pool: master_key.to_bytes(),",
    )
    s = rep_once(
        s,
        "    let ckpt = PairForestCheckpoint24 {\n"
        "        master: master_key.to_bytes(),\n"
        "        deployment_domain: DOMAIN,\n"
        "        sequence: 1,\n"
        "        global_root,\n"
        "        lane_sequences: [1; 8],\n"
        "    };",
        "    let ckpt = PairForestCheckpoint24 {\n"
        "        master: master_key.to_bytes(),\n"
        "        deployment_domain: DOMAIN,\n"
        "        sequence: 1,\n"
        "        global_root,\n"
        "        lane_sequences: [1; 8],\n"
        "        bump: ckpt_bump,\n"
        "    };",
    )
    s = rep_once(
        s,
        "    put(&mut s, page_key, POOL, vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES])?;",
        "    put(&mut s, page_key, POOL, page_data)?;",
    )
    s = rep_once(
        s,
        "    let (vault_key, _) = if native {\n"
        "        pool_v1_native_vault_address(&POOL, &master_key)\n"
        "    } else {\n"
        "        pool_v1_vault_token_account_address(&POOL, &master_key)\n"
        "    };\n"
        "    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);",
        "    let (vault_key, vault_bump) = if native {\n"
        "        pool_v1_native_vault_address(&POOL, &master_key)\n"
        "    } else {\n"
        "        pool_v1_vault_token_account_address(&POOL, &master_key)\n"
        "    };\n"
        "    let (auth_key, vault_auth_bump) = pool_v1_vault_authority_address(&POOL, &master_key);\n"
        "    let has_custody = withdrawal || fee > 0;\n"
        "    let hint_vault_auth = if !native && has_custody { vault_auth_bump } else { 0 };\n"
        "    let hint_vault = if has_custody { vault_bump } else { 0 };",
    )
    s = rep_once(
        s,
        "    ix_data.extend_from_slice(&[lane_bump, page_bump, marker_bump, vault_auth_bump]);",
        "    ix_data.extend_from_slice(&[page_bump, 0u8, marker_bump, hint_vault_auth, hint_vault]);",
    )
    # Also verify root-history page was updated cleanly (filled == 7, slot 6 == next_root)
    s = rep_once(
        s,
        "    ensure!(lane_after.tree.next_leaf_index == stmt.transition.candidate_afterstate.next_pair_index);",
        "    ensure!(lane_after.tree.next_leaf_index == stmt.transition.candidate_afterstate.next_pair_index);\n"
        "    let page_after = s.get_account(&address(page_key)).unwrap().data;\n"
        "    let filled_after = u16::from_le_bytes(page_after[56..58].try_into().unwrap());\n"
        "    ensure!(filled_after == 7, \"{case_name}: expected root page filled=7, got {filled_after}\");\n"
        "    let slot6 = &page_after[ROOT_PAGE_24_HEADER_BYTES + 6 * 40..ROOT_PAGE_24_HEADER_BYTES + 7 * 40];\n"
        "    ensure!(slot6 == &encode_digest24_canonical(&stmt.transition.candidate_afterstate.next_root));",
    )
    path.write_text(s)


def main() -> None:
    # 1. Patch f5w24_types.rs
    types_path = Path("crates/aspis-statement/src/pool_v1/f5w24_types.rs")
    ts = types_path.read_text()
    for old, new in TYPES_PATCHES:
        ts = rep_once(ts, old, new)
    types_path.write_text(ts)

    # 2. Replace r1_pool_adapter_w24.rs with hardened version
    Path("programs/r1-cost-probe/src/r1_pool_adapter_w24.rs").write_text(
        R1_POOL_ADAPTER_W24_HARDENED_RS
    )

    # 3. Replace pair_forest_w24.rs with hardened version
    Path("programs/aspis-pool/src/pair_forest_w24.rs").write_text(
        PAIR_FOREST_W24_HARDENED_RS
    )

    # 4. Update f5w24_matrix.rs if stage/ exists
    matrix_path = Path("stage/proofs/emission/r1-cost-probe/src/bin/f5w24_matrix.rs")
    if matrix_path.exists():
        patch_matrix_rs(matrix_path)

    print("Applied f5h_settlement.py cleanly.")


if __name__ == "__main__":
    main()

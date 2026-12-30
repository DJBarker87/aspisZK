//! Hardened on-chain SBF v3 adapter for width-24 native quintic F proofs (`ASQ24V01` -> `ASR24V01`).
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
use aspis_r1_cost_probe::f5w24_verify::CanonicalPublicSlices;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24,
    LANE_HEADER_24_BYTES, PAIR_CAPACITY_24, PAYMENT_STATEMENT_24_BYTES,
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

// V2-PIN-9 branchless modular-reduction deployment bindings (isolated from V2-PIN-1..8).
#[cfg(not(feature = "private-leaf-salts"))]
const PROFILE_BINDING: [u8; 32] = [
    0xe4, 0xcc, 0x0b, 0x1c, 0xcf, 0x2e, 0x44, 0x60, 0xdd, 0x51, 0xc4, 0xb5, 0x7c, 0xcd, 0xca, 0xc2,
    0xa5, 0xdb, 0xf7, 0x39, 0x8b, 0xb6, 0x6d, 0x55, 0xd2, 0x51, 0xb0, 0x97, 0x3d, 0xe6, 0xb5, 0x3b,
];
#[cfg(not(feature = "private-leaf-salts"))]
const RELEASE_BINDING: [u8; 32] = [
    0x0c, 0xf5, 0x00, 0x19, 0xa9, 0x76, 0xb4, 0xba, 0x83, 0x8d, 0x1e, 0xea, 0xd3, 0xbe, 0x63, 0xc7,
    0xc2, 0x0d, 0x61, 0x92, 0x9f, 0x27, 0x25, 0x0f, 0xd9, 0x43, 0x74, 0xc3, 0x9d, 0x17, 0x63, 0x77,
];
#[cfg(feature = "private-leaf-salts")]
const PROFILE_BINDING: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
#[cfg(feature = "private-leaf-salts")]
const RELEASE_BINDING: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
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
    if *accounts[0].key == *accounts[1].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[0].key == *accounts[2].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[1].key == *accounts[2].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[0].key == *accounts[3].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[1].key == *accounts[3].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[2].key == *accounts[3].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[0].key == *accounts[4].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[1].key == *accounts[4].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[2].key == *accounts[4].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[3].key == *accounts[4].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[0].key == *accounts[5].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[1].key == *accounts[5].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[2].key == *accounts[5].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[3].key == *accounts[5].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[4].key == *accounts[5].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[0].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[1].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[2].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[3].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[4].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
    if *accounts[5].key == *accounts[6].key { return Err(ProgramError::InvalidArgument); }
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
        return authenticate_immutable(verifier_program, master_acct, master,
            registry_acct, entry_acct, current_slot, reg_program);
    }

    // V1 registry branch (`r1_pool_adapter.rs:651-700`): ALWAYS enforced when IMMUTABLE_DEPLOYMENT is 0.
    let reg = {
        let reg_data = match registry_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
        let ent_data = match entry_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
        let master_data = match master_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
        let ckpt_data = match checkpoint_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
    lane_data: &[u8],
) -> Result<Box<PairForestLaneState24>, ProgramError> {
    let lane = Box::new(
        PairForestLaneState24::decode(lane_data).map_err(|_| ProgramError::InvalidAccountData)?,
    );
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
/// `PairVerifiedAfterstate24::decode` checks length, canonical `< P` limbs, and
/// `IncrementalMerkleTree24::validate`, forming an exact bijection on 848 bytes.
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
    lane_data: &[u8],
    proof_data: &[u8],
) -> Result<(Box<PairForestTerminalStatement24>, u64), ProgramError> {
    let lane = decode_lane_boxed_w24(pool_key, master_key, req.output_lane, lane_acct, lane_data)?;
    let afterstate = decode_afterstate_boxed_w24(proof_data)?;
    let live_seq = lane.tree.next_leaf_index;
    if live_seq >= PAIR_CAPACITY_24 || live_seq.checked_add(1) != Some(afterstate.next_pair_index) {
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
    Ok((stmt, live_seq))
}

#[inline(never)]
fn encode_result_w24(
    req: &PairForestTerminalRequest24,
    live_seq: u64,
    pay_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES],
    afterstate_bytes: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    let binding_hash = binding_24(
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        pay_bytes,
    );
    let mut out = vec![0u8; TERMINAL_RESULT_24_BYTES];
    out[0..8].copy_from_slice(aspis_statement::pool_v1::f5w24_types::MAGIC_RESULT_24);
    out[8..40].copy_from_slice(&binding_hash);
    out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(afterstate_bytes);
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

    let proof_data = match proof_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
    let lane_data = match lane_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
    let (stmt, live_seq) = build_stmt_boxed_w24(
        &pool_key,
        &req,
        master_acct.key,
        &deployment_domain,
        lane_acct,
        &lane_data,
        &proof_data,
    )?;

    let pay_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES] = data[113..113 + PAYMENT_STATEMENT_24_BYTES]
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let live_tree_bytes = &lane_data[LANE_HEADER_24_BYTES..];
    let afterstate_bytes = &proof_data[..TREE_STATE_24_BYTES];
    let slices = CanonicalPublicSlices {
        pay_bytes,
        live_tree_bytes,
        afterstate_bytes,
    };

    f5w24_one_tx::verify_unobserved_with_slices(
        &stmt,
        Some(slices),
        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],
        super::SolanaDigest,
    )
    .map_err(super::error)?;

    encode_result_w24(&req, live_seq, pay_bytes, afterstate_bytes)
}

fn binding_24(
    profile: &[u8; 32],
    release: &[u8; 32],
    pool: &[u8; 32],
    domain: &[u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    live_sequence: u64,
    payment_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES],
) -> [u8; 32] {
    sol_hash(&[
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
}

#[inline(always)]
fn authenticate_immutable(
    verifier_program: &Pubkey,
    master_acct: &AccountInfo<'_>,
    master: &PoolV1PairForestMasterV1,
    registry_acct: &AccountInfo<'_>,
    entry_acct: &AccountInfo<'_>,
    current_slot: u64,
    reg_program: Pubkey,
) -> ProgramResult {
        let loader = bpf_loader_upgradeable::id();
        let reg = {
            let reg_data = match registry_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
            let ent_data = match entry_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };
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
        Ok(())
}

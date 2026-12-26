#!/usr/bin/env python3
"""Overlay D1 for Aspis V2 width-24 (F5H-A2T) real-RPC pool lifecycle:
adds `AS2I` (initialize), `AS2D` (deposit), and `AS2C` (checkpoint) to
`programs/aspis-pool/src/pair_forest_w24.rs` and dispatches them in
`programs/aspis-pool/src/processor.rs`.

Applies cleanly on top of the F5H-A2T (`prepare_arity.sh <dir> a2t`) source tree.
Leaves `ASQ2` (terminal spend), the verifier (`r1-cost-probe`), and all V1
(`AS8I`, `AS8D`, `AS8C`, `ASQ8`) paths untouched.

Every check of the corresponding release `pair_forest.rs` handlers (`AS8I`,
`AS8D`, `AS8C`) is ported with explicit `pair_forest.rs:line` citations.
"""
from pathlib import Path

W24_LIFECYCLE_RS = r'''

// ============================================================================
// Width-24 Pool Lifecycle Instructions: AS2I (initialize), AS2D (deposit), AS2C (checkpoint)
// Ported with full check parity from release `programs/aspis-pool/src/pair_forest.rs`.
// ============================================================================

pub const POOL_V24_INITIALIZE_MAGIC: [u8; 4] = *b"AS2I";
pub const POOL_V24_DEPOSIT_MAGIC: [u8; 4] = *b"AS2D";
pub const POOL_V24_CHECKPOINT_MAGIC: [u8; 4] = *b"AS2C";
pub const POOL_V24_DEPOSIT_INSTRUCTION_BYTES: usize = 92;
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

/// Encode a width-24 initialize instruction (184 bytes, magic `AS2I`, digest version 24).
pub fn encode_pair_forest_initialize_w24_instruction(
    initialization: &crate::state::PoolInitializationV1,
) -> Result<[u8; crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_BYTES], crate::instruction::PoolInstructionFormatErrorV1> {
    let mut out = crate::instruction::encode_initialize_instruction_v1(initialization)?;
    out[..4].copy_from_slice(&POOL_V24_INITIALIZE_MAGIC);
    out[5] = aspis_statement::pool_v1::f5w24_types::LANE_COUNT_24 as u8;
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
        || bytes[5] != aspis_statement::pool_v1::f5w24_types::LANE_COUNT_24 as u8
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut legacy = [0u8; crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_BYTES];
    legacy.copy_from_slice(bytes);
    legacy[..4].copy_from_slice(&crate::instruction::POOL_V1_INITIALIZE_INSTRUCTION_MAGIC);
    legacy[5..8].fill(0);
    crate::instruction::decode_initialize_instruction_v1(&legacy).map_err(Into::into)
}

/// Encode a width-24 deposit instruction (92 bytes, magic `AS2D`).
pub fn encode_pair_forest_deposit_w24_instruction(
    owner_key: &Digest24,
    salt: &Digest24,
    amount: u32,
) -> Result<[u8; POOL_V24_DEPOSIT_INSTRUCTION_BYTES], ProgramError> {
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut out = [0u8; POOL_V24_DEPOSIT_INSTRUCTION_BYTES];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_MAGIC);
    out[4] = crate::instruction::POOL_V1_INSTRUCTION_VERSION;
    out[5] = 0;
    out[6] = ROOT_PAGE_24_DIGEST_VER;
    out[7] = 0;
    out[8..48].copy_from_slice(&encode_digest24_canonical(owner_key));
    out[48..88].copy_from_slice(&encode_digest24_canonical(salt));
    out[88..92].copy_from_slice(&amount.to_le_bytes());
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestDepositW24Request {
    pub owner_key: Digest24,
    pub salt: Digest24,
    pub amount: u32,
}

/// Decode `AS2D` deposit instruction (`pair_forest.rs:335-339`, `deposit_transport.rs`).
pub fn decode_pair_forest_deposit_w24_instruction(
    bytes: &[u8],
) -> Result<PairForestDepositW24Request, ProgramError> {
    if bytes.len() != POOL_V24_DEPOSIT_INSTRUCTION_BYTES
        || bytes[0..4] != POOL_V24_DEPOSIT_MAGIC[..]
        || bytes[4] != crate::instruction::POOL_V1_INSTRUCTION_VERSION
        || bytes[5] != 0
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owner_key = decode_digest24_canonical(bytes[8..48].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let salt = decode_digest24_canonical(bytes[48..88].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u32::from_le_bytes(bytes[88..92].try_into().unwrap());
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(ProgramError::InvalidInstructionData);
    }
    Ok(PairForestDepositW24Request {
        owner_key,
        salt,
        amount,
    })
}

/// Encode `AS2C` checkpoint instruction (8 bytes).
pub fn encode_pair_forest_checkpoint_w24_instruction() -> [u8; POOL_V24_CHECKPOINT_INSTRUCTION_BYTES] {
    [
        POOL_V24_CHECKPOINT_MAGIC[0],
        POOL_V24_CHECKPOINT_MAGIC[1],
        POOL_V24_CHECKPOINT_MAGIC[2],
        POOL_V24_CHECKPOINT_MAGIC[3],
        crate::instruction::POOL_V1_INSTRUCTION_VERSION,
        aspis_statement::pool_v1::f5w24_types::LANE_COUNT_24 as u8,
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

/// Shared fresh-PDA creator (zero-lamport `CreateAccount` or prefunded `Transfer+Allocate+Assign`),
/// followed by post-creation zeroed + rent-exempt verification (`processor.rs:585-657`, `pair_forest.rs:458-485`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn create_and_verify_zeroed_pda_w24<'info>(
    program_id: &Pubkey,
    payer: &AccountInfo<'info>,
    target: &AccountInfo<'info>,
    system_program_acct: &AccountInfo<'info>,
    exact_bytes: usize,
    signer_seeds: &[&[u8]],
    prep: crate::processor::FreshPdaPreparationV1,
    rent: &Rent,
) -> ProgramResult {
    if prep == crate::processor::FreshPdaPreparationV1::CreateOrAllocateSystemOwned {
        if *target.owner != system_program::id() || !target.data_is_empty() {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        let required_lamports = rent.minimum_balance(exact_bytes).max(1);
        let account_lamports = target.lamports();
        let infos = [payer.clone(), target.clone(), system_program_acct.clone()];
        if account_lamports == 0 {
            invoke_signed(
                &system_instruction::create_account(
                    payer.key,
                    target.key,
                    required_lamports,
                    exact_bytes as u64,
                    program_id,
                ),
                &infos,
                &[signer_seeds],
            )?;
        } else {
            let deficit = required_lamports.saturating_sub(account_lamports);
            if deficit != 0 {
                invoke(
                    &system_instruction::transfer(payer.key, target.key, deficit),
                    &infos,
                )?;
            }
            invoke_signed(
                &system_instruction::allocate(target.key, exact_bytes as u64),
                &infos,
                &[signer_seeds],
            )?;
            invoke_signed(
                &system_instruction::assign(target.key, program_id),
                &infos,
                &[signer_seeds],
            )?;
        }
    }
    // Post-creation / pre-existing zeroed + rent-exempt recheck (`pair_forest.rs:458-485`)
    require_program_account(target, program_id, true)?;
    if target.is_signer || !rent.is_exempt(target.lamports(), exact_bytes) {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    let data = target.try_borrow_data()?;
    if data.len() != exact_bytes || !page_bytes_are_zero(&data) {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    Ok(())
}

/// Release reference: `pair_forest.rs:430-456`.
#[inline(never)]
fn require_forest_mint_account_w24(
    initialization: &crate::state::PoolInitializationV1,
    mint: &AccountInfo<'_>,
) -> ProgramResult {
    if mint.key.to_bytes() != initialization.asset_mint
        || initialization.token_program != crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
        || *mint.owner != crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID
        || mint.executable
        || mint.is_signer
        || mint.is_writable
        || mint.data_len() != crate::vault::LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES
    {
        return Err(PoolV1ProgramError::InvalidMint.into());
    }
    let data = mint.try_borrow_data()?;
    let parsed = crate::vault::parse_legacy_mint_v1(&data)?;
    crate::vault::value_to_base_units_v1(aspis_statement::VALUE_LIMIT - 1, parsed.decimals)?;
    Ok(())
}

/// Release reference: `pair_forest.rs:3524-3960` (`AS8I`).
///
/// Accounts (SPL, 14): `[master, lane_0..7, mint, vault_token, token_program, payer, system_program]`.
/// Accounts (Native, 12): `[master, lane_0..7, native_vault, payer, system_program]`.
#[inline(never)]
pub(crate) fn process_pair_forest_initialize_w24<'info, R: crate::processor::PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let init = Box::new(decode_pair_forest_initialize_w24_instruction(instruction_data)?);
    let is_native = crate::vault::is_native_sol_initialization_v1(&init.asset_mint, &init.token_program);
    let expected_accounts = if is_native { W24_INIT_NATIVE_ACCOUNTS } else { W24_INIT_SPL_ACCOUNTS };
    // Exact account count and global key uniqueness (`pair_forest.rs:3541-3542, 3585-3586`)
    require_exact_account_count(accounts, expected_accounts)?;
    require_unique_accounts(accounts)?;

    let (payer_idx, sys_idx, vault_idx) = if is_native { (10, 11, 9) } else { (12, 13, 10) };
    let payer = &accounts[payer_idx];
    let system_acct = &accounts[sys_idx];
    // Payer and System program checks (`pair_forest.rs:3548, 3589`)
    require_payer_and_system_program(payer, system_acct)?;

    let asset_mint_key = if is_native {
        crate::vault::NATIVE_SOL_ASSET_MINT
    } else {
        let mint = &accounts[9];
        let token_prog = &accounts[11];
        // Token program & legacy SPL mint checks (`pair_forest.rs:3549-3550`)
        require_token_program_account(token_prog)?;
        require_forest_mint_account_w24(&init, mint)?;
        *mint.key
    };

    // Plan master, vault, and 8 lane PDAs (`pair_forest.rs:3614-3672, 3831-3905`)
    let (expected_master, master_bump) =
        crate::pair_forest::pool_v1_pair_forest_master_address(program_id, &asset_mint_key);
    let master_prep = crate::processor::plan_fresh_program_pda(
        &accounts[0],
        program_id,
        &expected_master,
        aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    )?;
    let vault_prep = if is_native {
        crate::processor::plan_native_vault_initialization(
            program_id,
            &expected_master,
            &accounts[vault_idx],
            rent,
        )?
    } else {
        crate::processor::plan_vault_initialization(
            program_id,
            &expected_master,
            &asset_mint_key,
            &accounts[vault_idx],
        )?
    };

    let mut lane_preps = [crate::processor::FreshPdaPreparationV1::ProgramOwnedZeroed; 8];
    let mut lane_bumps = [0u8; 8];
    for i in 0..8usize {
        let (expected_lane, bump) =
            crate::pair_forest::pool_v1_pair_forest_lane_address(program_id, &expected_master, i as u8)?;
        lane_preps[i] = crate::processor::plan_fresh_program_pda(
            &accounts[1 + i],
            program_id,
            &expected_lane,
            LANE_ACCOUNT_24_BYTES,
        )?;
        lane_bumps[i] = bump;
    }

    // Freeze master image before any CPI (`pair_forest.rs:3557, 3595`)
    let master_state = PoolV1PairForestMasterV1 {
        bump: master_bump,
        initialized_lane_mask: aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
        has_checkpoint: false,
        next_checkpoint_sequence: 0,
        identity: aspis_statement::pool_v1::PoolIdentityV1 {
            pool: expected_master.to_bytes(),
            asset_mint: init.asset_mint,
            token_program: init.token_program,
            deployment_domain: init.deployment_domain,
            asset_id: init.asset_id,
        },
        verifier_policy: init.verifier_policy,
        last_checkpoint_lane_sequences: [0u64; 8],
    };
    let master_image = aspis_statement::pool_v1::encode_pool_v1_pair_forest_master_v1(&master_state)
        .map_err(|_| PoolV1ProgramError::InvalidAccountType)?;

    // Create & verify master PDA
    let mb = [master_bump];
    let asset_bytes = asset_mint_key.to_bytes();
    create_and_verify_zeroed_pda_w24(
        program_id,
        payer,
        &accounts[0],
        system_acct,
        aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
        &[POOL_V1_PAIR_FOREST_MASTER_SEED, &asset_bytes, &mb],
        master_prep,
        rent,
    )?;

    // Create & verify all 8 width-24 lane PDAs (848 B each)
    for i in 0..8usize {
        let lid = [i as u8];
        let lb = [lane_bumps[i]];
        create_and_verify_zeroed_pda_w24(
            program_id,
            payer,
            &accounts[1 + i],
            system_acct,
            LANE_ACCOUNT_24_BYTES,
            &[POOL_V1_PAIR_FOREST_LANE_SEED, expected_master.as_ref(), &lid, &lb],
            lane_preps[i],
            rent,
        )?;
    }

    // Create & initialize native or SPL vault (`pair_forest.rs:3740-3753, 3960+`)
    let payer_owner = *payer.owner;
    if is_native {
        crate::processor::initialize_native_vault_account(
            runtime,
            program_id,
            &expected_master,
            &accounts[vault_idx],
            payer,
            &payer_owner,
            system_acct,
            vault_prep,
            rent,
        )?;
    } else {
        crate::processor::initialize_vault_account(
            runtime,
            program_id,
            &expected_master,
            &accounts[9],
            &accounts[vault_idx],
            &accounts[11],
            payer,
            &payer_owner,
            system_acct,
            vault_prep,
        )?;
    }

    // Write master and 8 genesis width-24 lane images
    {
        let mut mdata = accounts[0].try_borrow_mut_data()?;
        mdata.copy_from_slice(&master_image);
    }
    let empty_tree = Box::new(IncrementalMerkleTree24::empty());
    for i in 0..8usize {
        let lane_state = Box::new(PairForestLaneState24 {
            master: expected_master.to_bytes(),
            lane_id: i as u8,
            bump: lane_bumps[i],
            tree: *empty_tree,
        });
        let encoded = lane_state.encode();
        let mut ldata = accounts[1 + i].try_borrow_mut_data()?;
        ldata.copy_from_slice(&encoded);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum DepositPageMode24 {
    FreshGenesis {
        prep: crate::processor::FreshPdaPreparationV1,
        bump: u8,
    },
    SamePage {
        header: RootPageHeaderV1,
    },
    FreshRollover {
        prep: crate::processor::FreshPdaPreparationV1,
        next_page_number: u64,
        bump: u8,
    },
}

/// Helper to encode & write updated lane + root page in its own SBF stack frame.
#[inline(never)]
fn write_deposit_state_w24(
    accounts: &[AccountInfo<'_>],
    master_key: &Pubkey,
    lane_id: u8,
    lane_bump: u8,
    old_root: &Digest24,
    next_tree: &IncrementalMerkleTree24,
    mode: DepositPageMode24,
    writable_page_idx: usize,
) -> ProgramResult {
    let lane_acct = &accounts[1];
    let lane_after = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id,
        bump: lane_bump,
        tree: *next_tree,
    });
    {
        let encoded = Box::new(lane_after.encode());
        let mut ldata = lane_acct.try_borrow_mut_data()?;
        if ldata.len() != LANE_ACCOUNT_24_BYTES {
            return Err(PoolV1ProgramError::InvalidAccountType.into());
        }
        ldata.copy_from_slice(&*encoded);
    }
    let next_root_bytes = encode_digest24_canonical(&next_tree.root);
    let next_seq = next_tree.next_leaf_index;
    match mode {
        DepositPageMode24::FreshGenesis { .. } => {
            let mut pdata = accounts[writable_page_idx].try_borrow_mut_data()?;
            write_root_page_header_24(&mut pdata, lane_acct.key, 0, 0, 2);
            let old_root_bytes = encode_digest24_canonical(old_root);
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&old_root_bytes);
            pdata[PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES
                ..PAGE_ROOTS_OFFSET + 2 * POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
        DepositPageMode24::SamePage { header } => {
            let mut pdata = accounts[writable_page_idx].try_borrow_mut_data()?;
            if usize::from(header.filled) >= ROOT_PAGE_24_CAPACITY {
                return Err(PoolV1ProgramError::InvalidAccountType.into());
            }
            let start = PAGE_ROOTS_OFFSET + usize::from(header.filled) * POSEIDON24_DIGEST_BYTES;
            pdata[start..start + POSEIDON24_DIGEST_BYTES].copy_from_slice(&next_root_bytes);
            pdata[PAGE_FILLED_OFFSET..58].copy_from_slice(&(header.filled + 1).to_le_bytes());
        }
        DepositPageMode24::FreshRollover { next_page_number, .. } => {
            let mut pdata = accounts[writable_page_idx].try_borrow_mut_data()?;
            write_root_page_header_24(&mut pdata, lane_acct.key, next_page_number, next_seq, 1);
            pdata[PAGE_ROOTS_OFFSET..PAGE_ROOTS_OFFSET + POSEIDON24_DIGEST_BYTES]
                .copy_from_slice(&next_root_bytes);
        }
    }
    Ok(())
}

/// Helper to compute deposit append in its own SBF stack frame.
#[inline(never)]
fn compute_deposit_append_w24(
    tree: &IncrementalMerkleTree24,
    owner_key: &Digest24,
    amount: u32,
    asset_id: aspis_core::field::M31,
    salt: &Digest24,
) -> Result<(u8, Box<IncrementalMerkleTree24>), ProgramError> {
    let commitment = aspis_statement::poseidon24::note_commitment_24(owner_key, amount, asset_id, salt);
    let lane_id = pair_forest_output_lane_24(&commitment)
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    let pair_leaf = aspis_statement::pool_v1::f5w24_types::PairLeafWitness24::single_output(commitment)
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    let (next_tree, _) = tree
        .append_one(pair_leaf.leaf_digest())
        .map_err(|_| PoolV1ProgramError::TreeFull)?;
    Ok((lane_id, Box::new(next_tree)))
}

/// Release reference: `pair_forest.rs:1208-1870` (`AS8D`).
#[inline(never)]
pub(crate) fn process_pair_forest_deposit_w24<'info, R: crate::processor::PoolCpiRuntimeV1>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
    runtime: &mut R,
) -> ProgramResult {
    let req = Box::new(decode_pair_forest_deposit_w24_instruction(instruction_data)?);
    if accounts.len() < 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let master_acct = &accounts[0];
    let lane_acct = &accounts[1];
    let current_page = &accounts[2];

    // Authenticate master (`pair_forest.rs:1299`)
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

    // Authenticate lane (`pair_forest.rs:1311-1314`)
    require_program_account(lane_acct, program_id, true)?;
    if lane_acct.is_signer {
        return Err(ProgramError::InvalidAccountData);
    }
    let lane = Box::new({
        let data = lane_acct.try_borrow_data()?;
        PairForestLaneState24::decode(&data)
            .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
    });
    if lane.tree.next_leaf_index >= PAIR_CAPACITY_24 {
        return Err(PoolV1ProgramError::TreeFull.into());
    }

    // Compute Poseidon2-24 commitment, deterministic lane, and next tree (`pair_forest.rs:1300-1322`)
    let (lane_id, next_tree) = compute_deposit_append_w24(
        &lane.tree,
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
    let next_seq = next_tree.next_leaf_index;

    // Select root-history page mode (`pair_forest.rs:1636-1713`)
    let is_native = is_native_sol_identity_v1(&master.identity);
    let cur_loc = root_history_location_24(lane.tree.next_leaf_index);
    let next_loc = root_history_location_24(next_seq);
    let fresh_genesis = lane.tree.next_leaf_index == 0
        && ((*current_page.owner == system_program::id() && current_page.data_is_empty())
            || account_is_zeroed_program_page_24(current_page, program_id)?);

    let (mode, token_start, expected_accounts) = if fresh_genesis {
        let (expected, bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, 0);
        let prep = crate::processor::plan_fresh_program_pda(
            current_page,
            program_id,
            &expected,
            ROOT_PAGE_24_ACCOUNT_BYTES,
        )?;
        (
            DepositPageMode24::FreshGenesis { prep, bump },
            3usize,
            if is_native { W24_DEP_NATIVE_GENESIS_ACCOUNTS } else { W24_DEP_SPL_GENESIS_ACCOUNTS },
        )
    } else if next_loc.page_number == cur_loc.page_number {
        let (_, cur_bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, cur_loc.page_number);
        let header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current_page,
            &lane,
            true,
            cur_bump,
        )?;
        (
            DepositPageMode24::SamePage { header },
            3usize,
            if is_native { W24_DEP_NATIVE_SAME_ACCOUNTS } else { W24_DEP_SPL_SAME_ACCOUNTS },
        )
    } else {
        let (_, cur_bump) =
            crate::history::pool_v1_root_page_address(program_id, lane_acct.key, cur_loc.page_number);
        let cur_header = validate_lane_current_page_24(
            program_id,
            lane_acct,
            current_page,
            &lane,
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
        let prep = crate::processor::plan_fresh_program_pda(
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
            if is_native { W24_DEP_NATIVE_ROLLOVER_ACCOUNTS } else { W24_DEP_SPL_ROLLOVER_ACCOUNTS },
        )
    };

    // Exact account count & global uniqueness (`pair_forest.rs:1365-1366`)
    require_exact_account_count(accounts, expected_accounts)?;
    require_unique_accounts(accounts)?;

    // Plan custody transfer BEFORE any CPI (`pair_forest.rs:1367-1391`)
    let mut native_plan = if is_native {
        Some(crate::vault::plan_native_deposit_transfer_from_identity_v1(
            program_id,
            master_acct.key,
            &master.identity,
            &accounts[token_start..token_start + 3],
            req.amount,
            rent,
        )?)
    } else {
        None
    };
    let spl_plan = if !is_native {
        let slice = &accounts[token_start..token_start + 5];
        require_token_program_account(&slice[4])?;
        Some(Box::new(crate::vault::plan_legacy_deposit_transfer_from_identity_v1(
            program_id,
            master_acct.key,
            &master.identity,
            slice,
            req.amount,
        )?))
    } else {
        None
    };

    // Prepare fresh root-history page if needed (`pair_forest.rs:1789-1850`)
    let writable_page_idx = match mode {
        DepositPageMode24::FreshGenesis { prep, bump } => {
            let (payer_idx, sys_idx) = if is_native { (token_start, token_start + 2) } else { (8, 9) };
            require_payer_and_system_program(&accounts[payer_idx], &accounts[sys_idx])?;
            let pnum = 0u64.to_le_bytes();
            let b = [bump];
            create_and_verify_zeroed_pda_w24(
                program_id,
                &accounts[payer_idx],
                &accounts[2],
                &accounts[sys_idx],
                ROOT_PAGE_24_ACCOUNT_BYTES,
                &[
                    aspis_statement::pool_v1::POOL_V1_ROOT_HISTORY_PAGE_SEED,
                    lane_acct.key.as_ref(),
                    &pnum,
                    &b,
                ],
                prep,
                rent,
            )?;
            if is_native {
                if let Some(ref mut np) = native_plan {
                    let post_lamports = accounts[token_start].lamports();
                    np.source_before = post_lamports;
                    np.source_after = post_lamports
                        .checked_sub(np.amount)
                        .ok_or(PoolV1ProgramError::InsufficientDepositFunds)?;
                }
            }
            2usize
        }
        DepositPageMode24::SamePage { .. } => 2usize,
        DepositPageMode24::FreshRollover {
            prep,
            next_page_number,
            bump,
        } => {
            let (payer_idx, sys_idx) = if is_native { (token_start, token_start + 2) } else { (9, 10) };
            require_payer_and_system_program(&accounts[payer_idx], &accounts[sys_idx])?;
            let pnum = next_page_number.to_le_bytes();
            let b = [bump];
            create_and_verify_zeroed_pda_w24(
                program_id,
                &accounts[payer_idx],
                &accounts[3],
                &accounts[sys_idx],
                ROOT_PAGE_24_ACCOUNT_BYTES,
                &[
                    aspis_statement::pool_v1::POOL_V1_ROOT_HISTORY_PAGE_SEED,
                    lane_acct.key.as_ref(),
                    &pnum,
                    &b,
                ],
                prep,
                rent,
            )?;
            if is_native {
                if let Some(ref mut np) = native_plan {
                    let post_lamports = accounts[token_start].lamports();
                    np.source_before = post_lamports;
                    np.source_after = post_lamports
                        .checked_sub(np.amount)
                        .ok_or(PoolV1ProgramError::InsufficientDepositFunds)?;
                }
            }
            3usize
        }
    };

    // Settle custody deposit CPI + exact post-CPI delta check (`pair_forest.rs:1400-1435`)
    if let Some(plan) = native_plan {
        let slice = &accounts[token_start..token_start + 3];
        let infos = crate::vault::exact_native_deposit_transfer_account_infos_v1(slice)?;
        let (src_after, vault_after) = runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 1)?;
        crate::vault::validate_exact_native_deposit_delta_v1(
            program_id,
            slice,
            &plan,
            &src_after,
            &vault_after,
        )?;
    } else if let Some(plan) = spl_plan {
        let slice = &accounts[token_start..token_start + 5];
        let infos = crate::vault::exact_transfer_account_infos_v1(slice)?;
        let (src_after, vault_after) = runtime.invoke_copy_two_v1(&plan.instruction, &infos, 0, 2)?;
        crate::vault::validate_exact_deposit_delta_v1(
            slice,
            &plan,
            &src_after.copied_data,
            &vault_after.copied_data,
        )?;
    }

    // Write updated lane state and root-history page (`pair_forest.rs:1456-1491`)
    write_deposit_state_w24(
        accounts,
        master_acct.key,
        lane_id,
        lane.bump,
        &lane.tree.root,
        &next_tree,
        mode,
        writable_page_idx,
    )
}

/// Helper to read all 8 width-24 lanes and compute the Poseidon2-24 super-root in its own stack frame.
#[inline(never)]
fn read_checkpoint_lanes_w24(
    program_id: &Pubkey,
    master_key: &Pubkey,
    master: &PoolV1PairForestMasterV1,
    lane_accounts: &[AccountInfo<'_>],
) -> Result<(Digest24, [u64; 8]), ProgramError> {
    let mut lane_roots = Box::new([aspis_statement::poseidon24::PAIR_EMPTY_ROOTS_24[20]; 8]);
    let mut lane_seqs = [0u64; 8];
    let mut any_advanced = false;
    for i in 0..8usize {
        let la = &lane_accounts[i];
        require_program_account(la, program_id, false)?;
        if la.is_signer {
            return Err(ProgramError::InvalidAccountData);
        }
        let lane = Box::new({
            let data = la.try_borrow_data()?;
            PairForestLaneState24::decode(&data)
                .map_err(|_| PoolV1ProgramError::InvalidAccountType)?
        });
        if !stored_bump_address_matches(
            &[
                POOL_V1_PAIR_FOREST_LANE_SEED,
                master_key.as_ref(),
                &[i as u8],
                &[lane.bump],
            ],
            program_id,
            la.key,
        ) {
            return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
        }
        if lane.master != master_key.to_bytes() || lane.lane_id != i as u8 {
            return Err(PoolV1ProgramError::StateHistoryMismatch.into());
        }
        let seq = lane.tree.next_leaf_index;
        if master.has_checkpoint {
            let prev = master.last_checkpoint_lane_sequences[i];
            if seq < prev {
                return Err(PoolV1ProgramError::StateHistoryMismatch.into());
            }
            if seq > prev {
                any_advanced = true;
            }
        }
        lane_roots[i] = lane.tree.root;
        lane_seqs[i] = seq;
    }
    if master.has_checkpoint && !any_advanced {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    let global_root = aspis_statement::poseidon24::pair_forest_global_root_24(&lane_roots);
    Ok((global_root, lane_seqs))
}

/// Release reference: `pair_forest.rs:4371-4505, 942-986` (`AS8C`).
///
/// Accounts (12): `[master (w), lane_0..7 (ro), checkpoint (w), payer (sw), system_program (ro)]`.
#[inline(never)]
pub(crate) fn process_pair_forest_checkpoint_w24<'info>(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'info>],
    instruction_data: &[u8],
    rent: &Rent,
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
        || master.initialized_lane_mask != aspis_statement::pool_v1::POOL_V1_PAIR_FOREST_ALL_LANES_MASK
    {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }

    // Decode all 8 readonly width-24 lanes and compute Poseidon2-24 super-root (`pair_forest.rs:892-968`)
    let (global_root, lane_seqs) =
        read_checkpoint_lanes_w24(program_id, master_acct.key, &master, &accounts[1..9])?;

    let ckpt_seq = master.next_checkpoint_sequence;
    let next_ckpt_seq = ckpt_seq
        .checked_add(1)
        .ok_or(PoolV1ProgramError::ArithmeticOverflow)?;
    let (expected_ckpt, ckpt_bump) =
        crate::pair_forest::pool_v1_pair_forest_checkpoint_address(program_id, master_acct.key, ckpt_seq);
    let prep = crate::processor::plan_fresh_program_pda(
        ckpt_acct,
        program_id,
        &expected_ckpt,
        aspis_statement::pool_v1::f5w24_types::CHECKPOINT_ACCOUNT_24_BYTES,
    )?;

    let ckpt_image = Box::new(
        PairForestCheckpoint24 {
            master: master_acct.key.to_bytes(),
            deployment_domain: master.identity.deployment_domain,
            sequence: ckpt_seq,
            global_root,
            lane_sequences: lane_seqs,
            bump: ckpt_bump,
        }
        .encode(),
    );
    let next_master = Box::new(PoolV1PairForestMasterV1 {
        has_checkpoint: true,
        next_checkpoint_sequence: next_ckpt_seq,
        last_checkpoint_lane_sequences: lane_seqs,
        ..*master
    });
    let next_master_image = Box::new(
        aspis_statement::pool_v1::encode_pool_v1_pair_forest_master_v1(&next_master)
            .map_err(|_| PoolV1ProgramError::StateHistoryMismatch)?,
    );

    // Create/verify checkpoint PDA (`pair_forest.rs:4397-4408`)
    let seq_bytes = ckpt_seq.to_le_bytes();
    let cb = [ckpt_bump];
    create_and_verify_zeroed_pda_w24(
        program_id,
        payer,
        ckpt_acct,
        system_acct,
        aspis_statement::pool_v1::f5w24_types::CHECKPOINT_ACCOUNT_24_BYTES,
        &[
            POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
            master_acct.key.as_ref(),
            &seq_bytes,
            &cb,
        ],
        prep,
        rent,
    )?;

    // Write checkpoint then master (`pair_forest.rs:4470-4504`)
    {
        let mut cdata = ckpt_acct.try_borrow_mut_data()?;
        cdata.copy_from_slice(&*ckpt_image);
    }
    {
        let mut mdata = master_acct.try_borrow_mut_data()?;
        mdata.copy_from_slice(&*next_master_image);
    }
    Ok(())
}
'''


def rep_once(s: str, old: str, new: str) -> str:
    if new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def main() -> None:
    pf = Path("programs/aspis-pool/src/pair_forest_w24.rs")
    s = pf.read_text()
    if "POOL_V24_INITIALIZE_MAGIC" not in s:
        s = s.rstrip() + "\n" + W24_LIFECYCLE_RS.lstrip()
        pf.write_text(s)

    proc = Path("programs/aspis-pool/src/processor.rs")
    ps = proc.read_text()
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
        '            )\n'
        '        }\n'
        '        #[cfg(not(feature = "pair-forest-account-evidence"))]\n'
        '        unreachable!()\n'
    ) + anchor
    ps = rep_once(ps, anchor, addition)
    proc.write_text(ps)
    print("Applied w24_lifecycle.py cleanly (AS2I, AS2D, AS2C added).")


if __name__ == "__main__":
    main()

//! Canonical Pool V1 vault addresses and strict legacy SPL Token parsing.
//!
//! Launch supports only the original SPL Token program and its exact
//! 82-byte mint / 165-byte account images. Token-2022 and extension-bearing
//! accounts fail closed. CPI execution remains a Solana runtime boundary.

extern crate alloc;

use alloc::{vec, vec::Vec};

use solana_program::{
    account_info::AccountInfo,
    instruction::{AccountMeta, Instruction},
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
};
#[allow(deprecated)] use solana_program::system_instruction;
use solana_sdk_ids::system_program;

use aspis_statement::pool_v1::PoolIdentityV1;

use crate::{account_write::AccountCopyV1, error::PoolV1ProgramError};

pub const LEGACY_SPL_TOKEN_PROGRAM_ID: Pubkey =
    Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES: usize = 82;
pub const LEGACY_SPL_TOKEN_ACCOUNT_BYTES: usize = 165;
pub const POOL_V1_VAULT_AUTHORITY_SEED: &[u8] = b"aspis-pool-vault-authority-v1";
pub const POOL_V1_VAULT_TOKEN_ACCOUNT_SEED: &[u8] = b"aspis-pool-vault-token-v1";

/// Distinguished non-zero pool-identity bindings for the native-SOL (lamport) pool.
/// There is no SPL mint account and no SPL Token program; decimals are fixed at 9
/// (unit 10^6 lamports by the `10^(d - 3)` rule). Non-zero 32-byte tags keep the
/// sealed `PoolIdentityV1` and public statement formats unchanged.
pub const NATIVE_SOL_ASSET_MINT: Pubkey =
    Pubkey::new_from_array(*b"aspis-pool-native-sol-asset-v1\0\0");
pub const NATIVE_SOL_TOKEN_PROGRAM_ID: Pubkey =
    Pubkey::new_from_array(*b"aspis-pool-native-sol-program-v1");
pub const NATIVE_SOL_DECIMALS: u8 = 9;
pub const POOL_V1_NATIVE_VAULT_SEED: &[u8] = b"aspis-pool-native-vault-v1";

const TOKEN_ACCOUNT_MINT_OFFSET: usize = 0;
const TOKEN_ACCOUNT_AUTHORITY_OFFSET: usize = 32;
const TOKEN_ACCOUNT_AMOUNT_OFFSET: usize = 64;
const TOKEN_ACCOUNT_DELEGATE_OFFSET: usize = 72;
const TOKEN_ACCOUNT_STATE_OFFSET: usize = 108;
const TOKEN_ACCOUNT_IS_NATIVE_OFFSET: usize = 109;
const TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET: usize = 121;
const TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET: usize = 129;

const TOKEN_MINT_SUPPLY_OFFSET: usize = 36;
const TOKEN_MINT_DECIMALS_OFFSET: usize = 44;
const TOKEN_MINT_INITIALIZED_OFFSET: usize = 45;
const TOKEN_MINT_FREEZE_AUTHORITY_OFFSET: usize = 46;

const SPL_TOKEN_ACCOUNT_STATE_INITIALIZED: u8 = 1;
const SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT: u8 = 12;

pub fn pool_v1_vault_authority_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(&[POOL_V1_VAULT_AUTHORITY_SEED, pool.as_ref()], program_id)
}

fn stored_vault_authority(
    program_id: &Pubkey,
    pool: &Pubkey,
    bump: u8,
) -> Result<Pubkey, ProgramError> {
    match Pubkey::create_program_address(
        &[POOL_V1_VAULT_AUTHORITY_SEED, pool.as_ref(), &[bump]],
        program_id,
    ) {
        Ok(key) => Ok(key),
        Err(_) => Err(PoolV1ProgramError::InvalidVaultAuthority.into()),
    }
}

pub fn pool_v1_vault_token_account_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref()],
        program_id,
    )
}

pub fn pool_v1_native_vault_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(&[POOL_V1_NATIVE_VAULT_SEED, pool.as_ref()], program_id)
}

pub fn is_native_sol_identity_v1(identity: &PoolIdentityV1) -> bool {
    identity.asset_mint == NATIVE_SOL_ASSET_MINT.to_bytes()
        && identity.token_program == NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes()
}

pub fn is_native_sol_initialization_v1(asset_mint: &[u8; 32], token_program: &[u8; 32]) -> bool {
    *asset_mint == NATIVE_SOL_ASSET_MINT.to_bytes()
        && *token_program == NATIVE_SOL_TOKEN_PROGRAM_ID.to_bytes()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LegacyMintV1 {
    pub supply: u64,
    pub decimals: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LegacyTokenAccountV1 {
    pub mint: Pubkey,
    pub authority: Pubkey,
    pub amount: u64,
    pub has_delegate: bool,
    pub is_native: bool,
    pub delegated_amount: u64,
    pub has_close_authority: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LegacyDepositTransferPlanV1 {
    pub instruction: Instruction,
    pub source: Pubkey,
    pub mint: Pubkey,
    pub vault: Pubkey,
    pub authority: Pubkey,
    pub amount: u64,
    pub source_before: u64,
    pub source_after: u64,
    pub vault_before: u64,
    pub vault_after: u64,
    pub decimals: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LegacyWithdrawalTransferPlanV1 {
    pub instruction: Instruction,
    pub mint: Pubkey,
    pub vault: Pubkey,
    pub destination: Pubkey,
    pub authority: Pubkey,
    pub amount: u64,
    pub vault_before: u64,
    pub vault_after: u64,
    pub destination_before: u64,
    pub destination_after: u64,
    pub decimals: u8,
    pub authority_bump: u8,
}

fn require_zero(bytes: &[u8]) -> Result<(), ProgramError> {
    // A `while` loop with a flag instead of `iter().any` (the native iterator has no `any`);
    // it stops at the first non-zero byte, as `any` did.
    let mut nonzero = false;
    let mut index = 0;
    while !nonzero && index < bytes.len() {
        nonzero = bytes[index] != 0;
        index += 1;
    }
    if nonzero {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }
    Ok(())
}

fn token_array<const N: usize>(bytes: &[u8]) -> Result<[u8; N], ProgramError> {
    bytes
        .try_into()
        .map_err(|_| PoolV1ProgramError::InvalidTokenAccount.into())
}

fn parse_coption_pubkey(bytes: &[u8]) -> Result<Option<Pubkey>, ProgramError> {
    if bytes.len() != 36 {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    match u32::from_le_bytes(token_array(&bytes[..4])?) {
        0 => {
            require_zero(&bytes[4..])?;
            Ok(None)
        }
        1 => Ok(Some(Pubkey::new_from_array(token_array(&bytes[4..])?))),
        _ => Err(PoolV1ProgramError::InvalidTokenAccount.into()),
    }
}

fn parse_coption_u64(bytes: &[u8]) -> Result<Option<u64>, ProgramError> {
    if bytes.len() != 12 {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    match u32::from_le_bytes(token_array(&bytes[..4])?) {
        0 => {
            require_zero(&bytes[4..])?;
            Ok(None)
        }
        1 => Ok(Some(u64::from_le_bytes(token_array(&bytes[4..])?))),
        _ => Err(PoolV1ProgramError::InvalidTokenAccount.into()),
    }
}

pub(crate) fn parse_legacy_mint_v1(data: &[u8]) -> Result<LegacyMintV1, ProgramError> {
    if data.len() != LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }
    parse_coption_pubkey(&data[..36])?;
    parse_coption_pubkey(&data[TOKEN_MINT_FREEZE_AUTHORITY_OFFSET..])?;
    if data[TOKEN_MINT_INITIALIZED_OFFSET] != 1 {
        return Err(PoolV1ProgramError::InvalidMint.into());
    }
    Ok(LegacyMintV1 {
        supply: u64::from_le_bytes(token_array(
            &data[TOKEN_MINT_SUPPLY_OFFSET..TOKEN_MINT_DECIMALS_OFFSET],
        )?),
        decimals: data[TOKEN_MINT_DECIMALS_OFFSET],
    })
}

pub(crate) fn parse_legacy_token_account_v1(
    data: &[u8],
) -> Result<LegacyTokenAccountV1, ProgramError> {
    if data.len() != LEGACY_SPL_TOKEN_ACCOUNT_BYTES {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }
    let delegate =
        parse_coption_pubkey(&data[TOKEN_ACCOUNT_DELEGATE_OFFSET..TOKEN_ACCOUNT_STATE_OFFSET])?;
    if data[TOKEN_ACCOUNT_STATE_OFFSET] != SPL_TOKEN_ACCOUNT_STATE_INITIALIZED {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    let is_native = parse_coption_u64(
        &data[TOKEN_ACCOUNT_IS_NATIVE_OFFSET..TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET],
    )?;
    let close_authority = parse_coption_pubkey(&data[TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET..])?;
    Ok(LegacyTokenAccountV1 {
        mint: Pubkey::new_from_array(token_array(
            &data[TOKEN_ACCOUNT_MINT_OFFSET..TOKEN_ACCOUNT_AUTHORITY_OFFSET],
        )?),
        authority: Pubkey::new_from_array(token_array(
            &data[TOKEN_ACCOUNT_AUTHORITY_OFFSET..TOKEN_ACCOUNT_AMOUNT_OFFSET],
        )?),
        amount: u64::from_le_bytes(token_array(
            &data[TOKEN_ACCOUNT_AMOUNT_OFFSET..TOKEN_ACCOUNT_DELEGATE_OFFSET],
        )?),
        has_delegate: delegate.is_some(),
        is_native: is_native.is_some(),
        delegated_amount: u64::from_le_bytes(token_array(
            &data[TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET..TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET],
        )?),
        has_close_authority: close_authority.is_some(),
    })
}

fn require_token_owned_account(account: &AccountInfo, writable: bool) -> Result<(), ProgramError> {
    if *account.owner != LEGACY_SPL_TOKEN_PROGRAM_ID
        || account.executable
        || account.is_signer
        || account.is_writable != writable
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    Ok(())
}

fn exact_five_accounts<'slice, 'info>(
    accounts: &'slice [AccountInfo<'info>],
) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
    // Length check and indexing instead of a slice pattern, and the ten
    // pairwise key comparisons written out in the order of the former nested loop (same first
    // failing pair, same error). The translator rejects both the slice pattern over AccountInfo
    // (Inconsistent projection) and any loop in a function that holds an AccountInfo.
    if accounts.len() != 5 {
        return Err(if accounts.len() < 5 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let (mint, source, authority, vault, token_program) = (&accounts[0], &accounts[1], &accounts[2], &accounts[3], &accounts[4]);
    if *mint.key == *source.key
        || *mint.key == *authority.key
        || *mint.key == *vault.key
        || *mint.key == *token_program.key
        || *source.key == *authority.key
        || *source.key == *vault.key
        || *source.key == *token_program.key
        || *authority.key == *vault.key
        || *authority.key == *token_program.key
        || *vault.key == *token_program.key
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    Ok([mint, source, authority, vault, token_program])
}



/// Decimals at or below this value give a value unit of 1 base unit.
pub const VALUE_UNIT_BASE_DECIMALS_V1: u8 = 3;
/// Largest mint decimals the Pool accepts for value scaling.
pub const VALUE_UNIT_MAX_DECIMALS_V1: u8 = 18;

/// Base units of the token per one statement value: `10^(decimals - 3)` when `decimals > 3`, else 1, so one value is
/// 0.001 token for every mint of at least 3 decimals. Derived from the pool's own mint (never stored): SOL (9 decimals)
/// gives 1,000,000 lamports, a 6-decimal token gives 1,000. Decimals above 18 are rejected.
pub fn value_unit_from_decimals(decimals: u8) -> Result<u64, ProgramError> {
    let unit = match decimals {
        0 | 1 | 2 | 3 => 1u64,
        4 => 10u64,
        5 => 100u64,
        6 => 1_000u64,
        7 => 10_000u64,
        8 => 100_000u64,
        9 => 1_000_000u64,
        10 => 10_000_000u64,
        11 => 100_000_000u64,
        12 => 1_000_000_000u64,
        13 => 10_000_000_000u64,
        14 => 100_000_000_000u64,
        15 => 1_000_000_000_000u64,
        16 => 10_000_000_000_000u64,
        17 => 100_000_000_000_000u64,
        18 => 1_000_000_000_000_000u64,
        _ => return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into()),
    };
    Ok(unit)
}

/// Token base units for a statement `value` at the mint's `decimals`: `value * unit` with checked u64 multiplication.
pub fn value_to_base_units_v1(value: u32, decimals: u8) -> Result<u64, ProgramError> {
    let unit = value_unit_from_decimals(decimals)?;
    match u64::from(value).checked_mul(unit) {
        Some(base) => Ok(base),
        None => Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    }
}

/// Pair-forest and legacy-state deposits share the exact vault identity,
/// token parsing and direct-owner `TransferChecked` semantics.
pub(crate) fn plan_legacy_deposit_transfer_from_identity_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    identity: &PoolIdentityV1,
    accounts: &[AccountInfo],
    amount: u32,
    authority_bump: u8,
) -> Result<LegacyDepositTransferPlanV1, ProgramError> {
    let [mint_account, source_account, source_authority, vault_account, token_program] =
        match exact_five_accounts(accounts) {
            Ok(five) => five,
            Err(err) => return Err(err),
        };
    if identity.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
        || *token_program.key != LEGACY_SPL_TOKEN_PROGRAM_ID
        || !token_program.executable
        || token_program.is_signer
        || token_program.is_writable
    {
        return Err(PoolV1ProgramError::InvalidTokenProgram.into());
    }

    let expected_mint = Pubkey::new_from_array(identity.asset_mint);
    if *mint_account.key != expected_mint {
        return Err(PoolV1ProgramError::InvalidMint.into());
    }
    require_token_owned_account(mint_account, false)?;
    let mint = {
        let data = match mint_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_mint_v1(&data)?
    };

    require_token_owned_account(source_account, true)?;
    require_token_owned_account(vault_account, true)?;
    if !source_authority.is_signer || source_authority.is_writable || source_authority.executable {
        return Err(PoolV1ProgramError::InvalidSourceAuthority.into());
    }

    let source = {
        let data = match source_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_token_account_v1(&data)?
    };
    let vault_state = {
        let data = match vault_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_token_account_v1(&data)?
    };
    if source.mint != expected_mint
        || vault_state.mint != expected_mint
        || source.authority != *source_authority.key
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    let expected_vault = pool_v1_vault_token_account_address(program_id, pool).0;
    if *vault_account.key != expected_vault {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    let expected_vault_authority = stored_vault_authority(program_id, pool, authority_bump)?;
    if vault_state.authority != expected_vault_authority {
        return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
    }
    // The launch SPL vault has no delegate/close/native side channels. Wrapped SOL is refused
    // because SyncNative recomputes `amount = lamports - current_rent_reserve`; native SOL uses
    // the Pool-owned lamport vault instead.
    if vault_state.has_delegate
        || vault_state.is_native
        || vault_state.delegated_amount != 0
        || vault_state.has_close_authority
    {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }

    // Statement value -> base units at the pool's own mint (checked above to be `identity.asset_mint`).
    let amount = value_to_base_units_v1(amount, mint.decimals)?;
    let source_after = match source
        .amount
        .checked_sub(amount) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InsufficientDepositFunds.into()),
    };
    let vault_after = match vault_state
        .amount
        .checked_add(amount) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let mut data = Vec::with_capacity(10);
    data.push(SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT);
    data.extend_from_slice(&amount.to_le_bytes());
    data.push(mint.decimals);
    let instruction = Instruction {
        program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(*source_account.key, false),
            AccountMeta::new_readonly(*mint_account.key, false),
            AccountMeta::new(*vault_account.key, false),
            AccountMeta::new_readonly(*source_authority.key, true),
        ],
        data,
    };
    Ok(LegacyDepositTransferPlanV1 {
        instruction,
        source: *source_account.key,
        mint: *mint_account.key,
        vault: *vault_account.key,
        authority: *source_authority.key,
        amount,
        source_before: source.amount,
        source_after,
        vault_before: vault_state.amount,
        vault_after,
        decimals: mint.decimals,
    })
}

pub(crate) fn exact_transfer_account_infos_v1<'a>(
    accounts: &[AccountInfo<'a>],
) -> Result<[AccountInfo<'a>; 5], ProgramError> {
    // The translator rejects the array pattern over the returned references and the clones
    // out of it (Unimplemented). `exact_five_accounts` returns references to accounts[0..5] in order, so the same
    // check runs first and the same five accounts are cloned from the slice by index in the same output order.
    if let Err(err) = exact_five_accounts(accounts) {
        return Err(err);
    }
    // [mint, source, authority, vault, token_program] = accounts[0..5]
    Ok([
        accounts[1].clone(),
        accounts[0].clone(),
        accounts[3].clone(),
        accounts[2].clone(),
        accounts[4].clone(),
    ])
}

fn exact_five_withdrawal_accounts<'slice, 'info>(
    accounts: &'slice [AccountInfo<'info>],
) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
    // Length check and indexing instead of a slice pattern, and the ten
    // pairwise key comparisons written out in the order of the former nested loop (same first
    // failing pair, same error). The translator rejects both the slice pattern over AccountInfo
    // (Inconsistent projection) and any loop in a function that holds an AccountInfo.
    if accounts.len() != 5 {
        return Err(if accounts.len() < 5 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let (mint, vault, destination, vault_authority, token_program) = (&accounts[0], &accounts[1], &accounts[2], &accounts[3], &accounts[4]);
    if *mint.key == *vault.key
        || *mint.key == *destination.key
        || *mint.key == *vault_authority.key
        || *mint.key == *token_program.key
        || *vault.key == *destination.key
        || *vault.key == *vault_authority.key
        || *vault.key == *token_program.key
        || *destination.key == *vault_authority.key
        || *destination.key == *token_program.key
        || *vault_authority.key == *token_program.key
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    Ok([mint, vault, destination, vault_authority, token_program])
}



/// Pool-only bump hints for the two constant-seed custody PDAs (pair-forest
/// R1 withdrawal). They are carried in Pool instruction data only; the master
/// format and the verifier are unchanged.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VaultBumpHintsV1 {
    pub vault_authority: u8,
    pub vault_token_account: u8,
}

/// Pair-state and legacy-state withdrawal paths share the exact vault
/// identity and custody rules. Keeping the planner on the sealed Pool
/// identity avoids duplicating token-account parsing or transfer semantics.
pub(crate) fn plan_legacy_withdrawal_transfer_from_identity_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    identity: &PoolIdentityV1,
    accounts: &[AccountInfo],
    destination: &Pubkey,
    amount: u32,
    bump_hints: Option<VaultBumpHintsV1>,
    authority_bump: u8,
) -> Result<LegacyWithdrawalTransferPlanV1, ProgramError> {
    let [mint_account, vault_account, destination_account, vault_authority, token_program] =
        match exact_five_withdrawal_accounts(accounts) {
            Ok(five) => five,
            Err(err) => return Err(err),
        };
    if amount == 0 {
        return Err(PoolV1ProgramError::InvalidWithdrawalAmount.into());
    }
    if identity.token_program != LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes()
        || *token_program.key != LEGACY_SPL_TOKEN_PROGRAM_ID
        || !token_program.executable
        || token_program.is_signer
        || token_program.is_writable
    {
        return Err(PoolV1ProgramError::InvalidTokenProgram.into());
    }

    let expected_mint = Pubkey::new_from_array(identity.asset_mint);
    if *mint_account.key != expected_mint {
        return Err(PoolV1ProgramError::InvalidMint.into());
    }
    require_token_owned_account(mint_account, false)?;
    let mint = {
        let data = match mint_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_mint_v1(&data)?
    };

    require_token_owned_account(vault_account, true)?;
    require_token_owned_account(destination_account, true)?;
    // Translatable form (emitter line break): the authority derivation and check, and the plan built from the checked
    // values, are helpers in the same order; the emitted body was nested deep enough that the emitter broke a match
    // arm across lines ("unexpected identifier; expected '=>'").
    // The authority's fields are read here and passed as values (a helper taking the account reference made the
    // later vault-address match fail with nested borrows, run X2c-pool-c6). `data_is_empty` is evaluated before the
    // helper's checks instead of last in their `||` chain: it reads the data length only and cannot fail.
    let (expected_authority, authority_bump) = match withdrawal_vault_authority_v1(
        program_id,
        pool,
        *vault_authority.key,
        *vault_authority.owner,
        vault_authority.executable,
        vault_authority.is_signer,
        vault_authority.is_writable,
        vault_authority.data_is_empty(),
        bump_hints,
        authority_bump,
    ) {
        Ok(value) => value,
        Err(err) => return Err(err),
    };
    if *destination_account.key != *destination {
        return Err(PoolV1ProgramError::InvalidDestinationTokenAccount.into());
    }

    let vault_state = {
        let data = match vault_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_token_account_v1(&data)?
    };
    let destination_state = {
        let data = match destination_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_token_account_v1(&data)?
    };
    if !withdrawal_vault_address_ok_v1(program_id, pool, *vault_account.key, bump_hints) {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if vault_state.mint != expected_mint
        || destination_state.mint != expected_mint
        || vault_state.authority != expected_authority
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    // Wrapped-SOL vault and destination are refused; native SOL uses the Pool-owned lamport vault.
    if vault_state.has_delegate
        || vault_state.is_native
        || vault_state.delegated_amount != 0
        || vault_state.has_close_authority
        || destination_state.is_native
    {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }

    withdrawal_plan_from_checked_values_v1(
        *mint_account.key,
        *vault_account.key,
        *destination_account.key,
        *vault_authority.key,
        amount,
        vault_state.amount,
        destination_state.amount,
        mint.decimals,
        authority_bump,
    )
}

/// The vault-authority part of `plan_legacy_withdrawal_transfer_from_identity_v1` (frozen order and errors),
/// over the authority account's key, owner and flags as values.
#[allow(clippy::too_many_arguments)]
fn withdrawal_vault_authority_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    authority_key: Pubkey,
    authority_owner: Pubkey,
    authority_executable: bool,
    authority_is_signer: bool,
    authority_is_writable: bool,
    authority_data_is_empty: bool,
    bump_hints: Option<VaultBumpHintsV1>,
    authority_bump: u8,
) -> Result<(Pubkey, u8), ProgramError> {
    // The master supplies the signing bump. The caller must agree.
    let expected_authority = stored_vault_authority(program_id, pool, authority_bump)?;
    if let Some(hints) = bump_hints {
        if hints.vault_authority != authority_bump {
            return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
        }
    }
    if authority_key != expected_authority
        || authority_owner != system_program::id()
        || authority_executable
        || authority_is_signer
        || authority_is_writable
        || !authority_data_is_empty
    {
        return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
    }
    Ok((expected_authority, authority_bump))
}

/// The vault token account address check of `plan_legacy_withdrawal_transfer_from_identity_v1`, over the
/// vault's key as a value.
fn withdrawal_vault_address_ok_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_key: Pubkey,
    bump_hints: Option<VaultBumpHintsV1>,
) -> bool {
    match bump_hints {
        Some(hints) => crate::registry::stored_bump_address_matches(
            &[
                POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
                pool.as_ref(),
                &[hints.vault_token_account],
            ],
            program_id,
            &vault_key,
        ),
        None => vault_key == pool_v1_vault_token_account_address(program_id, pool).0,
    }
}

/// The tail of `plan_legacy_withdrawal_transfer_from_identity_v1` over plain values (frozen order and errors).
#[allow(clippy::too_many_arguments)]
fn withdrawal_plan_from_checked_values_v1(
    mint_key: Pubkey,
    vault_key: Pubkey,
    destination_key: Pubkey,
    authority_key: Pubkey,
    amount: u32,
    vault_amount: u64,
    destination_amount: u64,
    decimals: u8,
    authority_bump: u8,
) -> Result<LegacyWithdrawalTransferPlanV1, ProgramError> {
    let amount = value_to_base_units_v1(amount, decimals)?;
    let vault_after = match vault_amount
        .checked_sub(amount) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InsufficientVaultFunds.into()),
    };
    let destination_after = match destination_amount
        .checked_add(amount) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let mut data = Vec::with_capacity(10);
    data.push(SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT);
    data.extend_from_slice(&amount.to_le_bytes());
    data.push(decimals);
    let instruction = Instruction {
        program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(vault_key, false),
            AccountMeta::new_readonly(mint_key, false),
            AccountMeta::new(destination_key, false),
            AccountMeta::new_readonly(authority_key, true),
        ],
        data,
    };
    Ok(LegacyWithdrawalTransferPlanV1 {
        instruction,
        mint: mint_key,
        vault: vault_key,
        destination: destination_key,
        authority: authority_key,
        amount,
        vault_before: vault_amount,
        vault_after,
        destination_before: destination_amount,
        destination_after,
        decimals,
        authority_bump,
    })
}

pub(crate) fn exact_withdrawal_transfer_account_infos_v1<'a>(
    accounts: &[AccountInfo<'a>],
) -> Result<[AccountInfo<'a>; 5], ProgramError> {
    // As `exact_transfer_account_infos_v1`; `exact_five_withdrawal_accounts` returns
    // references to accounts[0..5] in order.
    if let Err(err) = exact_five_withdrawal_accounts(accounts) {
        return Err(err);
    }
    // [mint, vault, destination, vault_authority, token_program] = accounts[0..5]
    Ok([
        accounts[1].clone(),
        accounts[0].clone(),
        accounts[2].clone(),
        accounts[3].clone(),
        accounts[4].clone(),
    ])
}

/// Re-read both balances after the withdrawal CPI.  The Pool state and
/// nullifier marker are not persisted until this exact delta has authenticated.
///
/// Values (round 2f): `vault_data` and `destination_data` are the two token accounts' data after the CPI, as its CPI
/// read boundary returns them; the frozen function borrowed them from the accounts. The key checks still read the
/// accounts' keys, which a call cannot change.
pub(crate) fn validate_exact_withdrawal_delta_v1(
    accounts: &[AccountInfo],
    plan: &LegacyWithdrawalTransferPlanV1,
    vault_data: &[u8],
    destination_data: &[u8],
) -> Result<(), ProgramError> {
    let [mint_account, vault_account, destination_account, vault_authority, token_program] =
        match exact_five_withdrawal_accounts(accounts) {
            Ok(five) => five,
            Err(err) => return Err(err),
        };
    if *mint_account.key != plan.mint
        || *vault_account.key != plan.vault
        || *destination_account.key != plan.destination
        || *vault_authority.key != plan.authority
        || *token_program.key != LEGACY_SPL_TOKEN_PROGRAM_ID
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    let vault_state = parse_legacy_token_account_v1(vault_data)?;
    let destination = parse_legacy_token_account_v1(destination_data)?;
    if vault_state.mint != plan.mint
        || destination.mint != plan.mint
        || vault_state.authority != plan.authority
        || vault_state.amount != plan.vault_after
        || destination.amount != plan.destination_after
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    Ok(())
}

/// Re-read balances after CPI and require the exact requested debit/credit.
/// Any mismatch returns before the Pool state/history bytes are persisted.
///
/// Values (round 2f): `source_data` and `vault_data` are the two token accounts' data after the CPI, as its CPI read
/// boundary returns them; the frozen function borrowed them from the accounts.
pub(crate) fn validate_exact_deposit_delta_v1(
    accounts: &[AccountInfo],
    plan: &LegacyDepositTransferPlanV1,
    source_data: &[u8],
    vault_data: &[u8],
) -> Result<(), ProgramError> {
    let [mint_account, source_account, source_authority, vault_account, token_program] =
        match exact_five_accounts(accounts) {
            Ok(five) => five,
            Err(err) => return Err(err),
        };
    if *mint_account.key != plan.mint
        || *source_account.key != plan.source
        || *source_authority.key != plan.authority
        || *vault_account.key != plan.vault
        || *token_program.key != LEGACY_SPL_TOKEN_PROGRAM_ID
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    let source = parse_legacy_token_account_v1(source_data)?;
    let vault_state = parse_legacy_token_account_v1(vault_data)?;
    if source.mint != plan.mint
        || vault_state.mint != plan.mint
        || source.authority != plan.authority
        || source.amount != plan.source_after
        || vault_state.amount != plan.vault_after
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NativeDepositTransferPlanV1 {
    pub instruction: Instruction,
    pub source: Pubkey,
    pub vault: Pubkey,
    pub amount: u64,
    pub source_before: u64,
    pub source_after: u64,
    pub vault_before: u64,
    pub vault_after: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NativeWithdrawalTransferPlanV1 {
    pub vault: Pubkey,
    pub destination: Pubkey,
    pub amount: u64,
    pub vault_before: u64,
    pub vault_after: u64,
    pub destination_before: u64,
    pub destination_after: u64,
}

fn exact_three_native_deposit_accounts<'slice, 'info>(
    accounts: &'slice [AccountInfo<'info>],
) -> Result<[&'slice AccountInfo<'info>; 3], ProgramError> {
    if accounts.len() != 3 {
        return Err(if accounts.len() < 3 {
            ProgramError::NotEnoughAccountKeys
        } else {
            ProgramError::InvalidArgument
        });
    }
    let (source, vault, system_program_account) = (&accounts[0], &accounts[1], &accounts[2]);
    if *source.key == *vault.key
        || *source.key == *system_program_account.key
        || *vault.key == *system_program_account.key
    {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    Ok([source, vault, system_program_account])
}

/// Plan a native-SOL deposit: System transfer from the depositor's plain SOL account into the
/// Pool-owned 0-byte native vault PDA.
pub(crate) fn plan_native_deposit_transfer_from_identity_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    identity: &PoolIdentityV1,
    accounts: &[AccountInfo],
    amount: u32,
    rent: &Rent,
) -> Result<NativeDepositTransferPlanV1, ProgramError> {
    let [source_account, vault_account, system_program_account] =
        match exact_three_native_deposit_accounts(accounts) {
            Ok(three) => three,
            Err(err) => return Err(err),
        };
    if !is_native_sol_identity_v1(identity) {
        return Err(PoolV1ProgramError::InvalidTokenProgram.into());
    }
    if *system_program_account.key != system_program::id()
        || !system_program_account.executable
        || system_program_account.is_signer
        || system_program_account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidSystemProgram.into());
    }
    if *source_account.owner != system_program::id()
        || !source_account.is_signer
        || !source_account.is_writable
        || source_account.executable
    {
        return Err(PoolV1ProgramError::InvalidSourceAuthority.into());
    }
    let expected_vault = pool_v1_native_vault_address(program_id, pool).0;
    if *vault_account.key != expected_vault
        || *vault_account.owner != *program_id
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
        || !vault_account.data_is_empty()
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    let vault_before = vault_account.lamports();
    if vault_before < rent.minimum_balance(0) {
        return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
    }
    let lamports = value_to_base_units_v1(amount, NATIVE_SOL_DECIMALS)?;
    let source_before = source_account.lamports();
    let source_after = match source_before.checked_sub(lamports) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InsufficientDepositFunds.into()),
    };
    let vault_after = match vault_before.checked_add(lamports) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    let instruction = system_instruction::transfer(source_account.key, vault_account.key, lamports);
    Ok(NativeDepositTransferPlanV1 {
        instruction,
        source: *source_account.key,
        vault: *vault_account.key,
        amount: lamports,
        source_before,
        source_after,
        vault_before,
        vault_after,
    })
}

pub(crate) fn exact_native_deposit_transfer_account_infos_v1<'a>(
    accounts: &[AccountInfo<'a>],
) -> Result<[AccountInfo<'a>; 3], ProgramError> {
    if let Err(err) = exact_three_native_deposit_accounts(accounts) {
        return Err(err);
    }
    Ok([
        accounts[0].clone(),
        accounts[1].clone(),
        accounts[2].clone(),
    ])
}

/// Re-read lamports and vault invariants after the native deposit System transfer CPI.
pub(crate) fn validate_exact_native_deposit_delta_v1(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    plan: &NativeDepositTransferPlanV1,
    source_after: &AccountCopyV1,
    vault_after: &AccountCopyV1,
) -> Result<(), ProgramError> {
    let [source_account, vault_account, system_program_account] =
        match exact_three_native_deposit_accounts(accounts) {
            Ok(three) => three,
            Err(err) => return Err(err),
        };
    if *source_account.key != plan.source
        || *vault_account.key != plan.vault
        || *system_program_account.key != system_program::id()
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    if source_after.copied_lamports != plan.source_after
        || vault_after.copied_lamports != plan.vault_after
        || vault_after.copied_owner != *program_id
        || !vault_after.copied_data.is_empty()
    {
        return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
    }
    Ok(())
}

fn native_vault_address_ok_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_key: Pubkey,
    bump_hints: Option<VaultBumpHintsV1>,
) -> bool {
    match bump_hints {
        Some(hints) => crate::registry::stored_bump_address_matches(
            &[
                POOL_V1_NATIVE_VAULT_SEED,
                pool.as_ref(),
                &[hints.vault_token_account],
            ],
            program_id,
            &vault_key,
        ),
        None => vault_key == pool_v1_native_vault_address(program_id, pool).0,
    }
}

/// Plan a direct lamport debit from the Pool-owned native vault PDA to `destination_account`,
/// keeping the vault at or above `rent.minimum_balance(0)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_native_withdrawal_transfer_from_identity_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    identity: &PoolIdentityV1,
    vault_account: &AccountInfo,
    destination_account: &AccountInfo,
    destination: &Pubkey,
    amount: u32,
    bump_hints: Option<VaultBumpHintsV1>,
    rent: &Rent,
) -> Result<NativeWithdrawalTransferPlanV1, ProgramError> {
    if amount == 0 {
        return Err(PoolV1ProgramError::InvalidWithdrawalAmount.into());
    }
    if !is_native_sol_identity_v1(identity) {
        return Err(PoolV1ProgramError::InvalidTokenProgram.into());
    }
    if let Some(hints) = bump_hints {
        if hints.vault_authority != 0 {
            return Err(PoolV1ProgramError::InvalidVaultAuthority.into());
        }
    }
    if !native_vault_address_ok_v1(program_id, pool, *vault_account.key, bump_hints)
        || *vault_account.owner != *program_id
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
        || !vault_account.data_is_empty()
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if *destination_account.key != *destination
        || *destination_account.key == *vault_account.key
        || *destination_account.owner != system_program::id()
        || !destination_account.data_is_empty()
        || !destination_account.is_writable
        || destination_account.executable
    {
        return Err(PoolV1ProgramError::InvalidDestinationTokenAccount.into());
    }
    let lamports = value_to_base_units_v1(amount, NATIVE_SOL_DECIMALS)?;
    let rent_min = rent.minimum_balance(0);
    let vault_before = vault_account.lamports();
    let vault_after = match vault_before.checked_sub(lamports) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::InsufficientVaultFunds.into()),
    };
    if vault_after < rent_min {
        return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
    }
    let destination_before = destination_account.lamports();
    let destination_after = match destination_before.checked_add(lamports) {
        Some(value) => value,
        None => return Err(PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    Ok(NativeWithdrawalTransferPlanV1 {
        vault: *vault_account.key,
        destination: *destination_account.key,
        amount: lamports,
        vault_before,
        vault_after,
        destination_before,
        destination_after,
    })
}

#[cfg(test)]
pub(crate) fn write_token_amount_for_test(
    account: &AccountInfo,
    amount: u64,
) -> Result<(), ProgramError> {
    let mut data = account.try_borrow_mut_data()?;
    if data.len() != LEGACY_SPL_TOKEN_ACCOUNT_BYTES {
        return Err(PoolV1ProgramError::InvalidTokenAccount.into());
    }
    data[TOKEN_ACCOUNT_AMOUNT_OFFSET..TOKEN_ACCOUNT_DELEGATE_OFFSET]
        .copy_from_slice(&amount.to_le_bytes());
    Ok(())
}

/// Round 2f differential tests: the two balance checks after the token transfer, now on the data a CPI read boundary
/// returns, against the frozen bodies (3d700effcab), verbatim apart from the names, together with the frozen
/// `exact_five_accounts` / `exact_five_withdrawal_accounts` they call (also verbatim apart from the names), on
/// constructed inputs that reach every rejection. A panic is an outcome.
#[cfg(test)]
mod x2f_delta_differential {
    use super::*;
    use crate::processor::x2f_test_support::{next, outcome, Fixture};
    use std::{vec, vec::Vec};

    fn frozen_exact_five_accounts<'slice, 'info>(
        accounts: &'slice [AccountInfo<'info>],
    ) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
        let [mint, source, authority, vault, token_program] = accounts else {
            return Err(if accounts.len() < 5 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let values = [mint, source, authority, vault, token_program];
        for left in 0..values.len() {
            for right in left + 1..values.len() {
                if values[left].key == values[right].key {
                    return Err(PoolV1ProgramError::InvalidTokenAccount.into());
                }
            }
        }
        Ok(values)
    }

    fn frozen_exact_five_withdrawal_accounts<'slice, 'info>(
        accounts: &'slice [AccountInfo<'info>],
    ) -> Result<[&'slice AccountInfo<'info>; 5], ProgramError> {
        let [mint, vault, destination, vault_authority, token_program] = accounts else {
            return Err(if accounts.len() < 5 {
                ProgramError::NotEnoughAccountKeys
            } else {
                ProgramError::InvalidArgument
            });
        };
        let values = [mint, vault, destination, vault_authority, token_program];
        for left in 0..values.len() {
            for right in left + 1..values.len() {
                if values[left].key == values[right].key {
                    return Err(PoolV1ProgramError::InvalidTokenAccount.into());
                }
            }
        }
        Ok(values)
    }

    fn frozen_validate_exact_withdrawal_delta_v1(
        accounts: &[AccountInfo],
        plan: &LegacyWithdrawalTransferPlanV1,
    ) -> Result<(), ProgramError> {
        let [mint_account, vault_account, destination_account, vault_authority, token_program] =
            frozen_exact_five_withdrawal_accounts(accounts)?;
        if mint_account.key != &plan.mint
            || vault_account.key != &plan.vault
            || destination_account.key != &plan.destination
            || vault_authority.key != &plan.authority
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let destination = {
            let data = destination_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        if vault.mint != plan.mint
            || destination.mint != plan.mint
            || vault.authority != plan.authority
            || vault.amount != plan.vault_after
            || destination.amount != plan.destination_after
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        Ok(())
    }

    fn frozen_validate_exact_deposit_delta_v1(
        accounts: &[AccountInfo],
        plan: &LegacyDepositTransferPlanV1,
    ) -> Result<(), ProgramError> {
        let [mint_account, source_account, source_authority, vault_account, token_program] =
            frozen_exact_five_accounts(accounts)?;
        if mint_account.key != &plan.mint
            || source_account.key != &plan.source
            || source_authority.key != &plan.authority
            || vault_account.key != &plan.vault
            || token_program.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        let source = {
            let data = source_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        let vault = {
            let data = vault_account.try_borrow_data()?;
            parse_legacy_token_account_v1(&data)?
        };
        if source.mint != plan.mint
            || vault.mint != plan.mint
            || source.authority != plan.authority
            || source.amount != plan.source_after
            || vault.amount != plan.vault_after
        {
            return Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into());
        }
        Ok(())
    }

    fn token(mint: &Pubkey, authority: &Pubkey, amount: u64) -> Vec<u8> {
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        data[..32].copy_from_slice(mint.as_ref());
        data[32..64].copy_from_slice(authority.as_ref());
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        data
    }

    /// Five accounts in the role order of the check, one of them changed by `case`; the order of the plan's keys.
    fn five(state: &mut u64, case: u64, keys: [Pubkey; 5], plan_mint: &Pubkey, owner_a: &Pubkey, a: u64, owner_b: &Pubkey, b: u64, a_at: usize, b_at: usize) -> Vec<Fixture> {
        let mut accounts: Vec<Fixture> = keys
            .iter()
            .map(|key| Fixture::new(*key, LEGACY_SPL_TOKEN_PROGRAM_ID, 1, vec![]))
            .collect();
        accounts[a_at].data = token(plan_mint, owner_a, a);
        accounts[b_at].data = token(plan_mint, owner_b, b);
        match case % 14 {
            0 => {}
            1 => accounts[a_at].data[64] ^= 1,
            2 => accounts[b_at].data[64] ^= 1,
            3 => accounts[a_at].data[0] ^= 1,
            4 => accounts[b_at].data[0] ^= 1,
            5 => accounts[a_at].data[40] ^= 1,
            6 => accounts[b_at].data[40] ^= 1,
            7 => accounts[a_at].data[108] = 2,
            8 => accounts[b_at].data.truncate(100),
            9 => {
                let i = (next(state) % 5) as usize;
                accounts[i].key = Pubkey::new_from_array([0x77; 32]);
            }
            10 => {
                let (i, j) = ((next(state) % 5) as usize, (next(state) % 5) as usize);
                let key = accounts[i].key;
                accounts[j].key = key;
            }
            11 => {
                accounts.pop();
            }
            12 => accounts.push(Fixture::new(Pubkey::new_from_array([0x78; 32]), LEGACY_SPL_TOKEN_PROGRAM_ID, 1, vec![])),
            _ => {
                let at = (next(state) % LEGACY_SPL_TOKEN_ACCOUNT_BYTES as u64) as usize;
                accounts[b_at].data[at] ^= 1 + (next(state) % 255) as u8;
            }
        }
        accounts
    }

    #[test]
    fn deposit_delta_agrees_with_the_frozen_body() {
        let mut state = 0x2f20_u64;
        let mut seen = std::collections::BTreeSet::new();
        let keys = [1u8, 2, 3, 4, 5].map(|k| Pubkey::new_from_array([k; 32]));
        let keys = [keys[0], keys[1], keys[2], keys[3], LEGACY_SPL_TOKEN_PROGRAM_ID];
        for case in 0..2000u64 {
            let (source_after, vault_after) = (100 + next(&mut state) % 5, 200 + next(&mut state) % 5);
            let plan = LegacyDepositTransferPlanV1 {
                instruction: Instruction { program_id: LEGACY_SPL_TOKEN_PROGRAM_ID, accounts: vec![], data: vec![] },
                source: keys[1],
                mint: keys[0],
                vault: keys[3],
                authority: keys[2],
                amount: 1,
                source_before: source_after + 1,
                source_after,
                vault_before: vault_after - 1,
                vault_after,
                decimals: 0,
            };
            let (a, b) = (100 + next(&mut state) % 5, 200 + next(&mut state) % 5);
            let mut accounts = five(&mut state, case, keys, &keys[0], &keys[2], a, &Pubkey::new_from_array([9; 32]), b, 1, 3);
            let infos: Vec<AccountInfo<'_>> = accounts.iter_mut().map(|account| account.info()).collect();
            let frozen = outcome(|| frozen_validate_exact_deposit_delta_v1(&infos, &plan));
            // the round 2f check reads the two accounts' data from the copies the transfer's CPI read boundary returns
            let source_copy = crate::processor::account_copy_v1(&infos[1.min(infos.len() - 1)]).unwrap();
            let vault_copy = crate::processor::account_copy_v1(&infos[3.min(infos.len() - 1)]).unwrap();
            let new = outcome(|| validate_exact_deposit_delta_v1(&infos, &plan, &source_copy.copied_data, &vault_copy.copied_data));
            assert_eq!(new, frozen, "case {case}");
            seen.insert(std::format!("{frozen:?}"));
        }
        for wanted in [
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Ok(()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::InvalidTokenAccount.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(ProgramError::NotEnoughAccountKeys))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(ProgramError::InvalidArgument))),
        ] {
            assert!(seen.contains(&wanted), "{wanted} not reached; seen {seen:?}");
        }
    }

    #[test]
    fn withdrawal_delta_agrees_with_the_frozen_body() {
        let mut state = 0x2f21_u64;
        let mut seen = std::collections::BTreeSet::new();
        let keys = [1u8, 2, 3, 4, 5].map(|k| Pubkey::new_from_array([k; 32]));
        let keys = [keys[0], keys[1], keys[2], keys[3], LEGACY_SPL_TOKEN_PROGRAM_ID];
        for case in 0..2000u64 {
            let (vault_after, destination_after) = (100 + next(&mut state) % 5, 200 + next(&mut state) % 5);
            let plan = LegacyWithdrawalTransferPlanV1 {
                instruction: Instruction { program_id: LEGACY_SPL_TOKEN_PROGRAM_ID, accounts: vec![], data: vec![] },
                mint: keys[0],
                vault: keys[1],
                destination: keys[2],
                authority: keys[3],
                amount: 1,
                vault_before: vault_after + 1,
                vault_after,
                destination_before: destination_after - 1,
                destination_after,
                decimals: 0,
                authority_bump: 0,
            };
            let (a, b) = (100 + next(&mut state) % 5, 200 + next(&mut state) % 5);
            let mut accounts = five(&mut state, case, keys, &keys[0], &keys[3], a, &Pubkey::new_from_array([9; 32]), b, 1, 2);
            let infos: Vec<AccountInfo<'_>> = accounts.iter_mut().map(|account| account.info()).collect();
            let frozen = outcome(|| frozen_validate_exact_withdrawal_delta_v1(&infos, &plan));
            let vault_copy = crate::processor::account_copy_v1(&infos[1.min(infos.len() - 1)]).unwrap();
            let destination_copy = crate::processor::account_copy_v1(&infos[2.min(infos.len() - 1)]).unwrap();
            let new = outcome(|| validate_exact_withdrawal_delta_v1(&infos, &plan, &vault_copy.copied_data, &destination_copy.copied_data));
            assert_eq!(new, frozen, "case {case}");
            seen.insert(std::format!("{frozen:?}"));
        }
        for wanted in [
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Ok(()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::TokenBalanceDeltaMismatch.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::InvalidTokenAccount.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into()))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(ProgramError::NotEnoughAccountKeys))),
            std::format!("{:?}", Ok::<Result<(), ProgramError>, &str>(Err(ProgramError::InvalidArgument))),
        ] {
            assert!(seen.contains(&wanted), "{wanted} not reached; seen {seen:?}");
        }
    }
}

#[cfg(test)]
mod pool_r3a_bump_plants {
    use super::*;

    #[test]
    fn canonical_signing_bump_rejects_caller_alternative() {
        let program_id = Pubkey::new_unique();
        let pool = Pubkey::new_unique();
        let (key, bump) = pool_v1_vault_authority_address(&program_id, &pool);
        let check = |key, hint| withdrawal_vault_authority_v1(
            &program_id, &pool, key, system_program::id(), false, false, false, true,
            Some(VaultBumpHintsV1 { vault_authority: hint, vault_token_account: 0 }), bump,
        );
        assert_eq!(check(key, bump), Ok((key, bump)));
        assert!(check(key, bump.wrapping_sub(1)).is_err());
        // A valid off-curve alternative must fail even when its key matches its hint.
        let alternative = (0..bump).rev().find_map(|candidate| {
            Pubkey::create_program_address(&[POOL_V1_VAULT_AUTHORITY_SEED, pool.as_ref(), &[candidate]], &program_id)
                .ok().map(|key| (key, candidate))
        }).unwrap();
        assert!(check(alternative.0, alternative.1).is_err());
    }
}

/// Value unit (pool-sol-unit, from stage 8): the derivation and the checked scaling.
#[cfg(test)]
mod value_unit_tests {
    use super::*;
    use aspis_statement::VALUE_LIMIT;

    /// Unit table: 10^(decimals - 3) above 3 decimals, else 1, for every decimals 0..=18; 19..=255 rejected.
    #[test]
    fn unit_is_ten_to_decimals_minus_three_and_rejects_above_18() {
        for decimals in 0..=18u8 {
            let expected = 10u64.pow(u32::from(decimals.saturating_sub(VALUE_UNIT_BASE_DECIMALS_V1)));
            assert_eq!(value_unit_from_decimals(decimals).unwrap(), expected, "decimals {decimals}");
        }
        assert_eq!(value_unit_from_decimals(0).unwrap(), 1);
        assert_eq!(value_unit_from_decimals(3).unwrap(), 1);
        assert_eq!(value_unit_from_decimals(4).unwrap(), 10);
        assert_eq!(value_unit_from_decimals(6).unwrap(), 1_000, "USDC: 0.001 token = 1,000 base units");
        assert_eq!(value_unit_from_decimals(9).unwrap(), 1_000_000, "SOL: 0.001 SOL = 10^6 lamports");
        for decimals in 19..=255u8 {
            assert_eq!(
                value_unit_from_decimals(decimals),
                Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into())
            );
        }
    }

    /// Overflow bounds: (2^30 - 1) * 10^(d - 3) fits a u64 exactly for d <= 13 ((2^30-1)*10^10 ~ 1.07e19 < 1.84e19)
    /// and overflows for d >= 14 ((2^30-1)*10^11 ~ 1.07e20); the overflow is an error, never a wrap.
    #[test]
    fn scaling_is_checked_and_exact_at_the_boundary_value() {
        let max = VALUE_LIMIT - 1;
        assert_eq!(max, (1u32 << 30) - 1);
        assert_eq!(value_to_base_units_v1(max, 3).unwrap(), u64::from(max));
        assert_eq!(value_to_base_units_v1(max, 6).unwrap(), u64::from(max) * 1_000);
        assert_eq!(value_to_base_units_v1(max, 9).unwrap(), u64::from(max) * 1_000_000);
        assert_eq!(value_to_base_units_v1(max, 13).unwrap(), 10_737_418_230_000_000_000);
        assert_eq!(value_to_base_units_v1(0, 9).unwrap(), 0);
        for decimals in 0..=13u8 {
            let expected = u128::from(max) * 10u128.pow(u32::from(decimals.saturating_sub(3)));
            assert!(expected <= u128::from(u64::MAX));
            assert_eq!(u128::from(value_to_base_units_v1(max, decimals).unwrap()), expected, "decimals {decimals}");
        }
        for decimals in 14..=18u8 {
            assert!(u128::from(max) * 10u128.pow(u32::from(decimals - 3)) > u128::from(u64::MAX));
            assert_eq!(
                value_to_base_units_v1(max, decimals),
                Err(PoolV1ProgramError::ArithmeticOverflow.into()),
                "decimals {decimals}"
            );
        }
        // a smaller value still scales at 18 decimals; u32::MAX at 13 decimals overflows
        assert_eq!(value_to_base_units_v1(17_000, 18).unwrap(), 17_000u64 * 1_000_000_000_000_000);
        assert_eq!(
            value_to_base_units_v1(u32::MAX, 13),
            Err(PoolV1ProgramError::ArithmeticOverflow.into())
        );
    }

    #[test]
    fn withdrawal_plan_carries_the_scaled_amount_and_balances() {
        let key = |b: u8| Pubkey::new_from_array([b; 32]);
        for (decimals, unit) in [(3u8, 1u64), (6, 1_000), (9, 1_000_000)] {
            for value in [1u32, VALUE_LIMIT - 1] {
                let base = u64::from(value) * unit;
                let plan = withdrawal_plan_from_checked_values_v1(
                    key(1), key(2), key(3), key(4), value, base + 9, 4, decimals, 255,
                )
                .unwrap();
                assert_eq!(plan.amount, base);
                assert_eq!(plan.vault_after, 9);
                assert_eq!(plan.destination_after, 4 + base);
                assert_eq!(plan.instruction.data[0], SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT);
                assert_eq!(u64::from_le_bytes(plan.instruction.data[1..9].try_into().unwrap()), base);
                assert_eq!(plan.instruction.data[9], decimals);
                // a vault holding only `value` base units cannot pay value units above 3 decimals
                if decimals > 3 {
                    assert!(withdrawal_plan_from_checked_values_v1(
                        key(1), key(2), key(3), key(4), value, u64::from(value), 0, decimals, 255
                    )
                    .is_err());
                }
            }
        }
    }
}

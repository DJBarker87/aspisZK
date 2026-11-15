//! Native Solana entrypoint and exact Pool V1 account composition.
//!
//! The entrypoint deliberately has no `declare_id!`: the runtime-supplied
//! `program_id` is the sole PDA domain.  A release must pin that id outside
//! this crate before any client or deployment is considered compatible.

extern crate alloc;

#[cfg(target_os = "solana")]
use alloc::format;
use alloc::{vec, vec::Vec};
use aspis_statement::pool_v1::POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES;
#[cfg(target_os = "solana")]
use solana_program::instruction::get_stack_height;
use solana_program::instruction::TRANSACTION_LEVEL_STACK_HEIGHT;
#[allow(deprecated)]
use solana_program::system_instruction;
use solana_program::{
    account_info::AccountInfo,
    clock::Clock,
    entrypoint::ProgramResult,
    instruction::{AccountMeta, Instruction},
    program,
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
    sysvar::Sysvar,
};
use solana_sdk_ids::{
    bpf_loader, bpf_loader_upgradeable, loader_v4, native_loader, system_program,
};

use crate::{
    account_write::AccountCopyV1,
    error::PoolV1ProgramError,
    nullifier::NullifierMarkerPreparationV1,
    vault::{parse_legacy_token_account_v1, pool_v1_vault_authority_address,
        pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
        LEGACY_SPL_TOKEN_PROGRAM_ID, POOL_V1_VAULT_TOKEN_ACCOUNT_SEED},
};

#[cfg(feature = "pair-afterstate-evidence")]
use crate::{
    pair_dispatch::dispatch_pair_verified_afterstate_readonly_v1,
    pair_processor::{
        process_pair_private_transfer_with_verifier_v1, process_pair_withdrawal_with_verifier_v1,
    },
};

#[cfg(feature = "pair-forest-account-evidence")]
use crate::pair_forest::{
    process_pair_forest_checkpoint_with_runtime_v1, process_pair_forest_deposit_with_runtime_v1,
    process_pair_forest_initialize_with_runtime_v1, process_pair_forest_terminal_v1,
};

#[cfg(feature = "pair-forest-full-asf8-audit")]
use crate::pair_forest::process_pair_forest_terminal_full_asf8_v1;

const SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT: u8 = 18;

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

pub(crate) trait PoolCpiRuntimeV1 {
    fn invoke<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
    ) -> ProgramResult;

    fn invoke_signed<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
    ) -> ProgramResult;

    /// The call, then the owner, lamports and data of `account_infos[index]` after it (a CPI read boundary).
    fn invoke_copy_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        index: usize,
    ) -> Result<AccountCopyV1, ProgramError>;

    /// The call, then the copies of `account_infos[first]` and `account_infos[second]` after it.
    fn invoke_copy_two_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        first: usize,
        second: usize,
    ) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError>;

    /// The signed call, then the copies of `account_infos[first]` and `account_infos[second]` after it.
    fn invoke_signed_copy_two_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        first: usize,
        second: usize,
    ) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError>;
}

struct SolanaPoolCpiRuntimeV1;

impl PoolCpiRuntimeV1 for SolanaPoolCpiRuntimeV1 {
    fn invoke<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
    ) -> ProgramResult {
        program::invoke(instruction, account_infos)
    }

    fn invoke_signed<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
    ) -> ProgramResult {
        program::invoke_signed(instruction, account_infos, signer_seeds)
    }

    #[inline(always)]
    fn invoke_copy_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        index: usize,
    ) -> Result<AccountCopyV1, ProgramError> {
        crate::account_write::invoke_copy_v1(instruction, account_infos, index)
    }

    #[inline(always)]
    fn invoke_copy_two_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        first: usize,
        second: usize,
    ) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
        crate::account_write::invoke_copy_two_v1(instruction, account_infos, first, second)
    }

    #[inline(always)]
    fn invoke_signed_copy_two_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        first: usize,
        second: usize,
    ) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
        crate::account_write::invoke_signed_copy_two_v1(instruction, account_infos, signer_seeds, first, second)
    }
}

/// Test runtimes: the three CPI read boundary methods as the test runtime's own call, then the same copies as the
/// boundary functions of `account_write` take (the production instance delegates to those functions).
#[cfg(test)]
macro_rules! test_cpi_copy_methods {
    () => {
        fn invoke_copy_v1<'info>(
            &mut self,
            instruction: &solana_program::instruction::Instruction,
            account_infos: &[solana_program::account_info::AccountInfo<'info>],
            index: usize,
        ) -> Result<crate::account_write::AccountCopyV1, solana_program::program_error::ProgramError> {
            self.invoke(instruction, account_infos)?;
            crate::processor::account_copy_v1(&account_infos[index])
        }

        fn invoke_copy_two_v1<'info>(
            &mut self,
            instruction: &solana_program::instruction::Instruction,
            account_infos: &[solana_program::account_info::AccountInfo<'info>],
            first: usize,
            second: usize,
        ) -> Result<
            (crate::account_write::AccountCopyV1, crate::account_write::AccountCopyV1),
            solana_program::program_error::ProgramError,
        > {
            self.invoke(instruction, account_infos)?;
            Ok((
                crate::processor::account_copy_v1(&account_infos[first])?,
                crate::processor::account_copy_v1(&account_infos[second])?,
            ))
        }

        fn invoke_signed_copy_two_v1<'info>(
            &mut self,
            instruction: &solana_program::instruction::Instruction,
            account_infos: &[solana_program::account_info::AccountInfo<'info>],
            signer_seeds: &[&[&[u8]]],
            first: usize,
            second: usize,
        ) -> Result<
            (crate::account_write::AccountCopyV1, crate::account_write::AccountCopyV1),
            solana_program::program_error::ProgramError,
        > {
            self.invoke_signed(instruction, account_infos, signer_seeds)?;
            Ok((
                crate::processor::account_copy_v1(&account_infos[first])?,
                crate::processor::account_copy_v1(&account_infos[second])?,
            ))
        }
    };
}
#[cfg(test)]
pub(crate) use test_cpi_copy_methods;

/// The key, owner and flags of one account as plain values (no borrow is taken to read them). A handler reads them
/// before its first cross-program call: a call never changes an account's key, `is_signer`, `is_writable` or
/// `executable`, and changes the owner only of an account passed to it, whose owner after the call then comes from
/// the call's CPI read boundary (`AccountStateV1 { owner: copy.owner, ..state }`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AccountStateV1 {
    pub(crate) account_key: Pubkey,
    pub(crate) account_owner: Pubkey,
    pub(crate) account_is_signer: bool,
    pub(crate) account_is_writable: bool,
    pub(crate) account_executable: bool,
}

#[inline(always)]
pub(crate) fn account_state_v1(account: &AccountInfo<'_>) -> AccountStateV1 {
    AccountStateV1 {
        account_key: *account.key,
        account_owner: *account.owner,
        account_is_signer: account.is_signer,
        account_is_writable: account.is_writable,
        account_executable: account.executable,
    }
}

/// The owner, lamports and data of an account read directly, where no cross-program call precedes the read in the
/// handler (the same values a CPI read boundary returns after its call).
pub(crate) fn account_copy_v1(account: &AccountInfo<'_>) -> Result<AccountCopyV1, ProgramError> {
    let data = match account.try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok(AccountCopyV1 {
        copied_owner: *account.owner,
        copied_lamports: account.lamports(),
        copied_data: data.to_vec(),
    })
}

/// The owner, lamports and data emptiness of an account as values: what the creation helpers' fresh-account check
/// reads (`owner == System && data_is_empty()`, then `lamports()`), read before the handler's first call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FreshAccountValuesV1 {
    pub(crate) fresh_owner: Pubkey,
    pub(crate) fresh_lamports: u64,
    pub(crate) fresh_data_is_empty: bool,
}

#[inline(always)]
pub(crate) fn fresh_account_values_v1(account: &AccountInfo<'_>) -> FreshAccountValuesV1 {
    FreshAccountValuesV1 {
        fresh_owner: *account.owner,
        fresh_lamports: account.lamports(),
        fresh_data_is_empty: account.data_is_empty(),
    }
}

/// The state standing for an account that a slice does not hold (never compared).
pub(crate) fn absent_account_state_v1() -> AccountStateV1 {
    AccountStateV1 {
        account_key: Pubkey::new_from_array([0u8; 32]),
        account_owner: Pubkey::new_from_array([0u8; 32]),
        account_is_signer: false,
        account_is_writable: false,
        account_executable: false,
    }
}

/// `state` with the owner of `copy` (the owner after a call that may have changed it).
#[inline(always)]
pub(crate) fn state_after_copy_v1(state: &AccountStateV1, copy: &AccountCopyV1) -> AccountStateV1 {
    AccountStateV1 {
        account_key: state.account_key,
        account_owner: copy.copied_owner,
        account_is_signer: state.account_is_signer,
        account_is_writable: state.account_is_writable,
        account_executable: state.account_executable,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FreshPdaPreparationV1 {
    CreateOrAllocateSystemOwned,
    ProgramOwnedZeroed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VaultPreparationV1 {
    CreateAndInitialize,
    InitializedEmpty,
}

fn solana_sha256(inputs: &[&[u8]]) -> [u8; 32] {
    solana_program::hash::hashv(inputs).to_bytes()
}

fn supported_program_loader(owner: &Pubkey) -> bool {
    owner == &bpf_loader::id()
        || owner == &bpf_loader_upgradeable::id()
        || owner == &loader_v4::id()
}

/// The key of `accounts[index]`, or the zero key past the end. A conditional write into a key array in a function
/// that holds AccountInfo values is rejected by the translator (nested borrows at the join); this helper returns a
/// plain value instead.
pub(crate) fn account_key_or_zero(accounts: &[AccountInfo<'_>], index: usize) -> Pubkey {
    if index < accounts.len() {
        *accounts[index].key
    } else {
        Pubkey::new_from_array([0u8; 32])
    }
}

/// Largest account list `require_unique_accounts` accepts. Every caller first requires an exact account count no
/// larger than this (terminal at most 18, initialize 14, checkpoint 12, deposit at most 11).
pub(crate) const UNIQUE_ACCOUNTS_MAX: usize = 18;

/// Pairwise scan over plain keys, in the order of the former nested loop (left ascending, then right ascending);
/// stops at the first repeated pair.
pub(crate) fn keys_repeat(keys: &[Pubkey; UNIQUE_ACCOUNTS_MAX], count: usize) -> bool {
    // One loop over the (left, right) pairs; a nested loop is rejected by the translator (nested borrows in the
    // loop join).
    let mut repeat = false;
    let mut left = 0;
    let mut right = 1;
    while !repeat && left < count {
        if right < count {
            repeat = keys[left] == keys[right];
            right += 1;
        } else {
            left += 1;
            right = left + 1;
        }
    }
    repeat
}

pub(crate) fn require_unique_accounts(accounts: &[AccountInfo<'_>]) -> ProgramResult {
    // The translator rejects any loop in a function that holds an
    // AccountInfo, so the keys are copied, written out without a loop, through `account_key_or_zero` into a plain array, and the
    // pairwise scan runs in a helper that sees only that array. A list longer than UNIQUE_ACCOUNTS_MAX is rejected
    // with the duplicate error; no caller can pass one (each requires an exact count of at most 18 first).
    let count = accounts.len();
    if count > UNIQUE_ACCOUNTS_MAX {
        return Err(ProgramError::InvalidArgument);
    }
    let keys: [Pubkey; UNIQUE_ACCOUNTS_MAX] = [
        account_key_or_zero(accounts, 0),
        account_key_or_zero(accounts, 1),
        account_key_or_zero(accounts, 2),
        account_key_or_zero(accounts, 3),
        account_key_or_zero(accounts, 4),
        account_key_or_zero(accounts, 5),
        account_key_or_zero(accounts, 6),
        account_key_or_zero(accounts, 7),
        account_key_or_zero(accounts, 8),
        account_key_or_zero(accounts, 9),
        account_key_or_zero(accounts, 10),
        account_key_or_zero(accounts, 11),
        account_key_or_zero(accounts, 12),
        account_key_or_zero(accounts, 13),
        account_key_or_zero(accounts, 14),
        account_key_or_zero(accounts, 15),
        account_key_or_zero(accounts, 16),
        account_key_or_zero(accounts, 17),
    ];
    if keys_repeat(&keys, count) {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

#[cfg(test)]
mod x2b_unique_accounts_differential {
    use super::*;

    /// The frozen body of `require_unique_accounts` (commit 3d700effcabe), kept for comparison.
    fn frozen_require_unique_accounts(accounts: &[AccountInfo<'_>]) -> ProgramResult {
        for left in 0..accounts.len() {
            for right in left + 1..accounts.len() {
                if accounts[left].key == accounts[right].key {
                    return Err(ProgramError::InvalidArgument);
                }
            }
        }
        Ok(())
    }

    fn next(state: &mut u64) -> u64 {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *state >> 33
    }

    fn check(keys: &[Pubkey]) {
        let owner = Pubkey::new_from_array([9u8; 32]);
        let mut lamports = [0u64; UNIQUE_ACCOUNTS_MAX];
        let mut data = [[0u8; 1]; UNIQUE_ACCOUNTS_MAX];
        let mut infos = alloc::vec::Vec::new();
        for ((key, lamport), datum) in keys.iter().zip(lamports.iter_mut()).zip(data.iter_mut()) {
            infos.push(AccountInfo::new(key, false, false, lamport, datum, &owner, false, 0));
        }
        assert_eq!(require_unique_accounts(&infos), frozen_require_unique_accounts(&infos), "{keys:?}");
    }

    #[test]
    fn same_result_as_frozen_loop() {
        let mut state = 0x5eed_u64;
        for count in 0..=UNIQUE_ACCOUNTS_MAX {
            // all distinct
            let distinct: alloc::vec::Vec<Pubkey> =
                (0..count).map(|i| Pubkey::new_from_array([i as u8 + 1; 32])).collect();
            check(&distinct);
            // every single duplicated pair, including first/last positions
            for left in 0..count {
                for right in left + 1..count {
                    let mut keys = distinct.clone();
                    keys[right] = keys[left];
                    check(&keys);
                }
            }
            // random keys from a small alphabet (frequent repeats) and from a large one
            for _ in 0..200 {
                let small: alloc::vec::Vec<Pubkey> = (0..count)
                    .map(|_| Pubkey::new_from_array([(next(&mut state) % 6) as u8; 32]))
                    .collect();
                check(&small);
                let large: alloc::vec::Vec<Pubkey> = (0..count)
                    .map(|_| {
                        let mut b = [0u8; 32];
                        b[..8].copy_from_slice(&next(&mut state).to_le_bytes());
                        Pubkey::new_from_array(b)
                    })
                    .collect();
                check(&large);
            }
        }
    }
}

pub(crate) fn require_payer_and_system_program(
    payer: &AccountInfo<'_>,
    system_program_account: &AccountInfo<'_>,
) -> ProgramResult {
    require_payer_and_system_program_values(&account_state_v1(payer), &account_state_v1(system_program_account))
}

/// The check of `require_payer_and_system_program` (frozen order and errors) on the two accounts' values.
pub(crate) fn require_payer_and_system_program_values(
    payer: &AccountStateV1,
    system_program_account: &AccountStateV1,
) -> ProgramResult {
    if !payer.account_is_signer
        || !payer.account_is_writable
        || payer.account_executable
        || payer.account_owner != system_program::id()
    {
        return Err(PoolV1ProgramError::InvalidPayer.into());
    }
    if system_program_account.account_key != system_program::id()
        || system_program_account.account_owner != native_loader::id()
        || !system_program_account.account_executable
        || system_program_account.account_is_signer
        || system_program_account.account_is_writable
    {
        return Err(PoolV1ProgramError::InvalidSystemProgram.into());
    }
    Ok(())
}

pub(crate) fn plan_fresh_program_pda(
    account: &AccountInfo<'_>,
    program_id: &Pubkey,
    expected_address: &Pubkey,
    exact_bytes: usize,
) -> Result<FreshPdaPreparationV1, ProgramError> {
    if *account.key != *expected_address
        || account.executable
        || account.is_signer
        || !account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    if *account.owner == *program_id {
        let data = match account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        if data.len() != exact_bytes || !crate::history::page_bytes_are_zero(&data) {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        Ok(FreshPdaPreparationV1::ProgramOwnedZeroed)
    } else if *account.owner == system_program::id() && account.data_is_empty() {
        Ok(FreshPdaPreparationV1::CreateOrAllocateSystemOwned)
    } else {
        Err(PoolV1ProgramError::InvalidFreshAccount.into())
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    payer_state: &AccountStateV1,
    account: &AccountInfo<'info>,
    account_values: &FreshAccountValuesV1,
    system_program_account: &AccountInfo<'info>,
    system_state: &AccountStateV1,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    let rent = Rent::get()?;
    create_or_allocate_pda_with_rent(
        runtime,
        payer,
        payer_state,
        account,
        account_values,
        system_program_account,
        system_state,
        exact_bytes,
        owner,
        signer_seeds,
        &rent,
    )
}

/// Create (or top up, allocate and assign) the System-owned empty `account` as a PDA of `owner`.
///
/// Values (round 2f, CPI read boundary): the frozen function read the payer, the System program and the account from
/// their `AccountInfo`s; here `payer_state` and `system_state` are their keys, owners and flags and `account_values` is
/// the account's owner, lamports and data emptiness, all as they are when the function starts (read by the caller before its
/// first call, or taken from the copy an earlier call returned). The checks are the frozen ones, in the frozen order,
/// with the frozen errors; the calls are the frozen calls. The last call of each branch is a CPI read boundary, which
/// returns the payer's and the account's owner, lamports and data after it: (payer, account).
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda_with_rent<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    payer_state: &AccountStateV1,
    account: &AccountInfo<'info>,
    account_values: &FreshAccountValuesV1,
    system_program_account: &AccountInfo<'info>,
    system_state: &AccountStateV1,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
    rent: &Rent,
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    require_payer_and_system_program_values(payer_state, system_state)?;
    if account_values.fresh_owner != system_program::id() || !account_values.fresh_data_is_empty {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    let required_lamports = rent.minimum_balance(exact_bytes).max(1);
    let infos = [
        payer.clone(),
        account.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [signer_seeds];
    if account_values.fresh_lamports == 0 {
        runtime.invoke_signed_copy_two_v1(
            &system_instruction::create_account(
                payer.key,
                account.key,
                required_lamports,
                exact_bytes as u64,
                owner,
            ),
            &infos,
            &signer_seed_sets,
            0,
            1,
        )
    } else {
        let deficit = required_lamports.saturating_sub(account_values.fresh_lamports);
        if deficit != 0 {
            runtime.invoke(
                &system_instruction::transfer(payer.key, account.key, deficit),
                &infos,
            )?;
        }
        runtime.invoke_signed(
            &system_instruction::allocate(account.key, exact_bytes as u64),
            &infos,
            &signer_seed_sets,
        )?;
        runtime.invoke_signed_copy_two_v1(
            &system_instruction::assign(account.key, owner),
            &infos,
            &signer_seed_sets,
            0,
            1,
        )
    }
}

/// `create_with_seed` counterpart of [`create_or_allocate_pda_with_rent`]
/// (B1 marker). `base` is a Pool PDA that signs with `base_signer_seeds`;
/// `account` must be `create_with_seed(base, seed, owner)` (the System
/// program re-derives and checks it). A System-owned empty account with no
/// lamports is created with `CreateAccountWithSeed`; a prefunded one (anyone
/// may send lamports to the address first) is topped up with `Transfer` and
/// then given its space and owner with `AllocateWithSeed` and
/// `AssignWithSeed`. Values and the returned copies (payer, account) as for
/// [`create_or_allocate_pda_with_rent`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_with_seed_with_rent<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    payer_state: &AccountStateV1,
    account: &AccountInfo<'info>,
    account_values: &FreshAccountValuesV1,
    base: &AccountInfo<'info>,
    seed: &str,
    system_program_account: &AccountInfo<'info>,
    system_state: &AccountStateV1,
    exact_bytes: usize,
    owner: &Pubkey,
    base_signer_seeds: &[&[u8]],
    rent: &Rent,
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    require_payer_and_system_program_values(payer_state, system_state)?;
    if account_values.fresh_owner != system_program::id() || !account_values.fresh_data_is_empty {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    let required_lamports = rent.minimum_balance(exact_bytes).max(1);
    let infos = [
        payer.clone(),
        account.clone(),
        base.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [base_signer_seeds];
    if account_values.fresh_lamports == 0 {
        runtime.invoke_signed_copy_two_v1(
            &system_instruction::create_account_with_seed(
                payer.key,
                account.key,
                base.key,
                seed,
                required_lamports,
                exact_bytes as u64,
                owner,
            ),
            &infos,
            &signer_seed_sets,
            0,
            1,
        )
    } else {
        let deficit = required_lamports.saturating_sub(account_values.fresh_lamports);
        if deficit != 0 {
            runtime.invoke(
                &system_instruction::transfer(payer.key, account.key, deficit),
                &infos,
            )?;
        }
        runtime.invoke_signed(
            &system_instruction::allocate_with_seed(
                account.key,
                base.key,
                seed,
                exact_bytes as u64,
                owner,
            ),
            &infos,
            &signer_seed_sets,
        )?;
        runtime.invoke_signed_copy_two_v1(
            &system_instruction::assign_with_seed(account.key, base.key, seed, owner),
            &infos,
            &signer_seed_sets,
            0,
            1,
        )
    }
}

pub(crate) fn require_token_program_account(account: &AccountInfo<'_>) -> ProgramResult {
    if account.key != &LEGACY_SPL_TOKEN_PROGRAM_ID
        || !account.executable
        || account.is_signer
        || account.is_writable
        || !supported_program_loader(account.owner)
    {
        return Err(PoolV1ProgramError::InvalidTokenProgram.into());
    }
    Ok(())
}

fn require_initialized_empty_vault(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountInfo<'_>,
) -> ProgramResult {
    let data = match vault_account.try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    require_initialized_empty_vault_values(program_id, pool, mint, &account_state_v1(vault_account), &data)
}

/// The check of `require_initialized_empty_vault` (frozen order and errors) on the vault's key, owner and flags and
/// its data, as values.
fn require_initialized_empty_vault_values(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountStateV1,
    vault_data: &[u8],
) -> ProgramResult {
    if vault_account.account_key != pool_v1_vault_token_account_address(program_id, pool).0
        || vault_account.account_owner != LEGACY_SPL_TOKEN_PROGRAM_ID
        || vault_account.account_executable
        || vault_account.account_is_signer
        || !vault_account.account_is_writable
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    let parsed = parse_legacy_token_account_v1(vault_data)?;
    if parsed.mint != *mint
        || parsed.authority != pool_v1_vault_authority_address(program_id, pool).0
        || parsed.amount != 0
        || parsed.has_delegate
        || parsed.is_native
        || parsed.delegated_amount != 0
        || parsed.has_close_authority
    {
        return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
    }
    Ok(())
}

pub(crate) fn plan_vault_initialization(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountInfo<'_>,
) -> Result<VaultPreparationV1, ProgramError> {
    if *vault_account.key != pool_v1_vault_token_account_address(program_id, pool).0
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if *vault_account.owner == system_program::id() && vault_account.data_is_empty() {
        Ok(VaultPreparationV1::CreateAndInitialize)
    } else {
        require_initialized_empty_vault(program_id, pool, mint, vault_account)?;
        Ok(VaultPreparationV1::InitializedEmpty)
    }
}

/// The vault's creation and `InitializeAccount3`, then its check. Values (round 2f): `vault_state` is the vault's
/// key, owner and flags, `vault_values` its owner, lamports and data emptiness, and `payer_state`, `system_state` the payer's and
/// the System program's key, owner and flags, as they are when the function starts. The check after the
/// `InitializeAccount3` call runs on the vault's owner and data that the call's CPI read boundary returns.
#[allow(clippy::too_many_arguments)]
pub(crate) fn initialize_vault_account<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &AccountInfo<'info>,
    vault_account: &AccountInfo<'info>,
    vault_state: &AccountStateV1,
    vault_values: &FreshAccountValuesV1,
    token_program: &AccountInfo<'info>,
    payer: &AccountInfo<'info>,
    payer_state: &AccountStateV1,
    system_program_account: &AccountInfo<'info>,
    system_state: &AccountStateV1,
    preparation: VaultPreparationV1,
) -> ProgramResult {
    if preparation == VaultPreparationV1::InitializedEmpty {
        return Ok(());
    }
    let (_, bump) = pool_v1_vault_token_account_address(program_id, pool);
    let bump_seed = [bump];
    let seeds: &[&[u8]] = &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref(), &bump_seed];
    create_or_allocate_pda(
        runtime,
        payer,
        payer_state,
        vault_account,
        vault_values,
        system_program_account,
        system_state,
        LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
        &LEGACY_SPL_TOKEN_PROGRAM_ID,
        seeds,
    )?;

    let authority = pool_v1_vault_authority_address(program_id, pool).0;
    let mut data = Vec::with_capacity(33);
    data.push(SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT);
    data.extend_from_slice(authority.as_ref());
    let instruction = Instruction {
        program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(*vault_account.key, false),
            AccountMeta::new_readonly(*mint.key, false),
        ],
        data,
    };
    let initialized = runtime.invoke_copy_v1(
        &instruction,
        &[vault_account.clone(), mint.clone(), token_program.clone()],
        0,
    )?;
    require_initialized_empty_vault_values(
        program_id,
        pool,
        mint.key,
        &state_after_copy_v1(vault_state, &initialized),
        &initialized.copied_data,
    )
}

/// Create the pair-forest (B1) marker at `create_with_seed(master, seed,
/// program_id)` if it is still System-owned, signing as the master PDA
/// (`master_signer_seeds` = master seeds with the stored, authenticated
/// bump). The key was authenticated by the plan, so the re-check derives no
/// address: it only requires the now Pool-owned, exact-size, zeroed,
/// rent-exempt image.
///
/// Values (round 2f): `marker_state`, `payer_state`, `system_state` are the three accounts' keys, owners and flags,
/// read before this function (the first cross-program call of the settlement is the creation below). The re-check
/// runs on the marker's owner, lamports and data returned by the creation's CPI read boundary, or, when no creation
/// is needed (no call), read here directly. Returns the plan and the marker's data length, which the write stage
/// checks after the later calls (the marker is passed to no later call).
#[allow(clippy::too_many_arguments)]
#[cfg(feature = "pair-forest-account-evidence")]
pub(crate) fn create_pair_forest_nullifier_marker_if_needed_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    master_account: &AccountInfo<'info>,
    master_signer_seeds: &[&[u8]],
    marker_account: &AccountInfo<'info>,
    marker_state: &AccountStateV1,
    payer: &AccountInfo<'info>,
    payer_state: &AccountStateV1,
    system_program_account: &AccountInfo<'info>,
    system_state: &AccountStateV1,
    planned: crate::nullifier::PlannedPairForestNullifierMarkerV1,
    rent: &Rent,
) -> Result<(crate::nullifier::PlannedPairForestNullifierMarkerV1, usize), ProgramError> {
    let marker = if planned.preparation() == NullifierMarkerPreparationV1::CreateOrAllocateSystemOwned {
        let (_, created) = create_or_allocate_with_seed_with_rent(
            runtime,
            payer,
            payer_state,
            marker_account,
            &fresh_account_values_v1(marker_account),
            master_account,
            crate::nullifier::pool_v1_pair_forest_marker_seed_str_v1(planned.seed())?,
            system_program_account,
            system_state,
            POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
            program_id,
            master_signer_seeds,
            rent,
        )?;
        created
    } else {
        match account_copy_v1(marker_account) {
            Ok(copy) => copy,
            Err(err) => return Err(err),
        }
    };
    if crate::nullifier::recheck_pair_forest_nullifier_marker_values_v1(
        program_id,
        &state_after_copy_v1(marker_state, &marker),
        &marker.copied_data,
    )? != NullifierMarkerPreparationV1::PopulateProgramOwnedZeroed
        || !rent.is_exempt(marker.copied_lamports, POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES)
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok((planned, marker.copied_data.len()))
}

/// Exact native Pool dispatcher. Return data is cleared at entry and again on
/// every error, so an accepted verifier's intermediate `ASVS` cannot escape a
/// later failed marker/tree/vault transition.
#[inline(never)]
pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> ProgramResult {
    program::set_return_data(&[]);
    // The finalized wallet/indexer authenticates transaction-level Pool
    // instructions.  Rejecting CPI here prevents an inner invocation from
    // advancing the append-only tree without a corresponding top-level scan
    // record.  Host unit tests exercise the pure predicate below; LiteSVM and
    // validator release gates exercise the production syscall.
    require_transaction_level_invocation_v1(runtime_stack_height_v1())?;
    // A length check and a range index instead of `get(..4).ok_or(..)?` (`ok_or` does not
    // elaborate on the native library); `get(..4)` is None exactly when the length is below 4.
    if instruction_data.len() < 4 {
        return Err(ProgramError::InvalidInstructionData);
    }
    // Translatable form (inference row): the dispatch chain is a helper. Its outer error is an early `?` exit of the frozen
    // chain (a sysvar read), returned as before without the second `set_return_data`; its inner value is the
    // handler's result. With the chain inlined, the translator propagated the final `Err` literal into `is_err` and
    // its type argument could not be inferred.
    let result = match dispatch_pool_instruction_v1(program_id, accounts, instruction_data) {
        Ok(result) => result,
        Err(err) => return Err(err),
    };
    if result.is_err() {
        program::set_return_data(&[]);
    }
    result
}

/// The frozen dispatch chain of `process_instruction`, unchanged, as a helper (see the caller).
#[inline(always)]
fn dispatch_pool_instruction_v1(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> Result<ProgramResult, ProgramError> {
    let magic = &instruction_data[..4];
    let mut runtime = SolanaPoolCpiRuntimeV1;
    Ok(if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8I" {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            process_pair_forest_initialize_with_runtime_v1(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8C" {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            process_pair_forest_checkpoint_with_runtime_v1(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"AS8D" {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            process_pair_forest_deposit_with_runtime_v1(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == b"ASQ8" {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let slot = Clock::get()?.slot;
            let rent = Rent::get()?;
            process_pair_forest_terminal_v1(
                program_id,
                accounts,
                instruction_data,
                slot,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-full-asf8-audit") && magic == b"ASF8" {
        #[cfg(feature = "pair-forest-full-asf8-audit")]
        {
            let slot = Clock::get()?.slot;
            let rent = Rent::get()?;
            process_pair_forest_terminal_full_asf8_v1(
                program_id,
                accounts,
                instruction_data,
                slot,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-full-asf8-audit"))]
        unreachable!()
    } else if cfg!(feature = "pair-afterstate-evidence")
        && magic == crate::instruction::POOL_V1_PAIR_PRIVATE_TRANSFER_INSTRUCTION_MAGIC
    {
        #[cfg(feature = "pair-afterstate-evidence")]
        {
            let slot = Clock::get()?.slot;
            process_pair_private_transfer_with_verifier_v1(
                program_id,
                accounts,
                instruction_data,
                slot,
                solana_sha256,
                dispatch_pair_verified_afterstate_readonly_v1,
                program::set_return_data,
            )
        }
        #[cfg(not(feature = "pair-afterstate-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-afterstate-evidence")
        && magic == crate::instruction::POOL_V1_PAIR_WITHDRAWAL_INSTRUCTION_MAGIC
    {
        #[cfg(feature = "pair-afterstate-evidence")]
        {
            let slot = Clock::get()?.slot;
            process_pair_withdrawal_with_verifier_v1(
                program_id,
                accounts,
                instruction_data,
                slot,
                solana_sha256,
                &mut runtime,
                dispatch_pair_verified_afterstate_readonly_v1,
                program::set_return_data,
            )
        }
        #[cfg(not(feature = "pair-afterstate-evidence"))]
        unreachable!()
    } else {
        Err(ProgramError::InvalidInstructionData)
    })
}

/// Translatable form (target_os audit): the runtime boundary is this one call. On the deployed target it
/// is the stack-height syscall; off chain (host tests, the translator's host-target compilation)
/// every invocation is treated as transaction-level, which is what the host build did before
/// (the check was absent there). The check itself is ordinary code on every target.
#[inline(always)]
fn runtime_stack_height_v1() -> usize {
    #[cfg(target_os = "solana")]
    {
        get_stack_height()
    }
    #[cfg(not(target_os = "solana"))]
    {
        TRANSACTION_LEVEL_STACK_HEIGHT
    }
}

#[inline(always)]
fn require_transaction_level_invocation_v1(stack_height: usize) -> ProgramResult {
    if stack_height != TRANSACTION_LEVEL_STACK_HEIGHT {
        return Err(PoolV1ProgramError::CpiInvocationForbidden.into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
fn public_dispatch_rejects_short_and_unknown_instruction_headers() {
        let program_id = Pubkey::new_unique();
        assert_eq!(
            process_instruction(&program_id, &[], b"ASP"),
            Err(ProgramError::InvalidInstructionData)
        );
        assert_eq!(
            process_instruction(&program_id, &[], b"NOPE"),
            Err(ProgramError::InvalidInstructionData)
        );
    }
    #[test]
fn transaction_level_gate_rejects_every_cpi_stack_height() {
        assert_eq!(
            require_transaction_level_invocation_v1(TRANSACTION_LEVEL_STACK_HEIGHT),
            Ok(())
        );
        for stack_height in [
            0,
            TRANSACTION_LEVEL_STACK_HEIGHT + 1,
            TRANSACTION_LEVEL_STACK_HEIGHT + 2,
            usize::MAX,
        ] {
            assert_eq!(
                require_transaction_level_invocation_v1(stack_height),
                Err(PoolV1ProgramError::CpiInvocationForbidden.into())
            );
        }
    }
    #[test]
    fn removed_legacy_instruction_magics_are_rejected() {
        let program_id = Pubkey::new_unique();
        for magic in [b"ASIN", b"ASDI", b"ASPT", b"ASWD", b"ASPP", b"ASPF", b"ASPX"] {
            for length in [4usize, 184, 512, 1880] {
                let mut bytes = std::vec![0u8; length];
                bytes[..4].copy_from_slice(magic);
                assert_eq!(process_instruction(&program_id, &[], &bytes),
                    Err(ProgramError::InvalidInstructionData), "{:?}, length {}", magic, length);
            }
        }
    }

}

/// Round 2f test support: owned account fixtures, snapshots of every account an `AccountInfo` list shows, and a test
/// runtime that applies the System and SPL Token instructions the Pool sends to the `AccountInfo` values it is given
/// (the runtime's write-back is modelled by changing those values in place), records every call, and can fail a chosen
/// call. Used by the differential tests of the round 2f rewrites.
#[cfg(test)]
pub(crate) mod x2f_test_support {
    use super::*;
    use std::{boxed::Box, format, string::String, vec::Vec};

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct Fixture {
        pub(crate) key: Pubkey,
        pub(crate) owner: Pubkey,
        pub(crate) lamports: u64,
        pub(crate) data: Vec<u8>,
        pub(crate) signer: bool,
        pub(crate) writable: bool,
        pub(crate) executable: bool,
    }

    impl Fixture {
        pub(crate) fn new(key: Pubkey, owner: Pubkey, lamports: u64, data: Vec<u8>) -> Self {
            Self { key, owner, lamports, data, signer: false, writable: true, executable: false }
        }

        pub(crate) fn info(&mut self) -> AccountInfo<'_> {
            AccountInfo::new(
                &self.key,
                self.signer,
                self.writable,
                &mut self.lamports,
                &mut self.data,
                &self.owner,
                self.executable,
                0,
            )
        }
    }

    /// Every account as the `AccountInfo` shows it: key, owner, lamports, complete data, and the three flags.
    pub(crate) fn snapshot(infos: &[AccountInfo<'_>]) -> Vec<(Pubkey, Pubkey, u64, Vec<u8>, bool, bool, bool)> {
        infos
            .iter()
            .map(|info| {
                (
                    *info.key,
                    *info.owner,
                    info.lamports(),
                    info.try_borrow_data().map(|data| data.to_vec()).unwrap_or_default(),
                    info.is_signer,
                    info.is_writable,
                    info.executable,
                )
            })
            .collect()
    }

    pub(crate) struct MockCpi {
        pub(crate) calls: Vec<String>,
        pub(crate) fail_at: Option<usize>,
    }

    impl MockCpi {
        pub(crate) fn new(fail_at: Option<usize>) -> Self {
            Self { calls: Vec::new(), fail_at }
        }

        fn find<'a, 'info>(infos: &'a [AccountInfo<'info>], key: &Pubkey) -> Result<&'a AccountInfo<'info>, ProgramError> {
            infos.iter().find(|info| info.key == key).ok_or(ProgramError::NotEnoughAccountKeys)
        }

        fn u64_at(data: &[u8], at: usize) -> u64 {
            u64::from_le_bytes(data[at..at + 8].try_into().unwrap())
        }

        fn key_at(data: &[u8], at: usize) -> Pubkey {
            Pubkey::new_from_array(data[at..at + 32].try_into().unwrap())
        }

        fn set_data(info: &AccountInfo<'_>, len: usize) {
            let data: &'static mut [u8] = Box::leak(std::vec![0u8; len].into_boxed_slice());
            *info.data.borrow_mut() = data;
        }

        fn move_lamports(from: &AccountInfo<'_>, to: &AccountInfo<'_>, lamports: u64) -> ProgramResult {
            let mut from_lamports = from.try_borrow_mut_lamports()?;
            if **from_lamports < lamports {
                return Err(ProgramError::InsufficientFunds);
            }
            **from_lamports -= lamports;
            drop(from_lamports);
            let mut to_lamports = to.try_borrow_mut_lamports()?;
            **to_lamports = (**to_lamports).checked_add(lamports).ok_or(ProgramError::ArithmeticOverflow)?;
            Ok(())
        }

        /// `[base 32][seed length u64][seed]` after the 4-byte tag; returns the offset after the seed.
        fn after_seed(data: &[u8]) -> usize {
            let length = Self::u64_at(data, 36) as usize;
            44 + length
        }

        pub(crate) fn apply(&mut self, ix: &Instruction, infos: &[AccountInfo<'_>], signed: bool) -> ProgramResult {
            let n = self.calls.len();
            self.calls.push(format!(
                "{} signed={} program={} accounts={:?} infos={:?} data={:?}",
                n,
                signed,
                ix.program_id,
                ix.accounts.iter().map(|meta| (meta.pubkey, meta.is_signer, meta.is_writable)).collect::<Vec<_>>(),
                infos.iter().map(|info| *info.key).collect::<Vec<_>>(),
                ix.data
            ));
            if self.fail_at == Some(n) {
                return Err(ProgramError::Custom(0xfa11));
            }
            let d = &ix.data;
            if ix.program_id == system_program::id() {
                match u32::from_le_bytes(d[..4].try_into().unwrap()) {
                    0 => {
                        let (lamports, space, owner) = (Self::u64_at(d, 4), Self::u64_at(d, 12), Self::key_at(d, 20));
                        let from = Self::find(infos, &ix.accounts[0].pubkey)?;
                        let to = Self::find(infos, &ix.accounts[1].pubkey)?;
                        if to.lamports() != 0 || !to.data_is_empty() || *to.owner != system_program::id() {
                            return Err(ProgramError::AccountAlreadyInitialized);
                        }
                        Self::move_lamports(from, to, lamports)?;
                        Self::set_data(to, space as usize);
                        to.assign(&owner);
                        Ok(())
                    }
                    1 => {
                        let to = Self::find(infos, &ix.accounts[0].pubkey)?;
                        to.assign(&Self::key_at(d, 4));
                        Ok(())
                    }
                    2 => {
                        let from = Self::find(infos, &ix.accounts[0].pubkey)?;
                        let to = Self::find(infos, &ix.accounts[1].pubkey)?;
                        Self::move_lamports(from, to, Self::u64_at(d, 4))
                    }
                    8 => {
                        let to = Self::find(infos, &ix.accounts[0].pubkey)?;
                        Self::set_data(to, Self::u64_at(d, 4) as usize);
                        Ok(())
                    }
                    3 => {
                        let at = Self::after_seed(d);
                        let (lamports, space, owner) = (Self::u64_at(d, at), Self::u64_at(d, at + 8), Self::key_at(d, at + 16));
                        let from = Self::find(infos, &ix.accounts[0].pubkey)?;
                        let to = Self::find(infos, &ix.accounts[1].pubkey)?;
                        if to.lamports() != 0 || !to.data_is_empty() || *to.owner != system_program::id() {
                            return Err(ProgramError::AccountAlreadyInitialized);
                        }
                        Self::move_lamports(from, to, lamports)?;
                        Self::set_data(to, space as usize);
                        to.assign(&owner);
                        Ok(())
                    }
                    9 => {
                        let at = Self::after_seed(d);
                        let to = Self::find(infos, &ix.accounts[0].pubkey)?;
                        Self::set_data(to, Self::u64_at(d, at) as usize);
                        to.assign(&Self::key_at(d, at + 8));
                        Ok(())
                    }
                    10 => {
                        let at = Self::after_seed(d);
                        let to = Self::find(infos, &ix.accounts[0].pubkey)?;
                        to.assign(&Self::key_at(d, at));
                        Ok(())
                    }
                    _ => Err(ProgramError::InvalidInstructionData),
                }
            } else if ix.program_id == LEGACY_SPL_TOKEN_PROGRAM_ID && d.first() == Some(&18) {
                let account = Self::find(infos, &ix.accounts[0].pubkey)?;
                if *account.owner != LEGACY_SPL_TOKEN_PROGRAM_ID || account.data_len() != LEGACY_SPL_TOKEN_ACCOUNT_BYTES {
                    return Err(ProgramError::InvalidAccountData);
                }
                let mut data = account.try_borrow_mut_data()?;
                data[..32].copy_from_slice(ix.accounts[1].pubkey.as_ref());
                data[32..64].copy_from_slice(&d[1..33]);
                data[108] = 1;
                Ok(())
            } else {
                Err(ProgramError::IncorrectProgramId)
            }
        }
    }

    impl PoolCpiRuntimeV1 for MockCpi {
        fn invoke<'info>(&mut self, instruction: &Instruction, account_infos: &[AccountInfo<'info>]) -> ProgramResult {
            self.apply(instruction, account_infos, false)
        }

        fn invoke_signed<'info>(
            &mut self,
            instruction: &Instruction,
            account_infos: &[AccountInfo<'info>],
            _signer_seeds: &[&[&[u8]]],
        ) -> ProgramResult {
            self.apply(instruction, account_infos, true)
        }

        crate::processor::test_cpi_copy_methods!();
    }

    /// A small deterministic generator for test inputs.
    pub(crate) fn next(state: &mut u64) -> u64 {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *state >> 33
    }
}

/// Round 2f differential tests: each rewritten function of this module against its frozen body (3d700effcab), kept
/// verbatim below (only renamed with a `frozen_` prefix and calling the other frozen bodies), on constructed inputs
/// that include every rejection the function can return. Compared: the result, the calls made (program, account
/// metas, infos, data, signed or not, in order), and the key, owner, lamports, data and flags of every account
/// afterwards.
#[cfg(test)]
mod x2f_cpi_read_differential {
    use super::x2f_test_support::{next, snapshot, Fixture, MockCpi};
    use super::*;
    use std::{vec, vec::Vec};

    // ---- frozen bodies (3d700effcab), verbatim apart from the names ----

    fn frozen_require_payer_and_system_program(
        payer: &AccountInfo<'_>,
        system_program_account: &AccountInfo<'_>,
    ) -> ProgramResult {
        if !payer.is_signer
            || !payer.is_writable
            || payer.executable
            || payer.owner != &system_program::id()
        {
            return Err(PoolV1ProgramError::InvalidPayer.into());
        }
        if system_program_account.key != &system_program::id()
            || system_program_account.owner != &native_loader::id()
            || !system_program_account.executable
            || system_program_account.is_signer
            || system_program_account.is_writable
        {
            return Err(PoolV1ProgramError::InvalidSystemProgram.into());
        }
        Ok(())
    }

    fn frozen_create_or_allocate_pda_with_rent<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        signer_seeds: &[&[u8]],
        rent: &Rent,
    ) -> ProgramResult {
        frozen_require_payer_and_system_program(payer, system_program_account)?;
        if account.owner != &system_program::id() || !account.data_is_empty() {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        let required_lamports = rent.minimum_balance(exact_bytes).max(1);
        let infos = [
            payer.clone(),
            account.clone(),
            system_program_account.clone(),
        ];
        let signer_seed_sets = [signer_seeds];
        if account.lamports() == 0 {
            runtime.invoke_signed(
                &system_instruction::create_account(
                    payer.key,
                    account.key,
                    required_lamports,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
        } else {
            let deficit = required_lamports.saturating_sub(account.lamports());
            if deficit != 0 {
                runtime.invoke(
                    &system_instruction::transfer(payer.key, account.key, deficit),
                    &infos,
                )?;
            }
            runtime.invoke_signed(
                &system_instruction::allocate(account.key, exact_bytes as u64),
                &infos,
                &signer_seed_sets,
            )?;
            runtime.invoke_signed(
                &system_instruction::assign(account.key, owner),
                &infos,
                &signer_seed_sets,
            )?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn frozen_create_or_allocate_with_seed_with_rent<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        base: &AccountInfo<'info>,
        seed: &str,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        base_signer_seeds: &[&[u8]],
        rent: &Rent,
    ) -> ProgramResult {
        frozen_require_payer_and_system_program(payer, system_program_account)?;
        if account.owner != &system_program::id() || !account.data_is_empty() {
            return Err(PoolV1ProgramError::InvalidFreshAccount.into());
        }
        let required_lamports = rent.minimum_balance(exact_bytes).max(1);
        let infos = [
            payer.clone(),
            account.clone(),
            base.clone(),
            system_program_account.clone(),
        ];
        let signer_seed_sets = [base_signer_seeds];
        if account.lamports() == 0 {
            runtime.invoke_signed(
                &system_instruction::create_account_with_seed(
                    payer.key,
                    account.key,
                    base.key,
                    seed,
                    required_lamports,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
        } else {
            let deficit = required_lamports.saturating_sub(account.lamports());
            if deficit != 0 {
                runtime.invoke(
                    &system_instruction::transfer(payer.key, account.key, deficit),
                    &infos,
                )?;
            }
            runtime.invoke_signed(
                &system_instruction::allocate_with_seed(
                    account.key,
                    base.key,
                    seed,
                    exact_bytes as u64,
                    owner,
                ),
                &infos,
                &signer_seed_sets,
            )?;
            runtime.invoke_signed(
                &system_instruction::assign_with_seed(account.key, base.key, seed, owner),
                &infos,
                &signer_seed_sets,
            )?;
        }
        Ok(())
    }

    fn frozen_require_initialized_empty_vault(
        program_id: &Pubkey,
        pool: &Pubkey,
        mint: &Pubkey,
        vault: &AccountInfo<'_>,
    ) -> ProgramResult {
        if vault.key != &pool_v1_vault_token_account_address(program_id, pool).0
            || vault.owner != &LEGACY_SPL_TOKEN_PROGRAM_ID
            || vault.executable
            || vault.is_signer
            || !vault.is_writable
        {
            return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
        }
        let parsed = parse_legacy_token_account_v1(&vault.try_borrow_data()?)?;
        if parsed.mint != *mint
            || parsed.authority != pool_v1_vault_authority_address(program_id, pool).0
            || parsed.amount != 0
            || parsed.has_delegate
            || parsed.is_native
            || parsed.delegated_amount != 0
            || parsed.has_close_authority
        {
            return Err(PoolV1ProgramError::UnsupportedTokenConfiguration.into());
        }
        Ok(())
    }

    fn frozen_create_or_allocate_pda<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        payer: &AccountInfo<'info>,
        account: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        exact_bytes: usize,
        owner: &Pubkey,
        signer_seeds: &[&[u8]],
    ) -> ProgramResult {
        let rent = Rent::get()?;
        frozen_create_or_allocate_pda_with_rent(
            runtime,
            payer,
            account,
            system_program_account,
            exact_bytes,
            owner,
            signer_seeds,
            &rent,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn frozen_initialize_vault_account<'info, R: PoolCpiRuntimeV1>(
        runtime: &mut R,
        program_id: &Pubkey,
        pool: &Pubkey,
        mint: &AccountInfo<'info>,
        vault: &AccountInfo<'info>,
        token_program: &AccountInfo<'info>,
        payer: &AccountInfo<'info>,
        system_program_account: &AccountInfo<'info>,
        preparation: VaultPreparationV1,
    ) -> ProgramResult {
        if preparation == VaultPreparationV1::InitializedEmpty {
            return Ok(());
        }
        let (_, bump) = pool_v1_vault_token_account_address(program_id, pool);
        let bump_seed = [bump];
        let seeds: &[&[u8]] = &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref(), &bump_seed];
        frozen_create_or_allocate_pda(
            runtime,
            payer,
            vault,
            system_program_account,
            LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
            &LEGACY_SPL_TOKEN_PROGRAM_ID,
            seeds,
        )?;

        let authority = pool_v1_vault_authority_address(program_id, pool).0;
        let mut data = Vec::with_capacity(33);
        data.push(SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT);
        data.extend_from_slice(authority.as_ref());
        let instruction = Instruction {
            program_id: LEGACY_SPL_TOKEN_PROGRAM_ID,
            accounts: vec![
                AccountMeta::new(*vault.key, false),
                AccountMeta::new_readonly(*mint.key, false),
            ],
            data,
        };
        runtime.invoke(
            &instruction,
            &[vault.clone(), mint.clone(), token_program.clone()],
        )?;
        frozen_require_initialized_empty_vault(program_id, pool, mint.key, vault)
    }

    /// The Rent sysvar on the host for `Rent::get()` (as the existing pair-forest test does), restored on drop.
    pub(super) struct RentStubGuard(Option<std::boxed::Box<dyn solana_program::program_stubs::SyscallStubs>>);
    impl Drop for RentStubGuard {
        fn drop(&mut self) {
            if let Some(previous) = self.0.take() {
                solana_program::program_stubs::set_syscall_stubs(previous);
            }
        }
    }
    pub(super) fn rent_stub() -> RentStubGuard {
        struct RentStub;
        impl solana_program::program_stubs::SyscallStubs for RentStub {
            fn sol_get_rent_sysvar(&self, address: *mut u8) -> u64 {
                unsafe { address.cast::<Rent>().write(Rent::default()) };
                0
            }
        }
        RentStubGuard(Some(solana_program::program_stubs::set_syscall_stubs(std::boxed::Box::new(RentStub))))
    }

    // ---- inputs ----

    const EXACT: [usize; 3] = [0, 165, 208];

    fn system_fixtures(state: &mut u64, case: u64) -> (Fixture, Fixture, Fixture) {
        let mut payer = Fixture::new(Pubkey::new_from_array([1u8; 32]), system_program::id(), 10_000_000_000, vec![]);
        payer.signer = true;
        let mut system = Fixture::new(system_program::id(), native_loader::id(), 1, b"system_program".to_vec());
        system.writable = false;
        system.executable = true;
        let mut account = Fixture::new(Pubkey::new_from_array([2u8; 32]), system_program::id(), 0, vec![]);
        // one of: a field of the payer, of the System program or of the account changed (every check's rejection),
        // the account's lamports (zero, below rent, exact, above), the payer's funds
        match case % 20 {
            0 => {}
            1 => payer.signer = false,
            2 => payer.writable = false,
            3 => payer.executable = true,
            4 => payer.owner = Pubkey::new_from_array([3u8; 32]),
            5 => system.key = Pubkey::new_from_array([4u8; 32]),
            6 => system.owner = Pubkey::new_from_array([5u8; 32]),
            7 => system.executable = false,
            8 => system.signer = true,
            9 => system.writable = true,
            10 => account.owner = Pubkey::new_from_array([6u8; 32]),
            11 => account.data = vec![0u8; 1 + (next(state) % 300) as usize],
            12 => account.lamports = 1,
            13 => account.lamports = 1 + next(state) % 2_000_000,
            14 => account.lamports = Rent::default().minimum_balance(208),
            15 => account.lamports = 10_000_000_000,
            16 => payer.lamports = 0,
            17 => payer.lamports = next(state) % 1_500_000,
            18 => {
                account.lamports = 1;
                payer.lamports = 0;
            }
            _ => account.lamports = next(state) % 3,
        }
        (payer, account, system)
    }

    #[test]
    fn create_or_allocate_pda_with_rent_agrees_with_the_frozen_body() {
        let rent = Rent::default();
        let owner = Pubkey::new_from_array([9u8; 32]);
        let seeds: &[&[u8]] = &[b"seed", &[7u8]];
        let mut state = 0x2f00_u64;
        let mut outcomes = [0usize; 2];
        for case in 0..400u64 {
            for exact in EXACT {
                for fail_at in [None, Some(0), Some(1), Some(2)] {
                    let (mut p1, mut a1, mut s1) = system_fixtures(&mut state, case);
                    let (mut p2, mut a2, mut s2) = (p1.clone(), a1.clone(), s1.clone());
                    let mut frozen_runtime = MockCpi::new(fail_at);
                    let mut new_runtime = MockCpi::new(fail_at);
                    let (frozen, frozen_after) = {
                        let (payer, account, system) = (p1.info(), a1.info(), s1.info());
                        let result = frozen_create_or_allocate_pda_with_rent(
                            &mut frozen_runtime, &payer, &account, &system, exact, &owner, seeds, &rent,
                        );
                        (result, snapshot(&[payer, account, system]))
                    };
                    let (new, new_after, copies) = {
                        let (payer, account, system) = (p2.info(), a2.info(), s2.info());
                        let payer_state = account_state_v1(&payer);
                        let system_state = account_state_v1(&system);
                        let before = fresh_account_values_v1(&account);
                        let result = create_or_allocate_pda_with_rent(
                            &mut new_runtime, &payer, &payer_state, &account, &before, &system, &system_state,
                            exact, &owner, seeds, &rent,
                        );
                        let after = snapshot(&[payer, account, system]);
                        (result.as_ref().map(|_| ()).map_err(|err| err.clone()), after, result.ok())
                    };
                    assert_eq!(frozen, new, "case {case} exact {exact} fail {fail_at:?}");
                    assert_eq!(frozen_runtime.calls, new_runtime.calls, "case {case} exact {exact} fail {fail_at:?}");
                    assert_eq!(frozen_after, new_after, "case {case} exact {exact} fail {fail_at:?}");
                    if let Some((payer_copy, account_copy)) = copies {
                        // the copies are the payer's and the account's owner, lamports and data after the calls
                        assert_eq!((payer_copy.copied_owner, payer_copy.copied_lamports, payer_copy.copied_data.clone()),
                            (new_after[0].1, new_after[0].2, new_after[0].3.clone()));
                        assert_eq!((account_copy.copied_owner, account_copy.copied_lamports, account_copy.copied_data.clone()),
                            (new_after[1].1, new_after[1].2, new_after[1].3.clone()));
                    }
                    outcomes[usize::from(frozen.is_ok())] += 1;
                }
            }
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0, "{outcomes:?}");
    }

    #[test]
    fn create_or_allocate_with_seed_with_rent_agrees_with_the_frozen_body() {
        let rent = Rent::default();
        let owner = Pubkey::new_from_array([9u8; 32]);
        let seeds: &[&[u8]] = &[b"master", &[7u8]];
        let seed = "0123456789abcdef0123456789abcdef";
        let mut state = 0x2f01_u64;
        let mut outcomes = [0usize; 2];
        for case in 0..400u64 {
            for exact in EXACT {
                for fail_at in [None, Some(0), Some(1), Some(2)] {
                    let (mut p1, mut a1, mut s1) = system_fixtures(&mut state, case);
                    let mut b1 = Fixture::new(Pubkey::new_from_array([8u8; 32]), owner, 5, vec![1u8; 384]);
                    let (mut p2, mut a2, mut s2, mut b2) = (p1.clone(), a1.clone(), s1.clone(), b1.clone());
                    let mut frozen_runtime = MockCpi::new(fail_at);
                    let mut new_runtime = MockCpi::new(fail_at);
                    let (frozen, frozen_after) = {
                        let (payer, account, system, base) = (p1.info(), a1.info(), s1.info(), b1.info());
                        let result = frozen_create_or_allocate_with_seed_with_rent(
                            &mut frozen_runtime, &payer, &account, &base, seed, &system, exact, &owner, seeds, &rent,
                        );
                        (result, snapshot(&[payer, account, system, base]))
                    };
                    let (new, new_after) = {
                        let (payer, account, system, base) = (p2.info(), a2.info(), s2.info(), b2.info());
                        let payer_state = account_state_v1(&payer);
                        let system_state = account_state_v1(&system);
                        let before = fresh_account_values_v1(&account);
                        let result = create_or_allocate_with_seed_with_rent(
                            &mut new_runtime, &payer, &payer_state, &account, &before, &base, seed, &system,
                            &system_state, exact, &owner, seeds, &rent,
                        );
                        let after = snapshot(&[payer, account, system, base]);
                        if let Ok((payer_copy, account_copy)) = &result {
                            assert_eq!((payer_copy.copied_owner, payer_copy.copied_lamports), (after[0].1, after[0].2));
                            assert_eq!(
                                (account_copy.copied_owner, account_copy.copied_lamports, &account_copy.copied_data),
                                (after[1].1, after[1].2, &after[1].3)
                            );
                        }
                        (result.map(|_| ()), after)
                    };
                    assert_eq!(frozen, new, "case {case} exact {exact} fail {fail_at:?}");
                    assert_eq!(frozen_runtime.calls, new_runtime.calls, "case {case} exact {exact} fail {fail_at:?}");
                    assert_eq!(frozen_after, new_after, "case {case} exact {exact} fail {fail_at:?}");
                    outcomes[usize::from(frozen.is_ok())] += 1;
                }
            }
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0, "{outcomes:?}");
    }

    #[test]
    fn require_payer_and_system_program_agrees_with_the_frozen_body() {
        let mut state = 0x2f02_u64;
        for case in 0..2000u64 {
            let (mut payer, _, mut system) = system_fixtures(&mut state, case);
            // flags at random as well
            payer.signer ^= next(&mut state) % 7 == 0;
            payer.executable ^= next(&mut state) % 7 == 0;
            system.writable ^= next(&mut state) % 7 == 0;
            let (p, s) = (payer.info(), system.info());
            assert_eq!(require_payer_and_system_program(&p, &s), frozen_require_payer_and_system_program(&p, &s), "case {case}");
        }
    }

    fn vault_fixtures(program_id: &Pubkey, pool: &Pubkey, mint: &Pubkey, state: &mut u64, case: u64) -> Fixture {
        let key = pool_v1_vault_token_account_address(program_id, pool).0;
        let authority = pool_v1_vault_authority_address(program_id, pool).0;
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        data[..32].copy_from_slice(mint.as_ref());
        data[32..64].copy_from_slice(authority.as_ref());
        data[108] = 1;
        let mut vault = Fixture::new(key, LEGACY_SPL_TOKEN_PROGRAM_ID, 2_039_280, data);
        match case % 14 {
            0 => {}
            1 => vault.key = Pubkey::new_from_array([1u8; 32]),
            2 => vault.owner = system_program::id(),
            3 => vault.executable = true,
            4 => vault.signer = true,
            5 => vault.writable = false,
            6 => vault.data[64] = 1,
            7 => vault.data[0] ^= 1,
            8 => vault.data[40] ^= 1,
            9 => vault.data[108] = 0,
            10 => vault.data[72] = 1,
            11 => vault.data.truncate(164),
            12 => {
                let at = (next(state) % LEGACY_SPL_TOKEN_ACCOUNT_BYTES as u64) as usize;
                vault.data[at] ^= 1 + (next(state) % 255) as u8;
            }
            _ => vault.data[129] = 1,
        }
        vault
    }

    #[test]
    fn require_initialized_empty_vault_agrees_with_the_frozen_body() {
        let program_id = Pubkey::new_from_array([11u8; 32]);
        let pool = Pubkey::new_from_array([12u8; 32]);
        let mint = Pubkey::new_from_array([13u8; 32]);
        let mut state = 0x2f03_u64;
        let mut outcomes = [0usize; 2];
        for case in 0..600u64 {
            let mut vault = vault_fixtures(&program_id, &pool, &mint, &mut state, case);
            let info = vault.info();
            let new = require_initialized_empty_vault(&program_id, &pool, &mint, &info);
            assert_eq!(new, frozen_require_initialized_empty_vault(&program_id, &pool, &mint, &info), "case {case}");
            outcomes[usize::from(new.is_ok())] += 1;
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0, "{outcomes:?}");
    }

    #[test]
    fn initialize_vault_account_agrees_with_the_frozen_body() {
        let _rent = rent_stub();
        let program_id = Pubkey::new_from_array([11u8; 32]);
        let pool = Pubkey::new_from_array([12u8; 32]);
        let mut state = 0x2f04_u64;
        let mut outcomes = [0usize; 2];
        for case in 0..400u64 {
            for preparation in [VaultPreparationV1::CreateAndInitialize, VaultPreparationV1::InitializedEmpty] {
                for fail_at in [None, Some(0), Some(1), Some(2), Some(3)] {
                    let (mut p1, mut v1, mut s1) = system_fixtures(&mut state, case);
                    v1.key = pool_v1_vault_token_account_address(&program_id, &pool).0;
                    if case % 23 == 5 {
                        v1.writable = false;
                    }
                    let mut m1 = Fixture::new(Pubkey::new_from_array([13u8; 32]), LEGACY_SPL_TOKEN_PROGRAM_ID, 1, vec![0u8; 82]);
                    m1.writable = false;
                    let mut t1 = Fixture::new(LEGACY_SPL_TOKEN_PROGRAM_ID, bpf_loader::id(), 1, vec![]);
                    t1.writable = false;
                    t1.executable = true;
                    let (mut p2, mut v2, mut s2, mut m2, mut t2) = (p1.clone(), v1.clone(), s1.clone(), m1.clone(), t1.clone());
                    let mut frozen_runtime = MockCpi::new(fail_at);
                    let mut new_runtime = MockCpi::new(fail_at);
                    let (frozen, frozen_after) = {
                        let (payer, vault, system, mint, token) = (p1.info(), v1.info(), s1.info(), m1.info(), t1.info());
                        let result = frozen_initialize_vault_account(
                            &mut frozen_runtime, &program_id, &pool, &mint, &vault, &token, &payer, &system,
                            preparation,
                        );
                        (result, snapshot(&[payer, vault, system, mint, token]))
                    };
                    let (new, new_after) = {
                        let (payer, vault, system, mint, token) = (p2.info(), v2.info(), s2.info(), m2.info(), t2.info());
                        let vault_state = account_state_v1(&vault);
                        let vault_values = fresh_account_values_v1(&vault);
                        let payer_state = account_state_v1(&payer);
                        let system_state = account_state_v1(&system);
                        let result = initialize_vault_account(
                            &mut new_runtime, &program_id, &pool, &mint, &vault, &vault_state, &vault_values, &token,
                            &payer, &payer_state, &system, &system_state, preparation,
                        );
                        (result, snapshot(&[payer, vault, system, mint, token]))
                    };
                    assert_eq!(frozen, new, "case {case} {preparation:?} fail {fail_at:?}");
                    assert_eq!(frozen_runtime.calls, new_runtime.calls, "case {case} {preparation:?} fail {fail_at:?}");
                    assert_eq!(frozen_after, new_after, "case {case} {preparation:?} fail {fail_at:?}");
                    outcomes[usize::from(frozen.is_ok() && preparation == VaultPreparationV1::CreateAndInitialize)] += 1;
                }
            }
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0, "{outcomes:?}");
    }
}

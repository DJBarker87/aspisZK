//! Native Solana entrypoint and exact Pool V1 account composition.
//!
//! The entrypoint deliberately has no `declare_id!`: the runtime-supplied
//! `program_id` is the sole PDA domain.  A release must pin that id outside
//! this crate before any client or deployment is considered compatible.

extern crate alloc;

#[cfg(target_os = "solana")]
use alloc::format;
use alloc::{vec, vec::Vec};
#[cfg(feature = "pair-forest-account-evidence")] use aspis_statement::pool_v1::POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES;
#[cfg(target_os = "solana")]
use solana_program::instruction::get_stack_height;
use solana_program::instruction::TRANSACTION_LEVEL_STACK_HEIGHT;
#[allow(deprecated)]
use solana_program::system_instruction;
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    instruction::{AccountMeta, Instruction},
    program,
    program_error::ProgramError,
    pubkey::Pubkey,
    rent::Rent,
    sysvar::Sysvar,
};
#[cfg(any(feature = "pair-forest-account-evidence", feature = "pair-afterstate-evidence"))] use solana_program::clock::Clock;
use solana_sdk_ids::{
    bpf_loader, bpf_loader_upgradeable, loader_v4, native_loader, system_program,
};

use crate::{
    account_write::AccountCopyV1,
    error::PoolV1ProgramError,
    vault::{parse_legacy_token_account_v1, pool_v1_vault_authority_address,
        pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
        LEGACY_SPL_TOKEN_PROGRAM_ID, POOL_V1_VAULT_TOKEN_ACCOUNT_SEED},
};
#[cfg(feature = "pair-forest-account-evidence")] use crate::nullifier::NullifierMarkerPreparationV1;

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

#[cfg(all(not(feature = "no-entrypoint"), not(feature = "pool-heap-measure-audit")))]
solana_program::entrypoint!(process_instruction);

// Heap measurement build (feature `pool-heap-measure-audit`, off in every release build; it enables the SDK's
// `custom-heap` switch, so the `entrypoint!` macro installs no allocator and this module installs the same one). The
// global allocator is the SDK's own `BumpAllocator` on the same region, as `entrypoint!` would install it; it never
// frees, so the bytes it has handed out when the instruction returns are the instruction's heap high-water mark,
// including the entrypoint's account deserialization. They are logged with `sol_log_64(0x48454150, bytes, 0, 0, 0)`
// ("HEAP") after `process_instruction` returns, on success and on error. Logging changes the compute figure, so
// compute is never read from this build.
#[cfg(all(not(feature = "no-entrypoint"), feature = "pool-heap-measure-audit"))]
solana_program::entrypoint!(process_instruction_heap_measured_v1);

#[cfg(all(feature = "pool-heap-measure-audit", target_os = "solana"))]
#[global_allocator]
#[allow(deprecated)]
static POOL_HEAP_MEASURE_ALLOCATOR_V1: solana_program::entrypoint::BumpAllocator =
    solana_program::entrypoint::BumpAllocator {
        start: solana_program::entrypoint::HEAP_START_ADDRESS as usize,
        len: solana_program::entrypoint::HEAP_LENGTH,
    };

#[cfg(feature = "pool-heap-measure-audit")]
fn process_instruction_heap_measured_v1(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    let result = process_instruction(program_id, accounts, instruction_data);
    #[cfg(target_os = "solana")]
    {
        let start = solana_program::entrypoint::HEAP_START_ADDRESS as usize;
        // The allocator keeps its position (the lowest address handed out) in the first word of the region; zero
        // means nothing was allocated.
        let position = unsafe { *(start as *const usize) };
        let used = if position == 0 { 0 } else { start + solana_program::entrypoint::HEAP_LENGTH - position };
        solana_program::log::sol_log_64(0x4845_4150, used as u64, 0, 0, 0);
    }
    result
}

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

    /// The signed call, then the copy of `account_infos[index]` after it.
    fn invoke_signed_copy_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        index: usize,
    ) -> Result<AccountCopyV1, ProgramError>;

    /// The signed call, then the owner of `account_infos[owner_index]` and the copy of `account_infos[index]` after it.
    fn invoke_signed_copy_owner_and_account_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        owner_index: usize,
        index: usize,
    ) -> Result<(Pubkey, AccountCopyV1), ProgramError>;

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
    fn invoke_signed_copy_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        index: usize,
    ) -> Result<AccountCopyV1, ProgramError> {
        crate::account_write::invoke_signed_copy_v1(instruction, account_infos, signer_seeds, index)
    }

    #[inline(always)]
    fn invoke_signed_copy_owner_and_account_v1<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        signer_seeds: &[&[&[u8]]],
        owner_index: usize,
        index: usize,
    ) -> Result<(Pubkey, AccountCopyV1), ProgramError> {
        crate::account_write::invoke_signed_copy_owner_and_account_v1(
            instruction,
            account_infos,
            signer_seeds,
            owner_index,
            index,
        )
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

/// Test runtimes: the CPI read boundary methods as the test runtime's own call, then the same copies as the boundary
/// functions of `account_write` take (the production instance delegates to those functions).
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

        fn invoke_signed_copy_v1<'info>(
            &mut self,
            instruction: &solana_program::instruction::Instruction,
            account_infos: &[solana_program::account_info::AccountInfo<'info>],
            signer_seeds: &[&[&[u8]]],
            index: usize,
        ) -> Result<crate::account_write::AccountCopyV1, solana_program::program_error::ProgramError> {
            self.invoke_signed(instruction, account_infos, signer_seeds)?;
            crate::processor::account_copy_v1(&account_infos[index])
        }

        fn invoke_signed_copy_owner_and_account_v1<'info>(
            &mut self,
            instruction: &solana_program::instruction::Instruction,
            account_infos: &[solana_program::account_info::AccountInfo<'info>],
            signer_seeds: &[&[&[u8]]],
            owner_index: usize,
            index: usize,
        ) -> Result<
            (solana_program::pubkey::Pubkey, crate::account_write::AccountCopyV1),
            solana_program::program_error::ProgramError,
        > {
            self.invoke_signed(instruction, account_infos, signer_seeds)?;
            let copy = crate::processor::account_copy_v1(&account_infos[index])?;
            Ok((*account_infos[owner_index].owner, copy))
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

/// Test runtimes' copy: what a CPI read boundary returns for one account (owner, lamports, data).
#[cfg(test)]
pub(crate) fn account_copy_v1(account: &AccountInfo<'_>) -> Result<AccountCopyV1, ProgramError> {
    let data = account.try_borrow_data()?;
    Ok(AccountCopyV1 {
        copied_owner: *account.owner,
        copied_lamports: account.lamports(),
        copied_data: data.to_vec(),
    })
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
/// larger than this (terminal at most 20 including the Instructions sysvar, initialize 14, checkpoint 12, deposit at most 11).
pub(crate) const UNIQUE_ACCOUNTS_MAX: usize = 20;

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
        account_key_or_zero(accounts, 18),
        account_key_or_zero(accounts, 19),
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

/// `require_payer_and_system_program` (same checks, order and errors) with the payer's owner as a value. A creation
/// that follows an earlier creation in the same instruction (initialize) gets the payer's owner from that creation's
/// CPI read boundary: the earlier call passed the payer writable, so the runtime refreshed its owner. The payer's
/// flags and both of the System program account's fields are read from the accounts: a call never changes `is_signer`,
/// `is_writable` or `executable`, and the System program account is passed to no call's account list.
pub(crate) fn require_payer_owner_and_system_program_v1(
    payer: &AccountInfo<'_>,
    payer_owner: &Pubkey,
    system_program_account: &AccountInfo<'_>,
) -> ProgramResult {
    if !payer.is_signer
        || !payer.is_writable
        || payer.executable
        || payer_owner != &system_program::id()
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

/// The checks a creation makes before its first call, in the frozen order with the frozen errors (the payer and
/// System program checks, then the account's owner and data emptiness), and the two amounts its calls use: the
/// required balance (`Rent::minimum_balance(exact_bytes)`, at least 1) and the account's lamports. The frozen body
/// read `account.lamports()` twice, once for the branch and once for the deficit, with no call between; it is read
/// once here.
fn fresh_account_creation_amounts_v1(
    payer: &AccountInfo<'_>,
    payer_owner: &Pubkey,
    account: &AccountInfo<'_>,
    system_program_account: &AccountInfo<'_>,
    exact_bytes: usize,
    rent: &Rent,
) -> Result<(u64, u64), ProgramError> {
    require_payer_owner_and_system_program_v1(payer, payer_owner, system_program_account)?;
    if *account.owner != system_program::id() || !account.data_is_empty() {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
    Ok((rent.minimum_balance(exact_bytes).max(1), account.lamports()))
}

/// The frozen `create_or_allocate_pda` (rent from the sysvar, then the checks, then `CreateAccount`, or `Transfer` if
/// short, `Allocate` and `Assign`), with the payer's owner as a value and no copy after the calls: the caller (the
/// vault's creation in initialize) reads neither account before its next call.
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    payer_owner: &Pubkey,
    account: &AccountInfo<'info>,
    system_program_account: &AccountInfo<'info>,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
) -> ProgramResult {
    let rent = Rent::get()?;
    let (required_lamports, account_lamports) = fresh_account_creation_amounts_v1(
        payer,
        payer_owner,
        account,
        system_program_account,
        exact_bytes,
        &rent,
    )?;
    let infos = [
        payer.clone(),
        account.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [signer_seeds];
    if account_lamports == 0 {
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
        let deficit = required_lamports.saturating_sub(account_lamports);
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

/// The frozen `create_or_allocate_pda`, whose caller then checks the created account (checkpoint, deposit page): the
/// payer's owner is read from the account (no call precedes it in those handlers), and the last call of each branch
/// is a CPI read boundary returning the created account's owner, lamports and data (index 1 of the infos). The payer is
/// not copied.
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda_copy_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    account: &AccountInfo<'info>,
    system_program_account: &AccountInfo<'info>,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
) -> Result<AccountCopyV1, ProgramError> {
    let rent = Rent::get()?;
    let (required_lamports, account_lamports) = fresh_account_creation_amounts_v1(
        payer,
        payer.owner,
        account,
        system_program_account,
        exact_bytes,
        &rent,
    )?;
    let infos = [
        payer.clone(),
        account.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [signer_seeds];
    if account_lamports == 0 {
        runtime.invoke_signed_copy_v1(
            &system_instruction::create_account(
                payer.key,
                account.key,
                required_lamports,
                exact_bytes as u64,
                owner,
            ),
            &infos,
            &signer_seed_sets,
            1,
        )
    } else {
        let deficit = required_lamports.saturating_sub(account_lamports);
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
        runtime.invoke_signed_copy_v1(
            &system_instruction::assign(account.key, owner),
            &infos,
            &signer_seed_sets,
            1,
        )
    }
}

/// The frozen `create_or_allocate_pda` returning both payer and created account copies after creation
/// (native-SOL deposit genesis/rollover, where the depositor's plain SOL account also pays page rent).
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda_copy_two_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    account: &AccountInfo<'info>,
    system_program_account: &AccountInfo<'info>,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    let rent = Rent::get()?;
    let (required_lamports, account_lamports) = fresh_account_creation_amounts_v1(
        payer,
        payer.owner,
        account,
        system_program_account,
        exact_bytes,
        &rent,
    )?;
    let infos = [
        payer.clone(),
        account.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [signer_seeds];
    if account_lamports == 0 {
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
        let deficit = required_lamports.saturating_sub(account_lamports);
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

/// The frozen `create_or_allocate_pda` for the master and lanes in initialize, where a later creation checks the payer
/// again: the payer's owner comes in as a value (from the previous creation's boundary, or read from the account when
/// no creation preceded), and the last call of each branch is a CPI read boundary returning the payer's owner (index 0
/// of the infos) and the created account's owner, lamports and data (index 1). The payer's data is not copied.
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_pda_copy_owner_and_account_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    payer: &AccountInfo<'info>,
    payer_owner: &Pubkey,
    account: &AccountInfo<'info>,
    system_program_account: &AccountInfo<'info>,
    exact_bytes: usize,
    owner: &Pubkey,
    signer_seeds: &[&[u8]],
) -> Result<(Pubkey, AccountCopyV1), ProgramError> {
    let rent = Rent::get()?;
    let (required_lamports, account_lamports) = fresh_account_creation_amounts_v1(
        payer,
        payer_owner,
        account,
        system_program_account,
        exact_bytes,
        &rent,
    )?;
    let infos = [
        payer.clone(),
        account.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [signer_seeds];
    if account_lamports == 0 {
        runtime.invoke_signed_copy_owner_and_account_v1(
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
        let deficit = required_lamports.saturating_sub(account_lamports);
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
        runtime.invoke_signed_copy_owner_and_account_v1(
            &system_instruction::assign(account.key, owner),
            &infos,
            &signer_seed_sets,
            0,
            1,
        )
    }
}

/// `create_with_seed` counterpart of the PDA creation (B1 marker). `base` is a Pool PDA that signs with
/// `base_signer_seeds`; `account` must be `create_with_seed(base, seed, owner)` (the System program re-derives and
/// checks it). A System-owned empty account with no lamports is created with `CreateAccountWithSeed`; a prefunded one
/// (anyone may send lamports to the address first) is topped up with `Transfer` and then given its space and owner
/// with `AllocateWithSeed` and `AssignWithSeed`. The frozen body, except that the last call of each branch is a CPI
/// read boundary returning the created account's owner, lamports and data (index 1 of the infos), which the caller
/// re-checks. The payer is not copied (no later check reads it).
#[allow(clippy::too_many_arguments)]
pub(crate) fn create_or_allocate_with_seed_copy_with_rent_v1<'info, R: PoolCpiRuntimeV1>(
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
) -> Result<AccountCopyV1, ProgramError> {
    let (required_lamports, account_lamports) = fresh_account_creation_amounts_v1(
        payer,
        payer.owner,
        account,
        system_program_account,
        exact_bytes,
        rent,
    )?;
    let infos = [
        payer.clone(),
        account.clone(),
        base.clone(),
        system_program_account.clone(),
    ];
    let signer_seed_sets = [base_signer_seeds];
    if account_lamports == 0 {
        runtime.invoke_signed_copy_v1(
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
            1,
        )
    } else {
        let deficit = required_lamports.saturating_sub(account_lamports);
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
        runtime.invoke_signed_copy_v1(
            &system_instruction::assign_with_seed(account.key, base.key, seed, owner),
            &infos,
            &signer_seed_sets,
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

/// An SPL vault must start empty and non-native (wrapped SOL is refused; native SOL uses the Pool-owned lamport vault).
fn require_initialized_empty_vault(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountInfo<'_>,
    authority: Pubkey,
) -> ProgramResult {
    if *vault_account.key != pool_v1_vault_token_account_address(program_id, pool).0
        || *vault_account.owner != LEGACY_SPL_TOKEN_PROGRAM_ID
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    let parsed = {
        let data = match vault_account.try_borrow_data() {
            Ok(data) => data,
            Err(err) => return Err(err),
        };
        parse_legacy_token_account_v1(&data)?
    };
    if parsed.mint != *mint
        || parsed.authority != authority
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

/// `require_initialized_empty_vault` (same checks, order and errors) after `InitializeAccount3`: the vault's owner and
/// data come from that call's CPI read boundary (the call passes the vault writable); its key and flags are read from
/// the account (a call never changes them). The frozen function borrowed the data after the owner and flag checks; the
/// boundary borrowed it right after the call, before them. No borrow of the vault is live at either point, so the
/// borrow cannot fail at either point and the order of the outcomes is the frozen one.
fn require_initialized_empty_vault_copy_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountInfo<'_>,
    vault_copy: &AccountCopyV1,
    authority: Pubkey,
) -> ProgramResult {
    if *vault_account.key != pool_v1_vault_token_account_address(program_id, pool).0
        || vault_copy.copied_owner != LEGACY_SPL_TOKEN_PROGRAM_ID
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    let parsed = parse_legacy_token_account_v1(&vault_copy.copied_data)?;
    if parsed.mint != *mint
        || parsed.authority != authority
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

fn require_initialized_native_vault(
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_account: &AccountInfo<'_>,
    rent: &Rent,
) -> ProgramResult {
    if *vault_account.key != crate::vault::pool_v1_native_vault_address(program_id, pool).0
        || *vault_account.owner != *program_id
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
        || !vault_account.data_is_empty()
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if vault_account.lamports() < rent.minimum_balance(0) {
        return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
    }
    Ok(())
}

fn require_initialized_native_vault_copy_v1(
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_account: &AccountInfo<'_>,
    vault_copy: &AccountCopyV1,
    rent: &Rent,
) -> ProgramResult {
    if *vault_account.key != crate::vault::pool_v1_native_vault_address(program_id, pool).0
        || vault_copy.copied_owner != *program_id
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
        || !vault_copy.copied_data.is_empty()
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if vault_copy.copied_lamports < rent.minimum_balance(0) {
        return Err(PoolV1ProgramError::InsufficientVaultFunds.into());
    }
    Ok(())
}

pub(crate) fn plan_native_vault_initialization(
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_account: &AccountInfo<'_>,
    rent: &Rent,
) -> Result<VaultPreparationV1, ProgramError> {
    if *vault_account.key != crate::vault::pool_v1_native_vault_address(program_id, pool).0
        || vault_account.executable
        || vault_account.is_signer
        || !vault_account.is_writable
    {
        return Err(PoolV1ProgramError::InvalidVaultTokenAddress.into());
    }
    if *vault_account.owner == system_program::id() && vault_account.data_is_empty() {
        Ok(VaultPreparationV1::CreateAndInitialize)
    } else {
        require_initialized_native_vault(program_id, pool, vault_account, rent)?;
        Ok(VaultPreparationV1::InitializedEmpty)
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn initialize_native_vault_account<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    pool: &Pubkey,
    vault_account: &AccountInfo<'info>,
    payer: &AccountInfo<'info>,
    payer_owner: &Pubkey,
    system_program_account: &AccountInfo<'info>,
    preparation: VaultPreparationV1,
    rent: &Rent,
) -> ProgramResult {
    if preparation == VaultPreparationV1::InitializedEmpty {
        return Ok(());
    }
    let (_, bump) = crate::vault::pool_v1_native_vault_address(program_id, pool);
    let bump_seed = [bump];
    let seeds: &[&[u8]] = &[
        crate::vault::POOL_V1_NATIVE_VAULT_SEED,
        pool.as_ref(),
        &bump_seed,
    ];
    let (_, vault_copy) = create_or_allocate_pda_copy_owner_and_account_v1(
        runtime,
        payer,
        payer_owner,
        vault_account,
        system_program_account,
        0,
        program_id,
        seeds,
    )?;
    require_initialized_native_vault_copy_v1(program_id, pool, vault_account, &vault_copy, rent)
}

pub(crate) fn plan_vault_initialization(
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &Pubkey,
    vault_account: &AccountInfo<'_>,
    authority: Pubkey,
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
        require_initialized_empty_vault(program_id, pool, mint, vault_account, authority)?;
        Ok(VaultPreparationV1::InitializedEmpty)
    }
}

/// The vault's creation and `InitializeAccount3`, as frozen. `payer_owner` is the payer's owner after the master and
/// lane creations (from the last creation's CPI read boundary, or read from the payer if none was created). The
/// `InitializeAccount3` call is a CPI read boundary returning the vault (index 0 of its infos); the vault check after
/// it runs on that copy.
#[allow(clippy::too_many_arguments)]
pub(crate) fn initialize_vault_account<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    pool: &Pubkey,
    mint: &AccountInfo<'info>,
    vault_account: &AccountInfo<'info>,
    token_program: &AccountInfo<'info>,
    payer: &AccountInfo<'info>,
    payer_owner: &Pubkey,
    system_program_account: &AccountInfo<'info>,
    preparation: VaultPreparationV1,
    authority: Pubkey,
) -> ProgramResult {
    if preparation == VaultPreparationV1::InitializedEmpty {
        return Ok(());
    }
    let (_, bump) = pool_v1_vault_token_account_address(program_id, pool);
    let bump_seed = [bump];
    let seeds: &[&[u8]] = &[POOL_V1_VAULT_TOKEN_ACCOUNT_SEED, pool.as_ref(), &bump_seed];
    create_or_allocate_pda_v1(
        runtime,
        payer,
        payer_owner,
        vault_account,
        system_program_account,
        LEGACY_SPL_TOKEN_ACCOUNT_BYTES,
        &LEGACY_SPL_TOKEN_PROGRAM_ID,
        seeds,
    )?;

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
    let vault_copy = runtime.invoke_copy_v1(
        &instruction,
        &[vault_account.clone(), mint.clone(), token_program.clone()],
        0,
    )?;
    require_initialized_empty_vault_copy_v1(program_id, pool, mint.key, vault_account, &vault_copy, authority)
}

/// Create the pair-forest (B1) marker at `create_with_seed(master, seed,
/// program_id)` if it is still System-owned, signing as the master PDA
/// (`master_signer_seeds` = master seeds with the stored, authenticated
/// bump). The key was authenticated by the plan, so the re-check derives no
/// address: it only requires the now Pool-owned, exact-size, zeroed,
/// rent-exempt image.
///
/// Round 2f: when the marker is created, the re-check runs on the creation's CPI read boundary copy (owner, lamports,
/// data; the creation passes the marker writable) and the marker's data length after the creation is returned for the
/// write stage's range check. When it is not created no call precedes the re-check, which reads the marker as before,
/// and `None` is returned (the write stage reads the length from the marker). Same checks, order and errors.
#[allow(clippy::too_many_arguments)]
#[cfg(feature = "pair-forest-account-evidence")]
pub(crate) fn create_pair_forest_nullifier_marker_if_needed_v1<'info, R: PoolCpiRuntimeV1>(
    runtime: &mut R,
    program_id: &Pubkey,
    master_account: &AccountInfo<'info>,
    master_signer_seeds: &[&[u8]],
    marker_account: &AccountInfo<'info>,
    payer: &AccountInfo<'info>,
    system_program_account: &AccountInfo<'info>,
    planned: crate::nullifier::PlannedPairForestNullifierMarkerV1,
    rent: &Rent,
) -> Result<(crate::nullifier::PlannedPairForestNullifierMarkerV1, Option<usize>), ProgramError> {
    if planned.preparation() == NullifierMarkerPreparationV1::CreateOrAllocateSystemOwned {
        let marker_copy = create_or_allocate_with_seed_copy_with_rent_v1(
            runtime,
            payer,
            marker_account,
            master_account,
            crate::nullifier::pool_v1_pair_forest_marker_seed_str_v1(planned.seed())?,
            system_program_account,
            POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
            program_id,
            master_signer_seeds,
            rent,
        )?;
        if crate::nullifier::recheck_pair_forest_nullifier_marker_copy_v1(program_id, marker_account, &marker_copy)?
            != NullifierMarkerPreparationV1::PopulateProgramOwnedZeroed
            || !rent.is_exempt(
                marker_copy.copied_lamports,
                POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
            )
        {
            return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
        }
        return Ok((planned, Some(marker_copy.copied_data.len())));
    }
    if crate::nullifier::recheck_pair_forest_nullifier_marker_v1(program_id, marker_account)?
        != NullifierMarkerPreparationV1::PopulateProgramOwnedZeroed
        || !rent.is_exempt(
            marker_account.lamports(),
            POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
        )
    {
        return Err(PoolV1ProgramError::InvalidNullifierMarkerAccount.into());
    }
    Ok((planned, None))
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
    // POOLCAP: `AS2L` (set deposit limits) touches no tree, vault or marker and is let through, so
    // that a multisig upgrade authority can sign it through a CPI. Every other instruction is gated
    // exactly as in PIN-9.
    if !is_set_deposit_limits_gate_v1(instruction_data) {
        require_transaction_level_invocation_v1(runtime_stack_height_v1())?;
    }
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
    match &result {
        Ok(_) => {}
        Err(_) => {
            program::set_return_data(&[]);
        }
    }
    result
}

/// The frozen dispatch chain of `process_instruction`, unchanged, as a helper (see the caller).
#[cfg_attr(not(any(feature = "pair-forest-account-evidence", feature = "pair-afterstate-evidence")), allow(unused_variables, unused_mut))] #[inline(always)]
fn dispatch_pool_instruction_v1(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> Result<ProgramResult, ProgramError> {
    let magic = &instruction_data[..4];
    let mut runtime = SolanaPoolCpiRuntimeV1;
    Ok(if cfg!(feature = "legacy-width8") && magic == &b"AS8I"[..] {
        #[cfg(feature = "legacy-width8")]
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
        #[cfg(not(feature = "legacy-width8"))]
        unreachable!()
    } else if cfg!(feature = "legacy-width8") && magic == &b"AS8C"[..] {
        #[cfg(feature = "legacy-width8")]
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
        #[cfg(not(feature = "legacy-width8"))]
        unreachable!()
    } else if cfg!(feature = "legacy-width8") && magic == &b"AS8D"[..] {
        #[cfg(feature = "legacy-width8")]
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
        #[cfg(not(feature = "legacy-width8"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2I"[..] {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            crate::pair_forest_w24::process_pair_forest_initialize_w24(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2D"[..] {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            crate::pair_forest_w24::process_pair_forest_deposit_w24(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2C"[..] {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let rent = Rent::get()?;
            crate::pair_forest_w24::process_pair_forest_checkpoint_w24(
                program_id,
                accounts,
                instruction_data,
                &rent,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"ASQ2"[..] {
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            let slot = Clock::get()?.slot;
            let rent = Rent::get()?;
            crate::pair_forest_w24::process_pair_forest_terminal_w24(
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
    } else if cfg!(feature = "legacy-width8") && magic == &b"ASQ8"[..] {
        #[cfg(feature = "legacy-width8")]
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
        #[cfg(not(feature = "legacy-width8"))]
        unreachable!()
    } else if cfg!(feature = "pair-forest-full-asf8-audit") && magic == &b"ASF8"[..] {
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
        && magic == &crate::instruction::POOL_V1_PAIR_PRIVATE_TRANSFER_INSTRUCTION_MAGIC[..]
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
        && magic == &crate::instruction::POOL_V1_PAIR_WITHDRAWAL_INSTRUCTION_MAGIC[..]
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
    } else if cfg!(feature = "pair-forest-account-evidence") && magic == &b"AS2L"[..] {
        // POOLCAP: set deposit limits / pause (upgrade-authority gated, deposit-only effect).
        #[cfg(feature = "pair-forest-account-evidence")]
        {
            crate::deposit_limits::process_set_deposit_limits_w24(
                program_id,
                accounts,
                instruction_data,
                &mut runtime,
            )
        }
        #[cfg(not(feature = "pair-forest-account-evidence"))]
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

/// POOLCAP: `AS2L` on pair-forest builds; false on every other build and for every other instruction.
#[inline(always)]
fn is_set_deposit_limits_gate_v1(instruction_data: &[u8]) -> bool {
    #[cfg(feature = "pair-forest-account-evidence")]
    {
        crate::deposit_limits::is_set_deposit_limits_instruction_v1(instruction_data)
    }
    #[cfg(not(feature = "pair-forest-account-evidence"))]
    {
        let _ = instruction_data;
        false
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
        for magic in [b"ASIN", b"ASDI", b"ASPT", b"ASWD", b"ASPP", b"ASPF", b"ASPX", b"AS8I", b"AS8C", b"AS8D", b"ASQ8"] {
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
/// runtime that applies the System and SPL Token instructions the Pool sends, records every call, and can fail a
/// chosen call. The runtime's write-back rule is modelled: after a call, only an account that the instruction passes
/// writable and that is not executable may have changed; a change to any other account is undone and the call fails
/// (the runtime refreshes only writable, non-executable passed accounts and rejects a callee's change to any other).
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

    pub(crate) type Snapshot = Vec<(Pubkey, Pubkey, u64, Vec<u8>, bool, bool, bool)>;

    /// Every account as the `AccountInfo` shows it: key, owner, lamports, complete data, and the three flags.
    pub(crate) fn snapshot(infos: &[AccountInfo<'_>]) -> Snapshot {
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

    /// The outcome of `f`, with a panic as an outcome of its own (compared, not propagated).
    pub(crate) fn outcome<T>(f: impl FnOnce() -> T) -> Result<T, &'static str> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|_| "panic")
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

        fn set_data(info: &AccountInfo<'_>, data: Vec<u8>) {
            let data: &'static mut [u8] = Box::leak(data.into_boxed_slice());
            *info.data.borrow_mut() = data;
        }

        fn set_lamports(info: &AccountInfo<'_>, lamports: u64) {
            **info.lamports.borrow_mut() = lamports;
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

        fn effect(ix: &Instruction, infos: &[AccountInfo<'_>]) -> ProgramResult {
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
                        Self::set_data(to, std::vec![0u8; space as usize]);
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
                        Self::set_data(to, std::vec![0u8; Self::u64_at(d, 4) as usize]);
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
                        Self::set_data(to, std::vec![0u8; space as usize]);
                        to.assign(&owner);
                        Ok(())
                    }
                    9 => {
                        let at = Self::after_seed(d);
                        let to = Self::find(infos, &ix.accounts[0].pubkey)?;
                        Self::set_data(to, std::vec![0u8; Self::u64_at(d, at) as usize]);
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

        /// The runtime's rule: only an account the instruction passes writable and that is not executable may be
        /// changed by the call. Any other changed account is restored and the call fails.
        fn enforce_write_back(ix: &Instruction, infos: &[AccountInfo<'_>], before: &Snapshot) -> ProgramResult {
            let after = snapshot(infos);
            let mut refused = false;
            for (index, info) in infos.iter().enumerate() {
                if after[index] == before[index] {
                    continue;
                }
                let writable = ix.accounts.iter().any(|meta| meta.pubkey == *info.key && meta.is_writable);
                if !writable || info.executable {
                    refused = true;
                    Self::set_data(info, before[index].3.clone());
                    Self::set_lamports(info, before[index].2);
                    info.assign(&before[index].1);
                }
            }
            if refused {
                return Err(ProgramError::Custom(0xfa12));
            }
            Ok(())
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
            let before = snapshot(infos);
            let result = Self::effect(ix, infos);
            let refused = Self::enforce_write_back(ix, infos, &before);
            result.and(refused)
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

    /// The deployed account sizes the stage tests use: 0, the vault (165), the checkpoint (192), the marker (208), the
    /// master (384), the lane (768) and the root-history page (8,256).
    pub(crate) const REAL_SIZES: [usize; 7] = [0, 165, 192, 208, 384, 768, 8256];

    /// The Rent sysvar on the host for `Rent::get()` (as the existing pair-forest test does), restored on drop. The
    /// stubs are process-wide, so the tests that need them hold one lock while they run.
    static RENT_STUB_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    pub(crate) struct RentStubGuard(
        Option<std::boxed::Box<dyn solana_program::program_stubs::SyscallStubs>>,
        #[allow(dead_code)] std::sync::MutexGuard<'static, ()>,
    );
    impl Drop for RentStubGuard {
        fn drop(&mut self) {
            if let Some(previous) = self.0.take() {
                solana_program::program_stubs::set_syscall_stubs(previous);
            }
        }
    }
    pub(crate) fn rent_stub() -> RentStubGuard {
        struct RentStub;
        impl solana_program::program_stubs::SyscallStubs for RentStub {
            fn sol_get_rent_sysvar(&self, address: *mut u8) -> u64 {
                unsafe { address.cast::<Rent>().write(Rent::default()) };
                0
            }
        }
        let lock = RENT_STUB_LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        RentStubGuard(Some(solana_program::program_stubs::set_syscall_stubs(std::boxed::Box::new(RentStub))), lock)
    }
}

/// Round 2f differential tests: each rewritten function of this module against its frozen body (3d700effcab), kept
/// verbatim below (only renamed with a `frozen_` prefix and calling the other frozen bodies), on constructed inputs
/// that include every rejection the function can return, at the deployed account sizes. Compared: the outcome (a panic
/// is an outcome), the calls made (program, account metas, infos, data, signed or not, in order), and the key, owner,
/// lamports, data and flags of every account afterwards; where the new function returns copies, they are compared with
/// the accounts after the calls. The test runtime refreshes only writable, non-executable passed accounts.
#[cfg(test)]
pub(crate) mod x2f_cpi_read_differential {
    use super::x2f_test_support::{next, outcome, rent_stub, snapshot, Fixture, MockCpi, Snapshot, REAL_SIZES};
    use super::*;
    use std::{collections::BTreeSet, format, string::String, vec, vec::Vec};

    // ---- frozen bodies (3d700effcab), verbatim apart from the names ----

    pub(crate) fn frozen_require_payer_and_system_program(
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

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn frozen_create_or_allocate_pda_with_rent<'info, R: PoolCpiRuntimeV1>(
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
    pub(crate) fn frozen_create_or_allocate_with_seed_with_rent<'info, R: PoolCpiRuntimeV1>(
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

    pub(crate) fn frozen_require_initialized_empty_vault(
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

    pub(crate) fn frozen_create_or_allocate_pda<'info, R: PoolCpiRuntimeV1>(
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
    pub(crate) fn frozen_initialize_vault_account<'info, R: PoolCpiRuntimeV1>(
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

    // ---- inputs ----

    /// Payer, account and System program; `case` selects one change: a field of the payer, of the System program or
    /// of the account (every check's rejection), the account's lamports (zero, one, below, exactly at and above the
    /// rent for `exact`), or the payer's funds.
    pub(crate) fn system_fixtures(state: &mut u64, case: u64, exact: usize) -> (Fixture, Fixture, Fixture) {
        let mut payer = Fixture::new(Pubkey::new_from_array([1u8; 32]), system_program::id(), 10_000_000_000, vec![]);
        payer.signer = true;
        let mut system = Fixture::new(system_program::id(), native_loader::id(), 1, b"system_program".to_vec());
        system.writable = false;
        system.executable = true;
        let mut account = Fixture::new(Pubkey::new_from_array([2u8; 32]), system_program::id(), 0, vec![]);
        let at_rent = Rent::default().minimum_balance(exact).max(1);
        match case % 22 {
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
            13 => account.lamports = 1 + next(state) % at_rent,
            14 => account.lamports = at_rent,
            15 => account.lamports = at_rent + 1 + next(state) % 1_000_000,
            16 => payer.lamports = 0,
            17 => payer.lamports = next(state) % at_rent,
            18 => {
                account.lamports = 1;
                payer.lamports = 0;
            }
            19 => {
                // a System-owned signer payer that holds data (the payer data a boundary must not copy)
                payer.data = vec![7u8; 1 + (next(state) % 40_000) as usize];
            }
            20 => account.executable = true,
            _ => account.lamports = next(state) % 3,
        }
        (payer, account, system)
    }

    fn label<T: core::fmt::Debug>(result: &Result<Result<T, ProgramError>, &'static str>) -> String {
        match result {
            Ok(Ok(_)) => String::from("ok"),
            Ok(Err(err)) => format!("{err:?}"),
            Err(panic) => String::from(*panic),
        }
    }

    fn expect_reached(seen: &BTreeSet<String>, expected: &[&str]) {
        for wanted in expected {
            assert!(seen.contains(*wanted), "outcome {wanted} not reached; seen {seen:?}");
        }
    }

    /// The three PDA creation variants against `frozen_create_or_allocate_pda`.
    #[test]
    fn create_or_allocate_pda_variants_agree_with_the_frozen_body() {
        let _rent = rent_stub();
        let owner = Pubkey::new_from_array([9u8; 32]);
        let seeds: &[&[u8]] = &[b"seed", &[7u8]];
        let mut state = 0x2f00_u64;
        let mut seen = BTreeSet::new();
        for case in 0..220u64 {
            for exact in REAL_SIZES {
                for fail_at in [None, Some(0), Some(1), Some(2)] {
                    for variant in 0..3 {
                        let (mut p1, mut a1, mut s1) = system_fixtures(&mut state, case, exact);
                        let (mut p2, mut a2, mut s2) = (p1.clone(), a1.clone(), s1.clone());
                        let mut frozen_runtime = MockCpi::new(fail_at);
                        let mut new_runtime = MockCpi::new(fail_at);
                        let (frozen, frozen_after) = {
                            let (payer, account, system) = (p1.info(), a1.info(), s1.info());
                            let result = outcome(|| {
                                frozen_create_or_allocate_pda(&mut frozen_runtime, &payer, &account, &system, exact, &owner, seeds)
                            });
                            (result, snapshot(&[payer, account, system]))
                        };
                        let (new, new_after) = {
                            let (payer, account, system) = (p2.info(), a2.info(), s2.info());
                            let (result, copies): (_, Option<(Option<Pubkey>, crate::account_write::AccountCopyV1)>) = match variant {
                                0 => {
                                    let r = outcome(|| {
                                        create_or_allocate_pda_v1(&mut new_runtime, &payer, payer.owner, &account, &system, exact, &owner, seeds)
                                    });
                                    (r, None)
                                }
                                1 => {
                                    let r = outcome(|| {
                                        create_or_allocate_pda_copy_v1(&mut new_runtime, &payer, &account, &system, exact, &owner, seeds)
                                    });
                                    let copies = match &r {
                                        Ok(Ok(copy)) => Some((None, copy.clone())),
                                        _ => None,
                                    };
                                    (r.map(|inner| inner.map(|_| ())), copies)
                                }
                                _ => {
                                    let r = outcome(|| {
                                        create_or_allocate_pda_copy_owner_and_account_v1(
                                            &mut new_runtime, &payer, payer.owner, &account, &system, exact, &owner, seeds,
                                        )
                                    });
                                    let copies = match &r {
                                        Ok(Ok((payer_owner, copy))) => Some((Some(*payer_owner), copy.clone())),
                                        _ => None,
                                    };
                                    (r.map(|inner| inner.map(|_| ())), copies)
                                }
                            };
                            let after = snapshot(&[payer, account, system]);
                            if let Some((payer_owner, copy)) = copies {
                                assert_eq!((copy.copied_owner, copy.copied_lamports, &copy.copied_data), (after[1].1, after[1].2, &after[1].3));
                                if let Some(payer_owner) = payer_owner {
                                    assert_eq!(payer_owner, after[0].1);
                                }
                            }
                            (result, after)
                        };
                        let context = format!("case {case} exact {exact} fail {fail_at:?} variant {variant}");
                        assert_eq!(frozen, new, "{context}");
                        assert_eq!(frozen_runtime.calls, new_runtime.calls, "{context}");
                        assert_eq!(frozen_after, new_after, "{context}");
                        seen.insert(label(&frozen));
                    }
                }
            }
        }
        expect_reached(&seen, &["ok"]);
        for wanted in [
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::InvalidSystemProgram,
            PoolV1ProgramError::InvalidFreshAccount,
        ] {
            assert!(seen.contains(&format!("{:?}", ProgramError::from(wanted))), "{wanted:?} not reached; seen {seen:?}");
        }
        expect_reached(&seen, &["InsufficientFunds", "Custom(64017)"]);
    }

    #[test]
    fn create_or_allocate_with_seed_copy_agrees_with_the_frozen_body() {
        let rent = Rent::default();
        let owner = Pubkey::new_from_array([9u8; 32]);
        let seeds: &[&[u8]] = &[b"master", &[7u8]];
        let seed = "0123456789abcdef0123456789abcdef";
        let mut state = 0x2f01_u64;
        let mut seen = BTreeSet::new();
        for case in 0..300u64 {
            for exact in REAL_SIZES {
                for fail_at in [None, Some(0), Some(1), Some(2)] {
                    let (mut p1, mut a1, mut s1) = system_fixtures(&mut state, case, exact);
                    let mut b1 = Fixture::new(Pubkey::new_from_array([8u8; 32]), owner, 5, vec![1u8; 384]);
                    b1.writable = case % 5 == 0;
                    let (mut p2, mut a2, mut s2, mut b2) = (p1.clone(), a1.clone(), s1.clone(), b1.clone());
                    let mut frozen_runtime = MockCpi::new(fail_at);
                    let mut new_runtime = MockCpi::new(fail_at);
                    let (frozen, frozen_after) = {
                        let (payer, account, system, base) = (p1.info(), a1.info(), s1.info(), b1.info());
                        let result = outcome(|| {
                            frozen_create_or_allocate_with_seed_with_rent(
                                &mut frozen_runtime, &payer, &account, &base, seed, &system, exact, &owner, seeds, &rent,
                            )
                        });
                        (result, snapshot(&[payer, account, system, base]))
                    };
                    let (new, new_after) = {
                        let (payer, account, system, base) = (p2.info(), a2.info(), s2.info(), b2.info());
                        let result = outcome(|| {
                            create_or_allocate_with_seed_copy_with_rent_v1(
                                &mut new_runtime, &payer, &account, &base, seed, &system, exact, &owner, seeds, &rent,
                            )
                        });
                        let after = snapshot(&[payer, account, system, base]);
                        if let Ok(Ok(copy)) = &result {
                            assert_eq!((copy.copied_owner, copy.copied_lamports, &copy.copied_data), (after[1].1, after[1].2, &after[1].3));
                        }
                        (result.map(|inner| inner.map(|_| ())), after)
                    };
                    let context = format!("case {case} exact {exact} fail {fail_at:?}");
                    assert_eq!(frozen, new, "{context}");
                    assert_eq!(frozen_runtime.calls, new_runtime.calls, "{context}");
                    assert_eq!(frozen_after, new_after, "{context}");
                    seen.insert(label(&frozen));
                }
            }
        }
        for wanted in [
            PoolV1ProgramError::InvalidPayer,
            PoolV1ProgramError::InvalidSystemProgram,
            PoolV1ProgramError::InvalidFreshAccount,
        ] {
            assert!(seen.contains(&format!("{:?}", ProgramError::from(wanted))), "{wanted:?} not reached; seen {seen:?}");
        }
        expect_reached(&seen, &["ok", "InsufficientFunds", "Custom(64017)"]);
    }

    /// The payer check with the owner as a value: given the payer's own owner it is the frozen check; given another
    /// owner value it is the frozen check on a payer with that owner (what the boundary returns after a call).
    #[test]
    fn require_payer_owner_and_system_program_agrees_with_the_frozen_body() {
        let mut state = 0x2f02_u64;
        let mut seen = BTreeSet::new();
        for case in 0..3000u64 {
            let (mut payer, _, mut system) = system_fixtures(&mut state, case, 0);
            payer.signer ^= next(&mut state) % 7 == 0;
            payer.executable ^= next(&mut state) % 7 == 0;
            system.writable ^= next(&mut state) % 7 == 0;
            let other_owner = if next(&mut state) % 3 == 0 { Pubkey::new_from_array([3u8; 32]) } else { system_program::id() };
            let frozen_same = {
                let (p, s) = (payer.info(), system.info());
                let new = outcome(|| require_payer_owner_and_system_program_v1(&p, p.owner, &s));
                let frozen = outcome(|| frozen_require_payer_and_system_program(&p, &s));
                assert_eq!(new, frozen, "case {case}");
                assert_eq!(outcome(|| require_payer_and_system_program(&p, &s)), frozen, "case {case}");
                frozen
            };
            seen.insert(label(&frozen_same));
            let mut moved = payer.clone();
            moved.owner = other_owner;
            let (p, s, q) = (payer.info(), system.info(), moved.info());
            let new = outcome(|| require_payer_owner_and_system_program_v1(&p, &other_owner, &s));
            let frozen = outcome(|| frozen_require_payer_and_system_program(&q, &s));
            assert_eq!(new, frozen, "case {case} other owner");
        }
        for wanted in [PoolV1ProgramError::InvalidPayer, PoolV1ProgramError::InvalidSystemProgram] {
            assert!(seen.contains(&format!("{:?}", ProgramError::from(wanted))), "{wanted:?} not reached; seen {seen:?}");
        }
        expect_reached(&seen, &["ok"]);
    }

    fn vault_fixtures(program_id: &Pubkey, pool: &Pubkey, mint: &Pubkey, state: &mut u64, case: u64) -> Fixture {
        let key = pool_v1_vault_token_account_address(program_id, pool).0;
        let authority = pool_v1_vault_authority_address(program_id, pool).0;
        let mut data = vec![0u8; LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
        data[..32].copy_from_slice(mint.as_ref());
        data[32..64].copy_from_slice(authority.as_ref());
        data[108] = 1;
        let mut vault = Fixture::new(key, LEGACY_SPL_TOKEN_PROGRAM_ID, 2_039_280, data);
        match case % 16 {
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
            13 => vault.data = vec![0u8; 8256],
            14 => vault.data.push(0),
            _ => vault.data[129] = 1,
        }
        vault
    }

    /// The vault check on a copy against the frozen check on an account in the copied state.
    #[test]
    fn require_initialized_empty_vault_copy_agrees_with_the_frozen_body() {
        let program_id = Pubkey::new_from_array([11u8; 32]);
        let pool = Pubkey::new_from_array([12u8; 32]);
        let mint = Pubkey::new_from_array([13u8; 32]);
        let mut state = 0x2f03_u64;
        let mut seen = BTreeSet::new();
        for case in 0..1600u64 {
            let mut vault = vault_fixtures(&program_id, &pool, &mint, &mut state, case);
            let info = vault.info();
            let copy = crate::processor::account_copy_v1(&info).unwrap();
            let frozen = outcome(|| frozen_require_initialized_empty_vault(&program_id, &pool, &mint, &info));
            assert_eq!(outcome(|| require_initialized_empty_vault(&program_id, &pool, &mint, &info, pool_v1_vault_authority_address(&program_id, &pool).0)), frozen, "case {case}");
            assert_eq!(
                outcome(|| require_initialized_empty_vault_copy_v1(&program_id, &pool, &mint, &info, &copy, pool_v1_vault_authority_address(&program_id, &pool).0)),
                frozen,
                "case {case}"
            );
            seen.insert(label(&frozen));
        }
        for wanted in [
            PoolV1ProgramError::InvalidVaultTokenAddress,
            PoolV1ProgramError::UnsupportedTokenConfiguration,
            PoolV1ProgramError::InvalidTokenAccount,
        ] {
            assert!(seen.contains(&format!("{:?}", ProgramError::from(wanted))), "{wanted:?} not reached; seen {seen:?}");
        }
        expect_reached(&seen, &["ok"]);
    }

    #[test]
    fn initialize_vault_account_agrees_with_the_frozen_body() {
        let _rent = rent_stub();
        let program_id = Pubkey::new_from_array([11u8; 32]);
        let pool = Pubkey::new_from_array([12u8; 32]);
        let mut state = 0x2f04_u64;
        let mut seen = BTreeSet::new();
        for case in 0..400u64 {
            for preparation in [VaultPreparationV1::CreateAndInitialize, VaultPreparationV1::InitializedEmpty] {
                for fail_at in [None, Some(0), Some(1), Some(2), Some(3)] {
                    let (mut p1, mut v1, mut s1) = system_fixtures(&mut state, case, LEGACY_SPL_TOKEN_ACCOUNT_BYTES);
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
                        let result = outcome(|| {
                            frozen_initialize_vault_account(
                                &mut frozen_runtime, &program_id, &pool, &mint, &vault, &token, &payer, &system, preparation,
                            )
                        });
                        (result, snapshot(&[payer, vault, system, mint, token]))
                    };
                    let (new, new_after) = {
                        let (payer, vault, system, mint, token) = (p2.info(), v2.info(), s2.info(), m2.info(), t2.info());
                        let result = outcome(|| {
                            initialize_vault_account(
                                &mut new_runtime, &program_id, &pool, &mint, &vault, &token, &payer, payer.owner, &system,
                                preparation, pool_v1_vault_authority_address(&program_id, &pool).0,
                            )
                        });
                        (result, snapshot(&[payer, vault, system, mint, token]))
                    };
                    let context = format!("case {case} {preparation:?} fail {fail_at:?}");
                    assert_eq!(frozen, new, "{context}");
                    assert_eq!(frozen_runtime.calls, new_runtime.calls, "{context}");
                    assert_eq!(frozen_after, new_after, "{context}");
                    seen.insert(label(&frozen));
                }
            }
        }
        for wanted in [PoolV1ProgramError::InvalidPayer, PoolV1ProgramError::InvalidFreshAccount] {
            assert!(seen.contains(&format!("{:?}", ProgramError::from(wanted))), "{wanted:?} not reached; seen {seen:?}");
        }
        expect_reached(&seen, &["ok", "Custom(64017)"]);
    }

    /// A snapshot type re-export for the stage differentials in other modules.
    #[allow(dead_code)]
    pub(crate) type StageSnapshot = Snapshot;
}

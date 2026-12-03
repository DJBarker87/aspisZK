//! Account boundaries: the only place in the Pool that takes a mutable handle on account data (the write boundary)
//! and the only place that reads an account after a cross-program call that the call may have changed (the CPI read
//! boundaries below it).
//!
//! Every account-data write of the four deployed handlers goes through the function below. Its callers decide
//! everything (the account, the byte range and the bytes) in plain-value code; this function only borrows the data
//! and copies. The Charon and Aeneas tools cannot express a write through the SDK's `RefMut<&mut [u8]>`, so this
//! function is made opaque by name in the emission and is reported as an account write boundary item.
//!
//! Contract on bytes: after `write_account_data_v1(account, start, end, bytes)` returns `Ok(())`, the account's data
//! equals its old data with `bytes` at `start..end`; every other field of the account and every other account are
//! unchanged. If the borrow fails, the borrow error is returned unchanged and nothing is changed. Since round 2d each
//! handler checks `start <= end`, `end - start == bytes.len()` and `end <=` the data length (`write_range_fits_v1`)
//! for all its writes before its first write, with an error return otherwise: the contract is total, no call relies
//! on a panic here. For SPL token pools the Pool moves tokens only through Token invocations; for the native-SOL
//! pool the Pool debits its own native-vault PDA through `transfer_lamports_v1` below (also opaque by name).

use solana_program::{account_info::AccountInfo, entrypoint::ProgramResult, instruction::Instruction, program, program_error::ProgramError, pubkey::Pubkey};

#[inline(always)]
pub(crate) fn write_account_data_v1(account: &AccountInfo<'_>, start: usize, end: usize, bytes: &[u8]) -> ProgramResult {
    let mut data = match account.try_borrow_mut_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    data[start..end].copy_from_slice(bytes);
    Ok(())
}

/// Direct lamport transfer from a program-owned account to a recipient account (native-SOL vault settlement).
///
/// Contract: the caller has already checked that `from` is owned by this program, both accounts are writable,
/// non-executable and distinct, `from.lamports() >= amount`, `from.lamports() - amount >= rent_min`, and
/// `to.lamports() + amount` does not overflow `u64`. After `transfer_lamports_v1(from, to, amount)` returns `Ok(())`,
/// `from`'s lamports decreased by `amount` and `to`'s lamports increased by `amount`; every other field of both
/// accounts and every other account are unchanged.
#[inline(always)]
pub(crate) fn transfer_lamports_v1(
    from: &AccountInfo<'_>,
    to: &AccountInfo<'_>,
    amount: u64,
) -> ProgramResult {
    let mut from_lamports = match from.try_borrow_mut_lamports() {
        Ok(lamports) => lamports,
        Err(err) => return Err(err),
    };
    let mut to_lamports = match to.try_borrow_mut_lamports() {
        Ok(lamports) => lamports,
        Err(err) => return Err(err),
    };
    let next_from = match (**from_lamports).checked_sub(amount) {
        Some(value) => value,
        None => return Err(crate::error::PoolV1ProgramError::InsufficientVaultFunds.into()),
    };
    let next_to = match (**to_lamports).checked_add(amount) {
        Some(value) => value,
        None => return Err(crate::error::PoolV1ProgramError::ArithmeticOverflow.into()),
    };
    **from_lamports = next_from;
    **to_lamports = next_to;
    Ok(())
}

extern crate alloc;

/// The owner, lamports and data of one account, copied by value by a CPI read boundary after its call.
///
/// CPI read boundaries. On Solana, when a cross-program call returns, the runtime writes the owner, lamports, data
/// length and data of every account that the instruction passes writable (and that is not executable) back into the
/// caller's `AccountInfo` memory; it changes nothing else. The translation passes `AccountInfo` as a value, so a read of
/// those fields of such an account after the call has to come back from the call as a value. Each function below
/// makes exactly one `invoke` or `invoke_signed`, then copies, of one or two of the accounts in the same
/// `account_infos` (by index), the owner, lamports and data, or the owner alone, and returns the copies: no check, no
/// branch on data, no arithmetic, no loop other than the copy. Every check stays in the callers and runs on the returned
/// values. The boundaries copy only what the caller reads afterwards. They are made opaque by name in the emission, as
/// the write boundary is.
///
/// Contract: if the call returns an error, that error is returned unchanged and nothing is copied. Otherwise each
/// returned copy holds the named fields of `account_infos[index]` as they are after the call, and the copy changes
/// nothing. A failed borrow returns the borrow error. At the deployed features no borrow of an account is live at any
/// call site of these functions (Stream C's borrow review of round 2f); `pair_processor` (compiled, reached only with
/// the undeployed `pair-afterstate-evidence` feature) holds three data borrows across its call, of accounts other than
/// the two it copies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AccountCopyV1 {
    pub(crate) copied_owner: Pubkey,
    pub(crate) copied_lamports: u64,
    pub(crate) copied_data: alloc::vec::Vec<u8>,
}

#[inline(always)]
pub(crate) fn invoke_copy_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
    index: usize,
) -> Result<AccountCopyV1, ProgramError> {
    match program::invoke(instruction, account_infos) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let data = match account_infos[index].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok(AccountCopyV1 {
        copied_owner: *account_infos[index].owner,
        copied_lamports: account_infos[index].lamports(),
        copied_data: data.to_vec(),
    })
}

#[inline(always)]
pub(crate) fn invoke_copy_two_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
    first: usize,
    second: usize,
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    match program::invoke(instruction, account_infos) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let first_data = match account_infos[first].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    let second_data = match account_infos[second].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok((
        AccountCopyV1 {
            copied_owner: *account_infos[first].owner,
            copied_lamports: account_infos[first].lamports(),
            copied_data: first_data.to_vec(),
        },
        AccountCopyV1 {
            copied_owner: *account_infos[second].owner,
            copied_lamports: account_infos[second].lamports(),
            copied_data: second_data.to_vec(),
        },
    ))
}

#[inline(always)]
pub(crate) fn invoke_signed_copy_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
    signer_seeds: &[&[&[u8]]],
    index: usize,
) -> Result<AccountCopyV1, ProgramError> {
    match program::invoke_signed(instruction, account_infos, signer_seeds) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let data = match account_infos[index].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok(AccountCopyV1 {
        copied_owner: *account_infos[index].owner,
        copied_lamports: account_infos[index].lamports(),
        copied_data: data.to_vec(),
    })
}

#[inline(always)]
pub(crate) fn invoke_signed_copy_owner_and_account_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
    signer_seeds: &[&[&[u8]]],
    owner_index: usize,
    index: usize,
) -> Result<(Pubkey, AccountCopyV1), ProgramError> {
    match program::invoke_signed(instruction, account_infos, signer_seeds) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let data = match account_infos[index].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok((
        *account_infos[owner_index].owner,
        AccountCopyV1 {
            copied_owner: *account_infos[index].owner,
            copied_lamports: account_infos[index].lamports(),
            copied_data: data.to_vec(),
        },
    ))
}

#[inline(always)]
pub(crate) fn invoke_signed_copy_two_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
    signer_seeds: &[&[&[u8]]],
    first: usize,
    second: usize,
) -> Result<(AccountCopyV1, AccountCopyV1), ProgramError> {
    match program::invoke_signed(instruction, account_infos, signer_seeds) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let first_data = match account_infos[first].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    let second_data = match account_infos[second].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
    Ok((
        AccountCopyV1 {
            copied_owner: *account_infos[first].owner,
            copied_lamports: account_infos[first].lamports(),
            copied_data: first_data.to_vec(),
        },
        AccountCopyV1 {
            copied_owner: *account_infos[second].owner,
            copied_lamports: account_infos[second].lamports(),
            copied_data: second_data.to_vec(),
        },
    ))
}

#[inline(never)]
pub(crate) fn invoke_for_return_data_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
) -> Result<Option<(Pubkey, alloc::vec::Vec<u8>)>, ProgramError> {
    program::set_return_data(&[]);
    program::invoke(instruction, account_infos)?;
    Ok(program::get_return_data())
}

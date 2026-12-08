//! TEST FIXTURE ONLY. Installed at SPL Token's address in one offline failure
//! case. Golden settlement/CU cases use real SPL Token. This fixture applies
//! the withdrawal's exact balance delta, then fails the fee CPI deliberately.
#![allow(unexpected_cfgs)]
use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, program_error::ProgramError,
    pubkey::Pubkey,
};
solana_program::entrypoint!(process);
pub fn process(id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [vault, mint, destination, authority] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != 10
        || data[0] != 12
        || data[9] != 6
        || !authority.is_signer
        || !vault.is_writable
        || !destination.is_writable
        || vault.owner != id
        || destination.owner != id
        || mint.key.to_bytes() != [0x42; 32]
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let amount = u64::from_le_bytes(data[1..9].try_into().unwrap());
    if destination.key.to_bytes() == [9; 32] && matches!(amount, 37 | 37_000) {
        return Err(ProgramError::Custom(0xfee2));
    }
    if destination.key.to_bytes() != [6; 32] || !matches!(amount, 250 | 250_000) {
        return Err(ProgramError::InvalidArgument);
    }
    let mut source = vault.try_borrow_mut_data()?;
    let mut dest = destination.try_borrow_mut_data()?;
    if source.len() != 165 || dest.len() != 165 || source[32..64] != authority.key.to_bytes() {
        return Err(ProgramError::InvalidAccountData);
    }
    let before = u64::from_le_bytes(source[64..72].try_into().unwrap());
    let after = before
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    let received = u64::from_le_bytes(dest[64..72].try_into().unwrap())
        .checked_add(amount)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    source[64..72].copy_from_slice(&after.to_le_bytes());
    dest[64..72].copy_from_slice(&received.to_le_bytes());
    Ok(())
}

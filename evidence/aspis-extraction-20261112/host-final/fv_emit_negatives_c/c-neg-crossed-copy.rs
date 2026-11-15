use solana_program::{account_info::AccountInfo, instruction::Instruction, program, program_error::ProgramError, pubkey::Pubkey};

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
            copied_data: first_data.to_vec(),
        },
    ))
}


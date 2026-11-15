use solana_program::{account_info::AccountInfo, instruction::Instruction, program, program_error::ProgramError, pubkey::Pubkey};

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


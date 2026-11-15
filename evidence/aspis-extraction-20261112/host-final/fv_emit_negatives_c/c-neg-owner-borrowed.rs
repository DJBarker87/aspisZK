use solana_program::{account_info::AccountInfo, instruction::Instruction, program, program_error::ProgramError, pubkey::Pubkey};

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
    let payer_data = match account_infos[owner_index].try_borrow_data() {
        Ok(data) => data,
        Err(err) => return Err(err),
    };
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

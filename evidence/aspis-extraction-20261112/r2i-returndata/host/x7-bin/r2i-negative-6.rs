#[inline(never)]
pub(crate) fn invoke_for_return_data_v1(
    instruction: &Instruction,
    account_infos: &[AccountInfo<'_>],
) -> Result<Option<(Pubkey, alloc::vec::Vec<u8>)>, ProgramError> {
    program::set_return_data(&[]);
    program::invoke(instruction, account_infos).map_err(|_| ProgramError::InvalidArgument)?;
    Ok(program::get_return_data())
}

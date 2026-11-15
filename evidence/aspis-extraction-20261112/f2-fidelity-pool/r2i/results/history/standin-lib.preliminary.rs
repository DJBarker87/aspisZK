// Status: target not yet established. Test-only misbehaving verifier; nothing proved.
use solana_program::{account_info::AccountInfo, entrypoint::ProgramResult, program::set_return_data, program_error::ProgramError, pubkey::Pubkey};
solana_program::entrypoint!(process);
fn process(_: &Pubkey, _: &[AccountInfo], _: &[u8]) -> ProgramResult {
    let good = include_bytes!("return.bin");
    match option_env!("F2R_MODE").unwrap_or("none") {
        "none" => (),
        "791" => set_return_data(&good[..791]),
        "793" => { let mut b = [0u8; 793]; b[..792].copy_from_slice(good); set_return_data(&b); },
        "decode" => set_return_data(&[255u8;792]),
        "mismatch" => { let mut b = *good; b[100] ^= 1; set_return_data(&b); },
        "error" => return Err(ProgramError::Custom(4242)),
        _ => return Err(ProgramError::InvalidArgument),
    }
    Ok(())
}

#[inline(never)]
fn set_return_data_v1(data: &[u8]) {
    solana_program::program::set_return_data(&[]);
}
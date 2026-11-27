//! Status: target not yet established. Offline v1 wire for a loopback-only
//! simulateTransaction capability probe; no signing key and no broadcast.
fn main() {
    let payer = solana_program::pubkey::Pubkey::new_from_array([14; 32]);
    #[allow(deprecated)]
    let ix = solana_program::system_instruction::transfer(
        &payer,
        &solana_program::pubkey::Pubkey::new_from_array([15; 32]),
        1,
    );
    let m = aspis_wallet::transaction_v1::message(&[ix], payer, [0; 32]).unwrap();
    let wire = aspis_wallet::transaction_v1::wire(m, vec![[0; 64]]).unwrap();
    use base64::Engine;
    println!("{}", base64::engine::general_purpose::STANDARD.encode(wire));
}

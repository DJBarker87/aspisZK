//! Status: target not yet established. Native SOL (lamport vault) around the Pool.
//!
//! The Pool holds SOL directly as lamports in a Pool-owned 0-byte PDA (`pool_v1_native_vault_address`).
//! There is no wrapped-SOL mint, no ATA creation, no SyncNative, and no CloseAccount.
//!
//! - Shielding: one Pool deposit instruction; the Pool executes a System transfer of `value * 10^6`
//!   lamports directly from the user's plain SOL account into the native vault PDA.
//! - Withdrawal / fee payout: the statement's destination and fee-payout keys are plain SOL addresses.
//!   The Pool debits its native vault PDA directly to the recipient and relayer. The recipient never signs
//!   and needs no token account; any positive withdrawal (`>= 10^6` lamports) exceeds the 0-byte rent-exempt
//!   minimum (890,880 lamports).

use crate::{delivery::Delivery, deposit::deposit_instruction, terminal::Deployment, Error};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_master_address, NATIVE_SOL_ASSET_MINT,
    NATIVE_SOL_DECIMALS, NATIVE_SOL_TOKEN_PROGRAM_ID,
};
use solana_program::{instruction::Instruction, pubkey::Pubkey};

/// Distinguished native-SOL asset tag in `PoolIdentityV1::asset_mint` (no SPL mint account exists).
pub const NATIVE_ASSET_MINT: Pubkey = NATIVE_SOL_ASSET_MINT;
/// Distinguished native-SOL program tag in `PoolIdentityV1::token_program`.
pub const NATIVE_TOKEN_PROGRAM_ID: Pubkey = NATIVE_SOL_TOKEN_PROGRAM_ID;
/// Decimals of native SOL (9), giving a Pool value unit of `10^6` lamports (0.001 SOL).
pub const NATIVE_DECIMALS: u8 = NATIVE_SOL_DECIMALS;

/// True iff `d` targets the native-SOL lamport-vault pool.
pub fn is_native_sol_deployment(d: &Deployment) -> bool {
    d.mint == NATIVE_SOL_ASSET_MINT && d.token_program == NATIVE_SOL_TOKEN_PROGRAM_ID
}

/// Build the `Deployment` configuration for a native-SOL pool.
pub fn native_sol_deployment(
    pool: Pubkey,
    registry_program: Pubkey,
    verifier: Pubkey,
) -> Deployment {
    Deployment {
        pool,
        mint: NATIVE_SOL_ASSET_MINT,
        registry_program,
        verifier,
        token_program: NATIVE_SOL_TOKEN_PROGRAM_ID,
    }
}

/// Canonical forest master PDA for the native-SOL pool of `pool`.
pub fn native_sol_master(pool: &Pubkey) -> Pubkey {
    pool_v1_pair_forest_master_address(pool, &NATIVE_SOL_ASSET_MINT).0
}

/// Canonical Pool-owned lamport vault PDA for the native-SOL pool of `pool`.
pub fn native_sol_vault(pool: &Pubkey) -> Pubkey {
    let master = native_sol_master(pool);
    pool_v1_native_vault_address(pool, &master).0
}

/// Exact lamports for a positive Pool statement `value` (`value * 10^6`).
pub fn native_sol_lamports(value: u32) -> Result<u64, Error> {
    crate::notes::positive_value(value)?;
    crate::units::value_to_base_units(value, NATIVE_DECIMALS)
}

/// Build the single Pool deposit instruction that shields `note.opening.value() * 10^6` lamports
/// from `depositor` into the Pool-owned native vault PDA via System transfer. No wrapping.
pub fn shield_sol_instruction(
    d: &Deployment,
    domain: [u8; 32],
    depositor: Pubkey,
    next_pair_index: u64,
    genesis_page: bool,
    note: Delivery<'_>,
) -> Result<Instruction, Error> {
    if !is_native_sol_deployment(d) {
        return Err(Error::InvalidBinding);
    }
    deposit_instruction(d, domain, depositor, depositor, depositor, next_pair_index, genesis_page, note)
}

/// Plain SOL withdrawal destination: the recipient's address directly (no wSOL ATA, no ephemeral key).
pub fn withdrawal_sol_destination(recipient: &Pubkey) -> Pubkey {
    *recipient
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        envelope::ViewingSecretKeyV1,
        notes::generate_note,
        terminal::terminal_instruction,
    };
    use aspis_pool::{
        pool_v1_pair_forest_native_terminal_bump_hints_v1,
        split_pair_forest_terminal_bump_hints_v1, LEGACY_SPL_TOKEN_PROGRAM_ID,
    };
    use aspis_statement::{
        pool_v1::{
            encode_pool_v1_pair_forest_terminal_request_v1, PoolV1PairForestTerminalPaymentV1,
            PoolV1PairForestTerminalRequestV1, PoolV1WithdrawalPublicV1,
        },
        VALUE_LIMIT,
    };

    #[test]
    fn shield_sol_uses_system_transfer_with_no_wrapping() {
        let pool = Pubkey::new_from_array([1; 32]);
        let d = native_sol_deployment(
            pool,
            Pubkey::new_from_array([3; 32]),
            Pubkey::new_from_array([5; 32]),
        );
        let depositor = Pubkey::new_from_array([9; 32]);
        let sk = ViewingSecretKeyV1::from_bytes([17; 32]).unwrap();
        let pk = sk.public_key().unwrap();
        let vault = native_sol_vault(&pool);

        for (value, lamports) in [
            (1u32, 1_000_000u64),
            (1_000, 1_000_000_000),
            (VALUE_LIMIT - 1, 1_073_741_823_000_000),
        ] {
            assert_eq!(native_sol_lamports(value).unwrap(), lamports);
            let n = generate_note(value, 77).unwrap();
            for (index, genesis, expected_len) in [(0, true, 6), (1, false, 6), (255, false, 7)] {
                let ix = shield_sol_instruction(
                    &d,
                    [7; 32],
                    depositor,
                    index,
                    genesis,
                    Delivery {
                        opening: n.opening(),
                        viewing_key: &pk,
                    },
                )
                .unwrap();
                assert_eq!(ix.program_id, pool);
                assert_eq!(&ix.data[..4], b"AS8D");
                assert_eq!(ix.accounts.len(), expected_len);
                let tail = &ix.accounts[expected_len - 3..];
                assert_eq!(tail[0].pubkey, depositor);
                assert!(tail[0].is_signer && tail[0].is_writable);
                assert_eq!(tail[1].pubkey, vault);
                assert!(!tail[1].is_signer && tail[1].is_writable);
                assert_eq!(tail[2].pubkey, Pubkey::default());
                assert!(!tail[2].is_signer && !tail[2].is_writable);
                assert!(ix.accounts.iter().all(|m| m.pubkey != LEGACY_SPL_TOKEN_PROGRAM_ID));
            }
        }
        assert_eq!(native_sol_lamports(0).unwrap_err(), Error::InvalidValue);
        assert!(native_sol_lamports(VALUE_LIMIT).is_err());
    }

    #[test]
    fn withdrawal_credits_plain_sol_address_without_wrapping() {
        let recipient = Pubkey::new_from_array([7; 32]);
        assert_eq!(withdrawal_sol_destination(&recipient), recipient);

        let pool = Pubkey::new_from_array([1; 32]);
        let d = native_sol_deployment(
            pool,
            Pubkey::new_from_array([3; 32]),
            Pubkey::new_from_array([5; 32]),
        );
        let master = native_sol_master(&pool);
        let vault = native_sol_vault(&pool);
        let payout = Pubkey::new_from_array([8; 32]);
        let payer = Pubkey::new_from_array([9; 32]);
        let checkpoint = Pubkey::new_from_array([10; 32]);
        let used_key = [11u8; 32];
        let request = PoolV1PairForestTerminalRequestV1 {
            pool_program: pool.to_bytes(),
            verifier_profile: [12; 32],
            verifier_release: [13; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                pool: master.to_bytes(),
                deployment_domain: [14; 32],
                anchor_sequence: 1,
                anchor_root: [aspis_core::field::M31(1); 8],
                nullifier: [aspis_core::field::M31(2); 8],
                asset_id: aspis_core::field::M31(77),
                amount: 250,
                destination_token_account: recipient.to_bytes(),
                change_commitment: [aspis_core::field::M31(3); 8],
                fee_amount: 37,
                fee_payout_token_account: payout.to_bytes(),
                delivery_digest: [15; 32],
            }),
        };
        let artifact = crate::spend::test_artifact_at(request, vec![], 1);
        let req_bytes = encode_pool_v1_pair_forest_terminal_request_v1(artifact.request()).unwrap();
        let ix = terminal_instruction(&artifact, &d, payer, checkpoint).unwrap();
        let (decoded_req, hints) = split_pair_forest_terminal_bump_hints_v1(&ix.data).unwrap();
        assert_eq!(decoded_req, req_bytes.as_slice());
        assert_eq!(hints.vault_authority, 0);
        assert_eq!(
            hints.vault_token_account,
            aspis_pool::pool_v1_native_vault_address(&pool, &master).1
        );
        let lane_id = aspis_statement::pool_v1::pool_v1_pair_forest_output_lane_v1(
            request.public.nullifier(),
        )
        .unwrap();
        let lane = aspis_pool::pool_v1_pair_forest_lane_address(&pool, &master, lane_id)
            .unwrap()
            .0;
        assert_eq!(
            hints,
            pool_v1_pair_forest_native_terminal_bump_hints_v1(&pool, &master, &lane, 1, true)
        );
        // Custody accounts before [verifier_checkpoint, instructions_sysvar]: [vault, recipient, payout].
        let n = ix.accounts.len();
        assert_eq!(ix.accounts[n - 5].pubkey, vault);
        assert!(ix.accounts[n - 5].is_writable && !ix.accounts[n - 5].is_signer);
        assert_eq!(ix.accounts[n - 4].pubkey, recipient);
        assert!(ix.accounts[n - 4].is_writable && !ix.accounts[n - 4].is_signer);
        assert_eq!(ix.accounts[n - 3].pubkey, payout);
        assert!(ix.accounts[n - 3].is_writable && !ix.accounts[n - 3].is_signer);
        assert!(ix.accounts.iter().all(|m| m.pubkey != LEGACY_SPL_TOKEN_PROGRAM_ID));
    }
}

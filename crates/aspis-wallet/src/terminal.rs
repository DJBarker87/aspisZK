//! Status: target not yet established. B1/B2 layout only, no upload/submission.
use crate::{spend::ProofArtifact, Error};
use aspis_pool::*;
use aspis_statement::{encode_digest_canonical, pool_v1::*};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};

/// Trusted deployment configuration supplied by the application, never RPC input.
/// Registry/entry identity authentication still occurs inside the pinned Pool.
pub struct Deployment {
    pub pool: Pubkey,
    pub mint: Pubkey,
    /// Trusted registry program id; account PDAs are derived from the request.
    pub registry_program: Pubkey,
    pub verifier: Pubkey,
    pub token_program: Pubkey,
}
fn ro(key: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}
fn rw(key: Pubkey) -> AccountMeta {
    AccountMeta::new(key, false)
}

pub fn terminal_instruction(
    artifact: &ProofArtifact,
    deployment: &Deployment,
    payer: Pubkey,
    verifier_checkpoint: Pubkey,
) -> Result<Instruction, Error> {
    build_terminal(
        artifact.request(),
        artifact.next_pair_index(),
        artifact.used_key(),
        deployment,
        payer,
        verifier_checkpoint,
    )
}

fn build_terminal(
    request: &PoolV1PairForestTerminalRequestV1,
    index: u64,
    used_key: [u8; 32],
    d: &Deployment,
    payer: Pubkey,
    verifier_checkpoint: Pubkey,
) -> Result<Instruction, Error> {
    if index >= POOL_V1_PAIR_CAPACITY || request.pool_program != d.pool.to_bytes() {
        return Err(Error::InvalidBinding);
    }
    let (master_bytes, sequence, withdrawal, destination, fee, payout) = match request.public {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => (
            p.pool,
            p.anchor_sequence,
            false,
            None,
            p.fee_amount,
            p.fee_payout_token_account,
        ),
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => (
            p.pool,
            p.anchor_sequence,
            true,
            Some(p.destination_token_account),
            p.fee_amount,
            p.fee_payout_token_account,
        ),
    };
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    if master.to_bytes() != master_bytes {
        return Err(Error::InvalidBinding);
    }
    let checkpoint = pool_v1_pair_forest_checkpoint_address(&d.pool, &master, sequence).0;
    let output_lane = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
        .map_err(|_| Error::Failed)?;
    let lane = pool_v1_pair_forest_lane_address(&d.pool, &master, output_lane)
        .map_err(|_| Error::Failed)?
        .0;
    let current = root_history_location(index);
    let next = root_history_location(index + 1);
    let page = pool_v1_root_page_address(&d.pool, &lane, current.page_number).0;
    let is_native = crate::native::is_native_sol_deployment(d);
    let hints = if is_native {
        pool_v1_pair_forest_native_terminal_bump_hints_v1(
            &d.pool,
            &master,
            &lane,
            index,
            withdrawal || fee > 0,
        )
    } else {
        pool_v1_pair_forest_terminal_bump_hints_v1(
            &d.pool,
            &master,
            &lane,
            index,
            withdrawal || fee > 0,
        )
    };
    let marker = pool_v1_pair_forest_nullifier_marker_address(
        &d.pool,
        &master,
        &encode_digest_canonical(request.public.nullifier()),
    )
    .map_err(|_| Error::Failed)?
    .0;
    let current_page = if current.page_number == next.page_number {
        rw(page)
    } else {
        ro(page)
    };
    let mut accounts = vec![ro(master), ro(checkpoint), rw(lane), current_page];
    if current.page_number != next.page_number {
        accounts.push(rw(pool_v1_root_page_address(
            &d.pool,
            &lane,
            next.page_number,
        )
        .0));
    }
    let registry_account =
        aspis_registry::pool_v1_verifier_registry_v2_address(&d.registry_program, &master).0;
    let verifier_entry = aspis_registry::pool_v1_verifier_entry_v2_address(
        &d.registry_program,
        &master,
        &request.verifier_profile,
        &request.verifier_release,
    )
    .0;
    accounts.extend([
        rw(marker),
        AccountMeta::new(payer, true),
        ro(Pubkey::default()),
        ro(registry_account),
        ro(verifier_entry),
        ro(d.verifier),
        ro(Pubkey::new_from_array(used_key)),
    ]);
    if is_native {
        if let Some(destination) = destination {
            accounts.extend([
                rw(pool_v1_native_vault_address(&d.pool, &master).0),
                rw(Pubkey::new_from_array(destination)),
            ]);
        } else if fee > 0 {
            accounts.push(rw(pool_v1_native_vault_address(&d.pool, &master).0));
        }
        if fee > 0 {
            accounts.push(rw(Pubkey::new_from_array(payout)));
        }
    } else {
        if let Some(destination) = destination {
            accounts.extend([
                ro(d.mint),
                rw(pool_v1_vault_token_account_address(&d.pool, &master).0),
                rw(Pubkey::new_from_array(destination)),
                ro(pool_v1_vault_authority_address(&d.pool, &master).0),
                ro(d.token_program),
            ]);
        }
        if !withdrawal && fee > 0 {
            accounts.extend([
                ro(d.mint),
                rw(pool_v1_vault_token_account_address(&d.pool, &master).0),
                ro(pool_v1_vault_authority_address(&d.pool, &master).0),
                ro(d.token_program),
            ]);
        }
        if fee > 0 {
            accounts.push(rw(Pubkey::new_from_array(payout)));
        }
    }
    accounts.push(ro(verifier_checkpoint));
    // The Instructions sysvar is the last account: the Pool reads the ASC8 carrier (the instruction just
    // before this one) from it and checks its ciphertext digest against the proved statement.
    accounts.push(ro(solana_program::sysvar::instructions::ID));
    // Pool requires every supplied account to be unique.
    for i in 0..accounts.len() {
        if accounts[..i].iter().any(|a| a.pubkey == accounts[i].pubkey) {
            return Err(Error::InvalidBinding);
        }
    }
    let body =
        encode_pool_v1_pair_forest_terminal_request_v1(request).map_err(|_| Error::Failed)?;
    Ok(Instruction {
        program_id: d.pool,
        accounts,
        data: encode_pair_forest_terminal_instruction_data_v1(&body, hints),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    fn fixture(withdrawal: bool) -> (Deployment, PoolV1PairForestTerminalRequestV1) {
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let pool = pool_v1_pair_forest_master_address(&d.pool, &d.mint)
            .0
            .to_bytes();
        let public = if withdrawal {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool,
                deployment_domain: [7; 32],
                anchor_sequence: 1,
                anchor_root: [M31(8); 8],
                nullifier: [M31(9); 8],
                asset_id: M31(77),
                amount: 100,
                destination_token_account: [10; 32],
                change_commitment: [M31(11); 8],
            })
        } else {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool,
                deployment_domain: [7; 32],
                anchor_sequence: 1,
                anchor_root: [M31(8); 8],
                nullifier: [M31(9); 8],
                asset_id: M31(77),
                recipient_commitment: [M31(12); 8],
                change_commitment: [M31(11); 8],
            })
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [13; 32],
            verifier_release: [14; 32],
            pool_program: d.pool.to_bytes(),
            public,
        };
        (d, request)
    }
    #[test]
    fn b1_b2_exact_request_hints_account_layout() {
        for withdrawal in [false, true] {
            for fee in [0, 37] {
                let (d, mut r) = fixture(withdrawal);
                match &mut r.public {
                    PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => {
                        p.fee_amount = fee;
                        p.fee_payout_token_account = if fee == 0 { [0; 32] } else { [18; 32] };
                    }
                    PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                        p.fee_amount = fee;
                        p.fee_payout_token_account = if fee == 0 { [0; 32] } else { [18; 32] };
                    }
                }
                for index in [0, 1, 255, 256] {
                    let ix = build_terminal(
                        &r,
                        index,
                        [15; 32],
                        &d,
                        Pubkey::new_from_array([16; 32]),
                        Pubkey::new_from_array([17; 32]),
                    )
                    .unwrap();
                    let (body, hints) = split_pair_forest_terminal_bump_hints_v1(&ix.data).unwrap();
                    assert_eq!(
                        decode_pool_v1_pair_forest_terminal_request_v1(body).unwrap(),
                        r
                    );
                    let rollover = root_history_location(index).page_number
                        != root_history_location(index + 1).page_number;
                    assert_eq!(ix.accounts[3].is_writable, !rollover);
                    if rollover {
                        assert!(ix.accounts[4].is_writable);
                    }
                    let cursor = if rollover { 5 } else { 4 };
                    assert_eq!(
                        ix.accounts.len(),
                        cursor
                            + 8
                            + if withdrawal {
                                5
                            } else if fee > 0 {
                                4
                            } else {
                                0
                            }
                            + usize::from(fee > 0)
                            + 1
                    );
                    // The Instructions sysvar is last, read-only; the verifier checkpoint is just before it.
                    let last = ix.accounts.last().unwrap();
                    assert_eq!(last.pubkey, solana_program::sysvar::instructions::ID);
                    assert!(!last.is_writable && !last.is_signer);
                    assert_eq!(ix.accounts[ix.accounts.len() - 2].pubkey.to_bytes(), [17; 32]);
                    if fee > 0 {
                        let payout = &ix.accounts[ix.accounts.len() - 3];
                        assert_eq!(payout.pubkey.to_bytes(), [18; 32]);
                        assert!(payout.is_writable && !payout.is_signer);
                        let start = cursor + 7;
                        assert_eq!(ix.accounts[start].pubkey, d.mint);
                        assert_eq!(
                            ix.accounts[start + 1].pubkey,
                            pool_v1_vault_token_account_address(&d.pool, &ix.accounts[0].pubkey).0
                        );
                        assert!(ix.accounts[start + 1].is_writable);
                        assert_eq!(
                            ix.accounts[start + if withdrawal { 4 } else { 3 }].pubkey,
                            d.token_program
                        );
                    }
                    assert_eq!(ix.accounts[cursor + 6].pubkey.to_bytes(), [15; 32]);
                    assert!(!ix.accounts[cursor + 6].is_writable);
                    assert!(ix.accounts[cursor + 1].is_signer);
                    assert_eq!(
                        hints,
                        pool_v1_pair_forest_terminal_bump_hints_v1(
                            &d.pool,
                            &ix.accounts[0].pubkey,
                            &ix.accounts[2].pubkey,
                            index,
                            withdrawal || fee > 0
                        )
                    );
                }
            }
        }
    }
    #[test]
    fn fee_payout_aliases_rejected_by_builder() {
        for withdrawal in [false, true] {
            let (d, request) = fixture(withdrawal);
            let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
            let vault = pool_v1_vault_token_account_address(&d.pool, &master).0;
            for payout in [vault.to_bytes(), [10; 32]] {
                if !withdrawal && payout == [10; 32] {
                    continue;
                }
                let mut r = request;
                match &mut r.public {
                    PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => {
                        p.fee_amount = 37;
                        p.fee_payout_token_account = payout;
                    }
                    PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                        p.fee_amount = 37;
                        p.fee_payout_token_account = payout;
                    }
                }
                assert_eq!(
                    build_terminal(
                        &r,
                        0,
                        [15; 32],
                        &d,
                        Pubkey::new_from_array([16; 32]),
                        Pubkey::new_from_array([17; 32])
                    ),
                    Err(Error::InvalidBinding)
                );
            }
        }
    }
    #[test]
    fn b1_registry_roles_are_canonical_account_pdas() {
        let (d, r) = fixture(false);
        let ix = build_terminal(
            &r,
            0,
            [15; 32],
            &d,
            Pubkey::new_from_array([16; 32]),
            Pubkey::new_from_array([17; 32]),
        )
        .unwrap();
        let master = ix.accounts[0].pubkey;
        assert_eq!(
            ix.accounts[7].pubkey,
            aspis_registry::pool_v1_verifier_registry_v2_address(&d.registry_program, &master).0
        );
        assert_eq!(
            ix.accounts[8].pubkey,
            aspis_registry::pool_v1_verifier_entry_v2_address(
                &d.registry_program,
                &master,
                &r.verifier_profile,
                &r.verifier_release
            )
            .0
        );
        assert_ne!(ix.accounts[7].pubkey, d.registry_program);
    }
    #[test]
    fn p2_changed_pool_fails_binding() {
        let (d, mut r) = fixture(true);
        r.pool_program = [99; 32];
        assert_eq!(
            build_terminal(
                &r,
                0,
                [15; 32],
                &d,
                Pubkey::new_from_array([16; 32]),
                Pubkey::new_from_array([17; 32])
            ),
            Err(Error::InvalidBinding)
        );
    }
    #[test]
    fn b1_full_tree_rejected_before_bump_arithmetic() {
        let (d, r) = fixture(true);
        assert!(build_terminal(
            &r,
            u64::MAX,
            [15; 32],
            &d,
            Pubkey::new_from_array([16; 32]),
            Pubkey::new_from_array([17; 32])
        )
        .is_err());
    }
}

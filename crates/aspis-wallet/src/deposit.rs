//! Status: target not yet established. K5' public opening and v2 symmetric self-deposit delivery (136 B).
use crate::{
    delivery::Delivery,
    envelope::NoteContextV1,
    notes::{positive_value, seal_change_note},
    terminal::Deployment,
    Error,
};
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::{decode_digest_canonical, encode_digest_canonical, pool_v1::*};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};

/// Caller authenticates the live lane index and genesis-page existence. Binding
/// to the confirmed index also binds the recipient's encrypted note context.
#[allow(clippy::too_many_arguments)]
pub fn deposit_instruction(
    d: &Deployment,
    domain: [u8; 32],
    payer: Pubkey,
    token_owner: Pubkey,
    source: Pubkey,
    next_pair_index: u64,
    genesis_page: bool,
    note: Delivery<'_>,
) -> Result<Instruction, Error> {
    positive_value(note.opening.value())?;
    if next_pair_index >= POOL_V1_PAIR_CAPACITY || (genesis_page && next_pair_index != 0) {
        return Err(Error::InvalidBinding);
    }
    let owner_key =
        decode_digest_canonical(note.opening.owner_key()).map_err(|_| Error::InvalidBinding)?;
    let salt = decode_digest_canonical(note.opening.salt()).map_err(|_| Error::InvalidBinding)?;
    let asset = M31(note.opening.asset_id());
    if asset.0 >= aspis_core::field::P {
        return Err(Error::InvalidAsset);
    }
    let cm = pool_v1_note_commitment(&owner_key, note.opening.value(), asset, &salt);
    if !crate::notes::accepted_commitment(&cm) {
        return Err(Error::InvalidCommitment);
    }
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    let lane_id = pool_v1_pair_forest_deposit_lane_v1(&cm).map_err(|_| Error::InvalidBinding)?;
    let lane = pool_v1_pair_forest_lane_address(&d.pool, &master, lane_id)
        .map_err(|_| Error::InvalidBinding)?
        .0;
    let context = NoteContextV1::new(
        master.to_bytes(),
        domain,
        next_pair_index * 2,
        encode_digest_canonical(&cm),
    )
    .map_err(|_| Error::InvalidBinding)?;
    let payload = seal_change_note(note.change_key, &context, note.opening)?;
    let current = root_history_location(next_pair_index);
    let next = root_history_location(next_pair_index + 1);
    let mut accounts = vec![
        AccountMeta::new_readonly(master, false),
        AccountMeta::new(lane, false),
        if current.page_number == next.page_number {
            AccountMeta::new(
                pool_v1_root_page_address(&d.pool, &lane, current.page_number).0,
                false,
            )
        } else {
            AccountMeta::new_readonly(
                pool_v1_root_page_address(&d.pool, &lane, current.page_number).0,
                false,
            )
        },
    ];
    if current.page_number != next.page_number {
        accounts.push(AccountMeta::new(
            pool_v1_root_page_address(&d.pool, &lane, next.page_number).0,
            false,
        ));
    }
    if crate::native::is_native_sol_deployment(d) {
        accounts.extend([
            AccountMeta::new(source, true),
            AccountMeta::new(pool_v1_native_vault_address(&d.pool, &master).0, false),
            AccountMeta::new_readonly(Pubkey::default(), false),
        ]);
    } else {
        accounts.extend([
            AccountMeta::new_readonly(d.mint, false),
            AccountMeta::new(source, false),
            AccountMeta::new_readonly(token_owner, true),
            AccountMeta::new(
                pool_v1_vault_token_account_address(&d.pool, &master).0,
                false,
            ),
            AccountMeta::new_readonly(d.token_program, false),
        ]);
        if genesis_page || current.page_number != next.page_number {
            accounts.extend([
                AccountMeta::new(payer, true),
                AccountMeta::new_readonly(Pubkey::default(), false),
            ]);
        }
    }
    for i in 0..accounts.len() {
        if accounts[..i].iter().any(|a| a.pubkey == accounts[i].pubkey) {
            return Err(Error::InvalidBinding);
        }
    }
    let data = encode_pair_forest_deposit_instruction_v1(&DepositRequestV1 {
        owner_key,
        amount: note.opening.value(),
        salt,
        encrypted_note_payload: &payload,
    })
    .map_err(|_| Error::InvalidBinding)?;
    Ok(Instruction {
        program_id: d.pool,
        accounts,
        data,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        envelope::ScanResultV1,
        notes::{generate_note, scan_note_any, NoteScanKeys},
        ChangeNoteKey, CHANGE_ENVELOPE_BYTES,
    };
    #[test]
    fn k5_prime_k6_deposit_public_opening_and_encrypted_payload() {
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let n = generate_note(100, 77).unwrap();
        let ck = ChangeNoteKey::from_bytes([17; 32]);
        for (index, genesis, expected) in [(0, true, 10), (1, false, 8), (255, false, 11)] {
            let ix = deposit_instruction(
                &d,
                [7; 32],
                Pubkey::new_from_array([8; 32]),
                Pubkey::new_from_array([9; 32]),
                Pubkey::new_from_array([10; 32]),
                index,
                genesis,
                Delivery {
                    opening: n.opening(),
                    change_key: &ck,
                },
            )
            .unwrap();
            assert_eq!(&ix.data[..4], b"AS8D");
            assert_eq!(ix.accounts.len(), expected);
            assert_eq!(ix.accounts[2].is_writable, index != 255);
            let decoded = decode_pair_forest_deposit_instruction_v1(&ix.data).unwrap();
            assert_eq!(decoded.encrypted_note_payload.len(), CHANGE_ENVELOPE_BYTES);
            assert_eq!(
                encode_digest_canonical(&decoded.owner_key),
                *n.opening().owner_key()
            );
            assert_eq!(encode_digest_canonical(&decoded.salt), *n.opening().salt());
            assert_eq!(decoded.amount, 100);
            let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
            let ctx = NoteContextV1::new(
                master.to_bytes(),
                [7; 32],
                index * 2,
                encode_digest_canonical(&n.commitment()),
            )
            .unwrap();
            let keys = NoteScanKeys {
                v1_viewing_secret: None,
                v2_xwing_secret: None,
                v2_change_key: Some(&ck),
            };
            assert!(matches!(
                scan_note_any(&keys, &ctx, decoded.encrypted_note_payload),
                Ok(ScanResultV1::RecoveredView(_))
            ));
        }
    }
}

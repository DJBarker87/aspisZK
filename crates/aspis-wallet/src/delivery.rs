//! Status: target not yet established. One-transaction note delivery using the
//! existing ASC8 carrier. Ciphertext metadata does not change the spend relation.
use crate::{
    ciphertext_carrier::*,
    envelope::{NoteContextV1, NoteOpeningV1, ViewingPublicKeyV1},
    notes::seal_note,
    spend::ProofArtifact,
    terminal::{terminal_instruction, Deployment},
    Error,
};
use aspis_statement::{encode_digest_canonical, pool_v1::*, poseidon2::Digest};
use solana_program::{instruction::Instruction, pubkey::Pubkey};

pub struct Delivery<'a> {
    pub opening: &'a NoteOpeningV1,
    pub viewing_key: &'a ViewingPublicKeyV1,
}

/// Exact ordered pair [ASC8, ASQ8]. `ordinal` is the number of instructions
/// preceding this pair (for example compute-budget instructions). No stage-1
/// transaction is constructed. Upload/submission is handled by submission.rs.
#[allow(clippy::too_many_arguments)]
pub fn terminal_with_delivery(
    artifact: &ProofArtifact,
    deployment: &Deployment,
    payer: Pubkey,
    verifier_checkpoint: Pubkey,
    recipient: Option<Delivery<'_>>,
    change: Delivery<'_>,
    ordinal: u16,
) -> Result<[Instruction; 2], Error> {
    let terminal = terminal_instruction(artifact, deployment, payer, verifier_checkpoint)?;
    let (recipient_payload, change_payload) = encrypt_outputs(
        artifact.request(),
        artifact.next_pair_index(),
        recipient,
        change,
    )?;
    let next = ordinal.checked_add(1).ok_or(Error::InvalidBinding)?;
    let carrier = TxV1CiphertextCarrierV2::from_terminal_v2(
        artifact.request(),
        artifact.used_key(),
        ordinal,
        next,
        recipient_payload,
        change_payload,
    )
    .map_err(|_| Error::InvalidBinding)?;
    let instruction = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, payer)
        .map_err(|_| Error::InvalidBinding)?;
    Ok([instruction, terminal])
}

fn encrypt_outputs(
    request: &PoolV1PairForestTerminalRequestV1,
    pair_index: u64,
    recipient: Option<Delivery<'_>>,
    change: Delivery<'_>,
) -> Result<(Option<[u8; 144]>, [u8; 144]), Error> {
    let (pool, domain, recipient_cm, change_cm) = match request.public {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => (
            p.pool,
            p.deployment_domain,
            Some(p.recipient_commitment),
            p.change_commitment,
        ),
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
            (p.pool, p.deployment_domain, None, p.change_commitment)
        }
    };
    if pair_index >= POOL_V1_PAIR_CAPACITY || recipient.is_some() != recipient_cm.is_some() {
        return Err(Error::InvalidBinding);
    }
    let first_index = pair_index.checked_mul(2).ok_or(Error::InvalidBinding)?;
    let recipient_payload = match (recipient, recipient_cm) {
        (Some(note), Some(cm)) => Some(encrypt_at(note, pool, domain, first_index, cm)?),
        (None, None) => None,
        _ => return Err(Error::InvalidBinding),
    };
    let change_index = first_index + u64::from(recipient_cm.is_some());
    let change_payload = encrypt_at(change, pool, domain, change_index, change_cm)?;
    Ok((recipient_payload, change_payload))
}
fn encrypt_at(
    note: Delivery<'_>,
    pool: [u8; 32],
    domain: [u8; 32],
    index: u64,
    cm: Digest,
) -> Result<[u8; 144], Error> {
    let context = NoteContextV1::new(pool, domain, index, encode_digest_canonical(&cm))
        .map_err(|_| Error::InvalidBinding)?;
    seal_note(note.viewing_key, &context, note.opening)?
        .try_into()
        .map_err(|_| Error::Failed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        envelope::{scan_note_v1, ScanResultV1, ViewingSecretKeyV1},
        notes::generate_note,
    };
    use aspis_core::field::M31;
    #[test]
    fn wallet5_zero_change_delivery() {
        let note = crate::notes::generate_change(0, 77).unwrap();
        let sk = ViewingSecretKeyV1::from_bytes([15; 32]).unwrap();
        let pk = sk.public_key().unwrap();
        let payload = encrypt_at(Delivery { opening: note.opening(), viewing_key: &pk }, [4;32], [5;32], 40, note.commitment()).unwrap();
        let context = NoteContextV1::new([4;32], [5;32], 40, encode_digest_canonical(&note.commitment())).unwrap();
        match scan_note_v1(&sk, &context, &payload).unwrap() {
            ScanResultV1::RecoveredView(opening) => {
                assert_eq!(opening.value(), 0);
                assert!(crate::envelope::note_matches_spending_key_v1(&opening, &encode_digest_canonical(note.nullifier_key())).unwrap());
            }
            _ => panic!("zero change lost"),
        }
        assert!(crate::notes::generate_note(0, 77).is_err());
        assert!(crate::notes::generate_recipient([M31(1);8], 0, 77).is_err());
        assert!(crate::notes::generate_change(aspis_statement::VALUE_LIMIT, 77).is_err());
    }
    #[test]
    fn k6_delivery_binds_note_commitment_and_pair_slot() {
        let note = generate_note(100, 77).unwrap();
        let key = ViewingSecretKeyV1::from_bytes([13; 32]).unwrap();
        let public = key.public_key().unwrap();
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: [M31(6); 8],
                nullifier: [M31(7); 8],
                asset_id: M31(77),
                amount: 100,
                destination_token_account: [8; 32],
                change_commitment: note.commitment(),
            }),
        };
        let (recipient, payload) = encrypt_outputs(
            &request,
            20,
            None,
            Delivery {
                opening: note.opening(),
                viewing_key: &public,
            },
        )
        .unwrap();
        assert!(recipient.is_none());
        let context = NoteContextV1::new(
            [4; 32],
            [5; 32],
            40,
            encode_digest_canonical(&note.commitment()),
        )
        .unwrap();
        assert!(matches!(
            scan_note_v1(&key, &context, &payload),
            Ok(ScanResultV1::RecoveredView(_))
        ));
        let other = generate_note(101, 77).unwrap();
        assert!(encrypt_outputs(
            &request,
            20,
            None,
            Delivery {
                opening: other.opening(),
                viewing_key: &public
            }
        )
        .is_err());
    }
    #[test]
    fn k6_transfer_encrypts_two_distinct_slots() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let sk = ViewingSecretKeyV1::from_bytes([14; 32]).unwrap();
        let pk = sk.public_key().unwrap();
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(
                PoolV1PrivateTransferPublicV1 {
                    pool: [4; 32],
                    deployment_domain: [5; 32],
                    anchor_sequence: 0,
                    anchor_root: [M31(6); 8],
                    nullifier: [M31(7); 8],
                    asset_id: M31(77),
                    recipient_commitment: recipient.commitment(),
                    change_commitment: change.commitment(),
                },
            ),
        };
        let (first, second) = encrypt_outputs(
            &request,
            20,
            Some(Delivery {
                opening: recipient.opening(),
                viewing_key: &pk,
            }),
            Delivery {
                opening: change.opening(),
                viewing_key: &pk,
            },
        )
        .unwrap();
        for (payload, index, note) in [(first.unwrap(), 40, &recipient), (second, 41, &change)] {
            let context = NoteContextV1::new(
                [4; 32],
                [5; 32],
                index,
                encode_digest_canonical(&note.commitment()),
            )
            .unwrap();
            assert!(matches!(
                scan_note_v1(&sk, &context, &payload),
                Ok(ScanResultV1::RecoveredView(_))
            ));
        }
    }
}

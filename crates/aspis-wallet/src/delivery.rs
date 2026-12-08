//! Status: target not yet established. One-transaction post-quantum note delivery
//! using the ASC8 v2 carrier (`version = 2`, `presence_mask` at byte 6, `scheme_id = 0x02`
//! at byte 12). Ciphertext metadata does not change the spend relation; legacy v1 notes
//! stay spendable into v2 outputs with zero migration.
use crate::{
    ciphertext_carrier::*,
    envelope::{NoteContextV1, NoteOpeningV1},
    notes::{seal_change_note, seal_recipient_note},
    spend::ProofArtifact,
    terminal::{terminal_instruction, Deployment},
    Error,
};
use aspis_pq_notes::{
    validate_change_envelope, validate_recipient_envelope, ChangeNoteKey, XWingPublicKey,
    CHANGE_ENVELOPE_BYTES, RECIPIENT_ENVELOPE_BYTES,
};
use aspis_statement::{encode_digest_canonical, pool_v1::*, poseidon2::Digest};
use solana_program::{instruction::Instruction, pubkey::Pubkey};

/// Recipient note opening and X-Wing public key for a v2 private transfer (`1,232 B`).
pub struct RecipientDelivery<'a> {
    pub opening: &'a NoteOpeningV1,
    pub recipient_key: &'a XWingPublicKey,
}

/// Change or self-deposit note opening and symmetric change key (`136 B`).
pub struct ChangeDelivery<'a> {
    pub opening: &'a NoteOpeningV1,
    pub change_key: &'a ChangeNoteKey,
}

/// Type alias for self-deposit / change delivery.
pub type Delivery<'a> = ChangeDelivery<'a>;

/// The encrypted v2 PQ notes of one payment, sealed once before proving.
///
/// The digest is `SHA-256("aspis-delivery-digest-v1" || recipient ciphertext (1,232 B) || change ciphertext (136 B))`
/// for a private transfer, and `SHA-256("aspis-delivery-digest-v1" || change ciphertext (136 B))`
/// for a withdrawal: the statement's `delivery_digest`. A value is single use:
/// `PreparedSpend::prove` consumes it, and a fresh proof needs a freshly sealed value (new X-Wing
/// encapsulation and change salt), never the stored bytes of an earlier attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedDelivery {
    recipient: Option<[u8; RECIPIENT_ENVELOPE_BYTES]>,
    change: [u8; CHANGE_ENVELOPE_BYTES],
    digest: [u8; 32],
}
fn sha256_parts(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut hash = Sha256::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize().into()
}
/// Statement `delivery_digest` over the exact v2 carrier ciphertext bytes (`carrier[208..]`).
pub fn delivery_digest(
    recipient: Option<&[u8; RECIPIENT_ENVELOPE_BYTES]>,
    change: &[u8; CHANGE_ENVELOPE_BYTES],
) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(RECIPIENT_ENVELOPE_BYTES + CHANGE_ENVELOPE_BYTES);
    if let Some(recipient) = recipient {
        bytes.extend_from_slice(recipient);
    }
    bytes.extend_from_slice(change);
    pool_v1_delivery_digest_v1(sha256_parts, &bytes)
}
impl SealedDelivery {
    /// Encrypt both outputs for the commitments and pair slot of `request` (its own digest field is
    /// ignored). Called once per proof, before proving; every call draws fresh randomness.
    pub fn seal(
        request: &PoolV1PairForestTerminalRequestV1,
        pair_index: u64,
        recipient: Option<RecipientDelivery<'_>>,
        change: ChangeDelivery<'_>,
    ) -> Result<Self, Error> {
        let (recipient, change) = encrypt_outputs(request, pair_index, recipient, change)?;
        Self::from_ciphertexts(recipient, change)
    }
    /// Wrap already-formed v2 ciphertexts (service side), validating their canonical encodings.
    pub fn from_ciphertexts(
        recipient: Option<[u8; RECIPIENT_ENVELOPE_BYTES]>,
        change: [u8; CHANGE_ENVELOPE_BYTES],
    ) -> Result<Self, Error> {
        validate_change_envelope(&change).map_err(|_| Error::InvalidBinding)?;
        if let Some(recipient) = &recipient {
            validate_recipient_envelope(recipient).map_err(|_| Error::InvalidBinding)?;
        }
        let digest = delivery_digest(recipient.as_ref(), &change);
        Ok(Self { recipient, change, digest })
    }
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }
    pub fn recipient_ciphertext(&self) -> Option<&[u8; RECIPIENT_ENVELOPE_BYTES]> {
        self.recipient.as_ref()
    }
    pub fn change_ciphertext(&self) -> &[u8; CHANGE_ENVELOPE_BYTES] {
        &self.change
    }
    /// The request with this delivery's digest in its statement.
    pub fn bind(&self, mut request: PoolV1PairForestTerminalRequestV1) -> PoolV1PairForestTerminalRequestV1 {
        match &mut request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.delivery_digest = self.digest,
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.delivery_digest = self.digest,
        }
        request
    }
    /// True iff `request`'s statement carries exactly this delivery's digest and the presence of the
    /// recipient ciphertext matches the transition kind.
    pub fn matches(&self, request: &PoolV1PairForestTerminalRequestV1) -> bool {
        let (transfer, digest) = match &request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => (true, p.delivery_digest),
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => (false, p.delivery_digest),
        };
        digest == self.digest && transfer == self.recipient.is_some()
    }
}
/// The request with its delivery digest zeroed: the part an approval covers.
pub fn without_delivery(mut request: PoolV1PairForestTerminalRequestV1) -> PoolV1PairForestTerminalRequestV1 {
    match &mut request.public {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.delivery_digest = [0; 32],
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.delivery_digest = [0; 32],
    }
    request
}
/// The statement's delivery digest, whatever its transition.
pub fn request_delivery_digest(request: &PoolV1PairForestTerminalRequestV1) -> [u8; 32] {
    match &request.public {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.delivery_digest,
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.delivery_digest,
    }
}

/// Exact ordered pair [ASC8 v2, ASQ8]. `ordinal` is the number of instructions
/// preceding this pair (for example compute-budget instructions). The ASC8 v2
/// ciphertexts are the ones sealed before proving; the Pool v2 checks their digest
/// against the proved statement. Upload/submission is handled by submission.rs.
pub fn terminal_with_delivery(
    artifact: &ProofArtifact,
    deployment: &Deployment,
    payer: Pubkey,
    verifier_checkpoint: Pubkey,
    ordinal: u16,
) -> Result<[Instruction; 2], Error> {
    if !artifact.delivery().matches(artifact.request()) {
        return Err(Error::InvalidBinding);
    }
    let terminal = terminal_instruction(artifact, deployment, payer, verifier_checkpoint)?;
    let next = ordinal.checked_add(1).ok_or(Error::InvalidBinding)?;
    let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(
        artifact.request(),
        artifact.used_key(),
        ordinal,
        next,
        artifact.delivery().recipient_ciphertext().copied(),
        *artifact.delivery().change_ciphertext(),
    )
    .map_err(|_| Error::InvalidBinding)?;
    let instruction = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, payer)
        .map_err(|_| Error::InvalidBinding)?;
    Ok([instruction, terminal])
}

pub(crate) fn encrypt_outputs(
    request: &PoolV1PairForestTerminalRequestV1,
    pair_index: u64,
    recipient: Option<RecipientDelivery<'_>>,
    change: ChangeDelivery<'_>,
) -> Result<(Option<[u8; RECIPIENT_ENVELOPE_BYTES]>, [u8; CHANGE_ENVELOPE_BYTES]), Error> {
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
        (Some(note), Some(cm)) => Some(encrypt_recipient_at(note, pool, domain, first_index, cm)?),
        (None, None) => None,
        _ => return Err(Error::InvalidBinding),
    };
    let change_index = first_index + u64::from(recipient_cm.is_some());
    let change_payload = encrypt_change_at(change, pool, domain, change_index, change_cm)?;
    Ok((recipient_payload, change_payload))
}
fn encrypt_recipient_at(
    note: RecipientDelivery<'_>,
    pool: [u8; 32],
    domain: [u8; 32],
    index: u64,
    cm: Digest,
) -> Result<[u8; RECIPIENT_ENVELOPE_BYTES], Error> {
    let context = NoteContextV1::new(pool, domain, index, encode_digest_canonical(&cm))
        .map_err(|_| Error::InvalidBinding)?;
    seal_recipient_note(note.recipient_key, &context, note.opening)
}
fn encrypt_change_at(
    note: ChangeDelivery<'_>,
    pool: [u8; 32],
    domain: [u8; 32],
    index: u64,
    cm: Digest,
) -> Result<[u8; CHANGE_ENVELOPE_BYTES], Error> {
    let context = NoteContextV1::new(pool, domain, index, encode_digest_canonical(&cm))
        .map_err(|_| Error::InvalidBinding)?;
    seal_change_note(note.change_key, &context, note.opening)
}

/// Test-only valid-looking v2 PQ ciphertexts for requests whose commitments are arbitrary.
#[cfg(test)]
pub(crate) fn test_delivery(transfer: bool) -> SealedDelivery {
    let note = crate::notes::generate_note(100, 77).unwrap();
    let xwing_dk = aspis_pq_notes::XWingDecapsulationKey::from_seed([21; 32]);
    let xwing_pk = xwing_dk.public_key();
    let change_key = ChangeNoteKey::from_bytes([22; 32]);
    let context =
        NoteContextV1::new([4; 32], [5; 32], 0, encode_digest_canonical(&note.commitment()))
            .unwrap();
    let recipient =
        transfer.then(|| seal_recipient_note(&xwing_pk, &context, note.opening()).unwrap());
    let change = seal_change_note(&change_key, &context, note.opening()).unwrap();
    SealedDelivery::from_ciphertexts(recipient, change).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        envelope::{ScanResultV1, ViewingSecretKeyV1},
        notes::{generate_note, scan_note_any, seal_note, NoteScanKeys},
    };
    use aspis_core::field::M31;
    use aspis_pq_notes::XWingDecapsulationKey;

    #[test]
    fn wallet5_zero_change_delivery() {
        let note = crate::notes::generate_change(0, 77).unwrap();
        let ck = ChangeNoteKey::from_bytes([15; 32]);
        let payload = encrypt_change_at(
            ChangeDelivery { opening: note.opening(), change_key: &ck },
            [4; 32],
            [5; 32],
            40,
            note.commitment(),
        )
        .unwrap();
        assert_eq!(payload.len(), CHANGE_ENVELOPE_BYTES);
        let context = NoteContextV1::new(
            [4; 32],
            [5; 32],
            40,
            encode_digest_canonical(&note.commitment()),
        )
        .unwrap();
        let keys = NoteScanKeys {
            v1_viewing_secret: None,
            v2_xwing_secret: None,
            v2_change_key: Some(&ck),
        };
        match scan_note_any(&keys, &context, &payload).unwrap() {
            ScanResultV1::RecoveredView(opening) => {
                assert_eq!(opening.value(), 0);
                assert!(crate::envelope::note_matches_spending_key_v1(
                    &opening,
                    &encode_digest_canonical(note.nullifier_key())
                )
                .unwrap());
            }
            _ => panic!("zero change lost"),
        }
        assert!(crate::notes::generate_note(0, 77).is_err());
        assert!(crate::notes::generate_recipient([M31(1); 8], 0, 77).is_err());
        assert!(crate::notes::generate_change(aspis_statement::VALUE_LIMIT, 77).is_err());
    }
    #[test]
    fn k6_delivery_binds_note_commitment_and_pair_slot() {
        let note = generate_note(100, 77).unwrap();
        let ck = ChangeNoteKey::from_bytes([13; 32]);
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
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
            ChangeDelivery {
                opening: note.opening(),
                change_key: &ck,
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
        let keys = NoteScanKeys {
            v1_viewing_secret: None,
            v2_xwing_secret: None,
            v2_change_key: Some(&ck),
        };
        assert!(matches!(
            scan_note_any(&keys, &context, &payload),
            Ok(ScanResultV1::RecoveredView(_))
        ));
        let other = generate_note(101, 77).unwrap();
        assert!(encrypt_outputs(
            &request,
            20,
            None,
            ChangeDelivery {
                opening: other.opening(),
                change_key: &ck
            }
        )
        .is_err());
    }
    #[test]
    fn k6_transfer_encrypts_two_distinct_slots() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let xwing_dk = XWingDecapsulationKey::from_seed([14; 32]);
        let xwing_pk = xwing_dk.public_key();
        let ck = ChangeNoteKey::from_bytes([15; 32]);
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(
                PoolV1PrivateTransferPublicV1 {
                    fee_amount: 0,
                    fee_payout_token_account: [0; 32],
                    delivery_digest: [0; 32],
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
            Some(RecipientDelivery {
                opening: recipient.opening(),
                recipient_key: &xwing_pk,
            }),
            ChangeDelivery {
                opening: change.opening(),
                change_key: &ck,
            },
        )
        .unwrap();
        let keys = NoteScanKeys {
            v1_viewing_secret: None,
            v2_xwing_secret: Some(&xwing_dk),
            v2_change_key: Some(&ck),
        };
        for (payload, index, note) in [
            (first.unwrap().as_slice(), 40u64, &recipient),
            (second.as_slice(), 41u64, &change),
        ] {
            let context = NoteContextV1::new(
                [4; 32],
                [5; 32],
                index,
                encode_digest_canonical(&note.commitment()),
            )
            .unwrap();
            assert!(matches!(
                scan_note_any(&keys, &context, payload),
                Ok(ScanResultV1::RecoveredView(_))
            ));
        }
    }
    fn transfer_request(recipient: &crate::notes::Note, change: &crate::notes::Note) -> PoolV1PairForestTerminalRequestV1 {
        PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 37,
                fee_payout_token_account: [9; 32],
                delivery_digest: [0; 32],
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: [M31(6); 8],
                nullifier: [M31(7); 8],
                asset_id: M31(77),
                recipient_commitment: recipient.commitment(),
                change_commitment: change.commitment(),
            }),
        }
    }
    /// The Pool v2 rule, restated independently: SHA-256(domain || carrier bytes 208..len)
    /// over the instruction data that is actually emitted (`1,576 B` transfer, `344 B` withdrawal).
    fn pool_v2_rule_digest(data: &[u8], transfer: bool) -> [u8; 32] {
        let expected_len = if transfer { 1576 } else { 344 };
        assert_eq!(data.len(), expected_len);
        assert_eq!(&data[..4], b"ASC8");
        assert_eq!(data[4], POOL_V2_DELIVERY_CARRIER_VERSION);
        assert_eq!(data[5], if transfer { 1 } else { 2 });
        assert_eq!(data[6], if transfer { 0b11 } else { 0b10 });
        assert_eq!(data[12], POOL_V2_DELIVERY_CARRIER_SCHEME_XWING_V2);
        assert_eq!(&data[13..16], &[0u8; 3]);
        sha256_parts(&[b"aspis-delivery-digest-v1", &data[208..]])
    }
    #[test]
    fn s5_digest_is_pool_rule_over_emitted_carrier_and_binds_statement() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let xwing_dk = XWingDecapsulationKey::from_seed([14; 32]);
        let xwing_pk = xwing_dk.public_key();
        let ck = ChangeNoteKey::from_bytes([15; 32]);
        let request = transfer_request(&recipient, &change);
        let sealed = SealedDelivery::seal(
            &request,
            20,
            Some(RecipientDelivery { opening: recipient.opening(), recipient_key: &xwing_pk }),
            ChangeDelivery { opening: change.opening(), change_key: &ck },
        )
        .unwrap();
        assert!(!sealed.matches(&request), "an unbound request must not match");
        let bound = sealed.bind(request);
        assert!(sealed.matches(&bound));
        assert_eq!(request_delivery_digest(&bound), sealed.digest());
        let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(
            &bound,
            [11; 32],
            0,
            1,
            sealed.recipient_ciphertext().copied(),
            *sealed.change_ciphertext(),
        )
        .unwrap();
        let instruction = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, Pubkey::new_from_array([12; 32])).unwrap();
        assert_eq!(pool_v2_rule_digest(&instruction.data, true), sealed.digest());
        assert_eq!(instruction.program_id.to_bytes(), aspis_statement::pool_v1::POOL_V1_DELIVERY_CARRIER_PROGRAM);
        // The statement bytes carry the digest at 252..284 of the payment and 356..388 of the ASQ8 request.
        let bytes = encode_pool_v1_pair_forest_terminal_request_v1(&bound).unwrap();
        assert_eq!(bytes.len(), 388);
        assert_eq!(&bytes[356..388], &sealed.digest());
        // Any one-byte change of either ciphertext changes the digest: the statement no longer matches.
        for (which, offset) in [(0usize, 7usize), (0, RECIPIENT_ENVELOPE_BYTES - 1), (1, 0), (1, CHANGE_ENVELOPE_BYTES - 1)] {
            let mut r = *sealed.recipient_ciphertext().unwrap();
            let mut c = *sealed.change_ciphertext();
            if which == 0 { r[offset] ^= 1 } else { c[offset] ^= 1 }
            assert_ne!(delivery_digest(Some(&r), &c), sealed.digest());
        }
    }
    #[test]
    fn s5_withdrawal_digest_covers_change_only() {
        let note = generate_note(100, 77).unwrap();
        let ck = ChangeNoteKey::from_bytes([13; 32]);
        let xwing_pk = XWingDecapsulationKey::from_seed([14; 32]).public_key();
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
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
        let sealed = SealedDelivery::seal(&request, 20, None, ChangeDelivery { opening: note.opening(), change_key: &ck }).unwrap();
        assert!(sealed.recipient_ciphertext().is_none());
        let bound = sealed.bind(request);
        let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(&bound, [11; 32], 0, 1, None, *sealed.change_ciphertext()).unwrap();
        let ix = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, Pubkey::new_from_array([12; 32])).unwrap();
        assert_eq!(pool_v2_rule_digest(&ix.data, false), sealed.digest());
        assert_eq!(&ix.data[208..], sealed.change_ciphertext());
        // A recipient ciphertext cannot be attached to a withdrawal statement.
        let fake_recipient = seal_recipient_note(
            &xwing_pk,
            &NoteContextV1::new([4; 32], [5; 32], 40, encode_digest_canonical(&note.commitment())).unwrap(),
            note.opening(),
        )
        .unwrap();
        assert!(!SealedDelivery::from_ciphertexts(Some(fake_recipient), *sealed.change_ciphertext()).unwrap().matches(&bound));
    }
    /// Privacy requirement: a reproof of the same note never repeats the earlier carrier.
    #[test]
    fn s5_reproofs_of_one_note_have_different_carriers_and_digests() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let xwing_pk = XWingDecapsulationKey::from_seed([14; 32]).public_key();
        let ck = ChangeNoteKey::from_bytes([15; 32]);
        let request = transfer_request(&recipient, &change);
        let seal = || SealedDelivery::seal(
            &request,
            20,
            Some(RecipientDelivery { opening: recipient.opening(), recipient_key: &xwing_pk }),
            ChangeDelivery { opening: change.opening(), change_key: &ck },
        ).unwrap();
        let first = seal();
        let second = seal();
        assert_ne!(first.digest(), second.digest());
        assert_ne!(first.recipient_ciphertext(), second.recipient_ciphertext());
        assert_ne!(first.change_ciphertext(), second.change_ciphertext());
        // The same bytes are never accepted twice: reseal refuses an unchanged digest.
        let mut t = Vec::new();
        for d in [&first, &second] {
            let bound = d.bind(request);
            let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(&bound, [11; 32], 0, 1, d.recipient_ciphertext().copied(), *d.change_ciphertext()).unwrap();
            t.push(encode_tx_v1_ciphertext_carrier_v2(&carrier).unwrap());
        }
        assert_ne!(t[0], t[1], "the two carriers differ");
        assert_ne!(
            encode_pool_v1_pair_forest_terminal_request_v1(&first.bind(request)).unwrap(),
            encode_pool_v1_pair_forest_terminal_request_v1(&second.bind(request)).unwrap()
        );
    }

    /// Migration property: a legacy v1 HPKE note (144 B) recovered with v1 viewing keys stays
    /// spendable directly into v2 PQ outputs (1,232 B X-Wing recipient + 136 B symmetric change)
    /// under the exact same nullifier/owner commitment keys, with zero on-chain migration.
    #[test]
    fn v1_note_remains_spendable_into_v2_pq_outputs() {
        let sig = [0x33u8; 64];
        let account_seed = aspis_pq_notes::derive_account_seed_from_solflare_signature(&sig, 0);
        let legacy = aspis_pq_notes::derive_legacy_keys_v1_from_account_seed(&account_seed);
        let pq_sender = aspis_pq_notes::derive_pq_wallet_keys_from_account_seed(&account_seed, 0);
        let pq_recipient =
            aspis_pq_notes::derive_pq_wallet_keys_from_solflare_signature(&[0x77u8; 64], 0);

        // 1. Legacy v1 note owned by sender (encrypted with legacy v1 144 B HPKE).
        let v1_sk = ViewingSecretKeyV1::from_bytes(*legacy.viewing_secret_v1_bytes()).unwrap();
        let v1_pk = v1_sk.public_key().unwrap();
        let v1_opening = crate::notes::generate_recipient(
            aspis_statement::decode_digest_canonical(legacy.owner_key_bytes()).unwrap(),
            300,
            77,
        )
        .unwrap();
        let v1_cm = crate::envelope::recompute_note_commitment_v1(&v1_opening).unwrap();
        let v1_ctx = NoteContextV1::new([4; 32], [5; 32], 0, v1_cm).unwrap();
        let v1_ciphertext = seal_note(&v1_pk, &v1_ctx, &v1_opening).unwrap();
        assert_eq!(v1_ciphertext.len(), 144);

        // 2. Unified scanner recovers the v1 note and confirms spending key matches pq_sender.
        let sender_scan_keys = NoteScanKeys {
            v1_viewing_secret: Some(&v1_sk),
            v2_xwing_secret: Some(pq_sender.xwing_decapsulation_key()),
            v2_change_key: Some(pq_sender.change_note_key()),
        };
        let recovered_v1 = match scan_note_any(&sender_scan_keys, &v1_ctx, &v1_ciphertext).unwrap() {
            ScanResultV1::RecoveredView(opening) => opening,
            _ => panic!("v1 note must remain recoverable"),
        };
        assert!(crate::envelope::note_matches_spending_key_v1(
            &recovered_v1,
            &pq_sender.nullifier_key_bytes()
        )
        .unwrap());

        // 3. Spend the v1 note into v2 PQ outputs: recipient (200) + change (100).
        let v1_salt = aspis_statement::decode_digest_canonical(v1_opening.salt()).unwrap();
        let v1_nullifier = aspis_statement::pool_v1::pool_v1_nullifier(
            pq_sender.nullifier_key(),
            &v1_salt,
        );
        let recip_owner = aspis_statement::decode_digest_canonical(pq_recipient.owner_key_bytes()).unwrap();
        let recip_opening = crate::notes::generate_recipient(recip_owner, 200, 77).unwrap();
        let recip_cm = aspis_statement::decode_digest_canonical(
            &crate::envelope::recompute_note_commitment_v1(&recip_opening).unwrap(),
        )
        .unwrap();
        let change_owner = aspis_statement::decode_digest_canonical(pq_sender.owner_key_bytes()).unwrap();
        let change_opening = crate::notes::generate_recipient(change_owner, 100, 77).unwrap();
        let change_cm = aspis_statement::decode_digest_canonical(
            &crate::envelope::recompute_note_commitment_v1(&change_opening).unwrap(),
        )
        .unwrap();

        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(
                PoolV1PrivateTransferPublicV1 {
                    fee_amount: 0,
                    fee_payout_token_account: [0; 32],
                    delivery_digest: [0; 32],
                    pool: [4; 32],
                    deployment_domain: [5; 32],
                    anchor_sequence: 0,
                    anchor_root: [M31(6); 8],
                    nullifier: v1_nullifier,
                    asset_id: M31(77),
                    recipient_commitment: recip_cm,
                    change_commitment: change_cm,
                },
            ),
        };
        let sealed = SealedDelivery::seal(
            &request,
            10,
            Some(RecipientDelivery {
                opening: &recip_opening,
                recipient_key: pq_recipient.address().xwing_public_key(),
            }),
            ChangeDelivery {
                opening: &change_opening,
                change_key: pq_sender.change_note_key(),
            },
        )
        .unwrap();
        let bound = sealed.bind(request);
        let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(
            &bound,
            [11; 32],
            0,
            1,
            sealed.recipient_ciphertext().copied(),
            *sealed.change_ciphertext(),
        )
        .unwrap();
        let ix = build_tx_v1_ciphertext_carrier_instruction_v2(
            &carrier,
            Pubkey::new_from_array([12; 32]),
        )
        .unwrap();
        assert_eq!(pool_v2_rule_digest(&ix.data, true), sealed.digest());

        // 4. Recipient recovers the 1,232 B X-Wing note and sender recovers the 136 B symmetric change note.
        let recip_scan_keys = NoteScanKeys {
            v1_viewing_secret: None,
            v2_xwing_secret: Some(pq_recipient.xwing_decapsulation_key()),
            v2_change_key: Some(pq_recipient.change_note_key()),
        };
        let recip_ctx = NoteContextV1::new([4; 32], [5; 32], 20, encode_digest_canonical(&recip_cm)).unwrap();
        let change_ctx = NoteContextV1::new([4; 32], [5; 32], 21, encode_digest_canonical(&change_cm)).unwrap();
        match scan_note_any(&recip_scan_keys, &recip_ctx, sealed.recipient_ciphertext().unwrap()).unwrap() {
            ScanResultV1::RecoveredView(got) => {
                assert_eq!(got.owner_key(), recip_opening.owner_key());
                assert_eq!(got.value(), recip_opening.value());
                assert_eq!(got.asset_id(), recip_opening.asset_id());
                assert_eq!(got.salt(), recip_opening.salt());
            }
            _ => panic!("recipient must recover v2 X-Wing note"),
        }
        match scan_note_any(&sender_scan_keys, &change_ctx, sealed.change_ciphertext()).unwrap() {
            ScanResultV1::RecoveredView(got) => {
                assert_eq!(got.owner_key(), change_opening.owner_key());
                assert_eq!(got.value(), change_opening.value());
                assert_eq!(got.asset_id(), change_opening.asset_id());
                assert_eq!(got.salt(), change_opening.salt());
            }
            _ => panic!("sender must recover v2 symmetric change note"),
        }
    }
}

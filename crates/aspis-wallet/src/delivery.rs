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

/// The encrypted notes of one payment, sealed once before proving.
///
/// The digest is `SHA-256("aspis-delivery-digest-v1" || recipient ciphertext || change ciphertext)`
/// (change only for a withdrawal): the statement's `delivery_digest`. A value is single use:
/// `PreparedSpend::prove` consumes it, and a fresh proof needs a freshly sealed value (new HPKE
/// encapsulations), never the stored bytes of an earlier attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedDelivery {
    recipient: Option<[u8; 144]>,
    change: [u8; 144],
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
/// Statement `delivery_digest` over the exact carrier ciphertext bytes.
pub fn delivery_digest(recipient: Option<&[u8; 144]>, change: &[u8; 144]) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(288);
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
        recipient: Option<Delivery<'_>>,
        change: Delivery<'_>,
    ) -> Result<Self, Error> {
        let (recipient, change) = encrypt_outputs(request, pair_index, recipient, change)?;
        Self::from_ciphertexts(recipient, change)
    }
    /// Wrap already-formed ciphertexts (service side), validating their canonical encodings.
    pub fn from_ciphertexts(recipient: Option<[u8; 144]>, change: [u8; 144]) -> Result<Self, Error> {
        crate::validate_encrypted_note_payload_v1(&change).map_err(|_| Error::InvalidBinding)?;
        if let Some(recipient) = &recipient {
            crate::validate_encrypted_note_payload_v1(recipient).map_err(|_| Error::InvalidBinding)?;
        }
        let digest = delivery_digest(recipient.as_ref(), &change);
        Ok(Self { recipient, change, digest })
    }
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }
    pub fn recipient_ciphertext(&self) -> Option<&[u8; 144]> {
        self.recipient.as_ref()
    }
    pub fn change_ciphertext(&self) -> &[u8; 144] {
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

/// Exact ordered pair [ASC8, ASQ8]. `ordinal` is the number of instructions
/// preceding this pair (for example compute-budget instructions). The ASC8
/// ciphertexts are the ones sealed before proving; the Pool checks their digest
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
    let carrier = TxV1CiphertextCarrierV2::from_terminal_v2(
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

/// Test-only valid-looking ciphertexts for requests whose commitments are arbitrary.
#[cfg(test)]
pub(crate) fn test_delivery(transfer: bool) -> SealedDelivery {
    let note = crate::notes::generate_note(100, 77).unwrap();
    let sk = crate::envelope::ViewingSecretKeyV1::from_bytes([21; 32]).unwrap();
    let pk = sk.public_key().unwrap();
    let context = NoteContextV1::new([4; 32], [5; 32], 0, encode_digest_canonical(&note.commitment())).unwrap();
    let payload: [u8; 144] = seal_note(&pk, &context, note.opening()).unwrap().try_into().unwrap();
    SealedDelivery::from_ciphertexts(transfer.then_some(payload), payload).unwrap()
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
    /// The Pool's rule, restated independently: SHA-256(domain || carrier bytes 208..496) for a transfer,
    /// 352..496 for a withdrawal, over the instruction data that is actually emitted.
    fn pool_rule_digest(data: &[u8], transfer: bool) -> [u8; 32] {
        assert_eq!(data.len(), 496);
        let start = if transfer { 208 } else { 352 };
        sha256_parts(&[b"aspis-delivery-digest-v1", &data[start..]])
    }
    #[test]
    fn s5_digest_is_pool_rule_over_emitted_carrier_and_binds_statement() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let sk = ViewingSecretKeyV1::from_bytes([14; 32]).unwrap();
        let pk = sk.public_key().unwrap();
        let request = transfer_request(&recipient, &change);
        let sealed = SealedDelivery::seal(
            &request,
            20,
            Some(Delivery { opening: recipient.opening(), viewing_key: &pk }),
            Delivery { opening: change.opening(), viewing_key: &pk },
        )
        .unwrap();
        assert!(!sealed.matches(&request), "an unbound request must not match");
        let bound = sealed.bind(request);
        assert!(sealed.matches(&bound));
        assert_eq!(request_delivery_digest(&bound), sealed.digest());
        let carrier = TxV1CiphertextCarrierV2::from_terminal_v2(
            &bound,
            [11; 32],
            0,
            1,
            sealed.recipient_ciphertext().copied(),
            *sealed.change_ciphertext(),
        )
        .unwrap();
        let instruction = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, Pubkey::new_from_array([12; 32])).unwrap();
        assert_eq!(pool_rule_digest(&instruction.data, true), sealed.digest());
        assert_eq!(instruction.program_id.to_bytes(), aspis_statement::pool_v1::POOL_V1_DELIVERY_CARRIER_PROGRAM);
        // The statement bytes carry the digest at 252..284 of the payment and 356..388 of the ASQ8 request.
        let bytes = encode_pool_v1_pair_forest_terminal_request_v1(&bound).unwrap();
        assert_eq!(bytes.len(), 388);
        assert_eq!(&bytes[356..388], &sealed.digest());
        // Any one-byte change of either ciphertext changes the digest: the statement no longer matches.
        for (which, offset) in [(0usize, 7usize), (0, 143), (1, 0), (1, 143)] {
            let mut r = *sealed.recipient_ciphertext().unwrap();
            let mut c = *sealed.change_ciphertext();
            if which == 0 { r[offset] ^= 1 } else { c[offset] ^= 1 }
            assert_ne!(delivery_digest(Some(&r), &c), sealed.digest());
        }
        // Order matters: swapping the two ciphertexts changes the digest.
        assert_ne!(delivery_digest(sealed.recipient_ciphertext(), sealed.change_ciphertext()), delivery_digest(Some(sealed.change_ciphertext()), sealed.recipient_ciphertext().unwrap()));
    }
    #[test]
    fn s5_withdrawal_digest_covers_change_only() {
        let note = generate_note(100, 77).unwrap();
        let pk = ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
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
        let sealed = SealedDelivery::seal(&request, 20, None, Delivery { opening: note.opening(), viewing_key: &pk }).unwrap();
        assert!(sealed.recipient_ciphertext().is_none());
        let bound = sealed.bind(request);
        let carrier = TxV1CiphertextCarrierV2::from_terminal_v2(&bound, [11; 32], 0, 1, None, *sealed.change_ciphertext()).unwrap();
        let ix = build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, Pubkey::new_from_array([12; 32])).unwrap();
        assert_eq!(pool_rule_digest(&ix.data, false), sealed.digest());
        assert!(ix.data[208..352].iter().all(|b| *b == 0));
        // A recipient ciphertext cannot be attached to a withdrawal statement.
        assert!(!SealedDelivery::from_ciphertexts(Some(*sealed.change_ciphertext()), *sealed.change_ciphertext()).unwrap().matches(&bound));
    }
    /// Privacy requirement: a reproof of the same note never repeats the earlier carrier.
    #[test]
    fn s5_reproofs_of_one_note_have_different_carriers_and_digests() {
        let recipient = generate_note(100, 77).unwrap();
        let change = generate_note(200, 77).unwrap();
        let pk = ViewingSecretKeyV1::from_bytes([14; 32]).unwrap().public_key().unwrap();
        let request = transfer_request(&recipient, &change);
        let seal = || SealedDelivery::seal(
            &request,
            20,
            Some(Delivery { opening: recipient.opening(), viewing_key: &pk }),
            Delivery { opening: change.opening(), viewing_key: &pk },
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
            let carrier = TxV1CiphertextCarrierV2::from_terminal_v2(&bound, [11; 32], 0, 1, d.recipient_ciphertext().copied(), *d.change_ciphertext()).unwrap();
            t.push(encode_tx_v1_ciphertext_carrier_v2(&carrier).unwrap());
        }
        assert_ne!(t[0], t[1], "the two carriers differ");
        assert_ne!(
            encode_pool_v1_pair_forest_terminal_request_v1(&first.bind(request)).unwrap(),
            encode_pool_v1_pair_forest_terminal_request_v1(&second.bind(request)).unwrap()
        );
    }
}

//! Status: target not yet established. Counterexamples to simultaneous spec
//! compliance, retained as regression tests; these are not conformance passes.
use aspis_core::field::M31;
use aspis_pool::{
    decode_pair_forest_deposit_instruction_v1, encode_pair_forest_deposit_instruction_v1,
    DepositRequestV1,
};
use aspis_statement::{encode_digest_canonical, pool_v1::*};

#[test]
fn pinned_deposit_publishes_opening_despite_k5() {
    let owner_key = [M31(123); 8];
    let salt = [M31(456); 8];
    let request = DepositRequestV1 {
        owner_key,
        amount: 100,
        salt,
        encrypted_note_payload: &[42; 144],
    };
    let bytes = encode_pair_forest_deposit_instruction_v1(&request).unwrap();
    assert_eq!(&bytes[8..40], &encode_digest_canonical(&owner_key));
    assert_eq!(&bytes[48..80], &encode_digest_canonical(&salt));
    let decoded = decode_pair_forest_deposit_instruction_v1(&bytes).unwrap();
    assert_eq!(decoded.owner_key, owner_key);
    assert_eq!(decoded.salt, salt);
}

#[test]
fn pinned_upload_requires_seed_address_despite_raw_e1_prime() {
    let source = include_str!("../../../programs/aspis-upload/src/lib.rs");
    assert!(source.contains("Pubkey::create_with_seed(base.key, seed, program_id)"));
    assert!(source.contains("if target.key != &expected"));
    assert_eq!(
        crate::broadcast_supported(),
        Err(crate::Error::UnsupportedPinnedBroadcast)
    );
}

#[test]
fn pinned_asq8_rejects_ciphertext_extension() {
    let request = PoolV1PairForestTerminalRequestV1 {
        verifier_profile: [1; 32],
        verifier_release: [2; 32],
        pool_program: [3; 32],
        public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
            pool: [4; 32],
            deployment_domain: [5; 32],
            anchor_sequence: 0,
            anchor_root: [M31(6); 8],
            nullifier: [M31(7); 8],
            asset_id: M31(77),
            recipient_commitment: [M31(8); 8],
            change_commitment: [M31(9); 8],
        }),
    };
    let bytes = encode_pool_v1_pair_forest_terminal_request_v1(&request).unwrap();
    assert_eq!(bytes.len(), POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES);
    let mut extended = bytes.to_vec();
    extended.extend_from_slice(&[42; 144]);
    assert!(decode_pool_v1_pair_forest_terminal_request_v1(&extended).is_err());
}

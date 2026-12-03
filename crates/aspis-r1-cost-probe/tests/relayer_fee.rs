#![cfg(feature = "prover")]
use aspis_core::digest::LegacyHashFn;
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{prover, transport::Variant, verifier::candidate::one_tx};
use aspis_statement::pool_v1::*;
use aspis_statement::pool_v1::pair_forest_constraint_residuals::{
    evaluate_pool_v1_pair_forest_private_transfer_constraint_residuals_v1,
    evaluate_pool_v1_pair_forest_withdrawal_constraint_residuals_v1,
};

#[test]
fn nonzero_fee_transfer_and_withdrawal_prove_verify_and_bind_fee() {
    // The existing native prover has fixed-size encoder scratch arrays. Keep
    // their worker stack bounded without relying on the test runner's 2 MiB default.
    std::thread::Builder::new().stack_size(16 * 1024 * 1024)
        .spawn(prove_both_variants).unwrap().join().unwrap();
}

fn prove_both_variants() {
    for withdrawal in [false, true] {
        let fixture = r0_fixture::prepare_with_delivery(withdrawal, 37, [0x5c; 32]);
        let hash = LegacyHashFn(HOST_HASH);
        let (pinned, _) = prover::prove_masked_fixture(fixture.public(), &fixture.compiled,
            Variant::S2, HOST_HASH, &[1;32]).unwrap();
        let proof = one_tx::pack(fixture.public(), &pinned, hash).unwrap();
        one_tx::verify(fixture.public(), &proof, hash, None).unwrap();
        for field in 0..66 {
            let mut changed = fixture.statement;
            match &mut changed {
                PoolV1PairForestTerminalStatementV1::PrivateTransfer {public,..} => {
                    if field == 0 { public.fee_amount += 1; }
                    else if field < 33 { public.fee_payout_token_account[field-1] ^= 1; }
                    else if field < 65 { public.delivery_digest[field-33] ^= 1; }
                    else { public.anchor_sequence ^= 1; }
                }
                PoolV1PairForestTerminalStatementV1::Withdrawal {public,..} => {
                    if field == 0 { public.fee_amount += 1; }
                    else if field < 33 { public.fee_payout_token_account[field-1] ^= 1; }
                    else if field < 65 { public.delivery_digest[field-33] ^= 1; }
                    else { public.anchor_sequence ^= 1; }
                }
            }
            assert!(one_tx::verify(changed.semantic_public(), &proof, hash, None).is_err(), "{withdrawal} {field}");
        }
        println!("relayer operation={} fee=37 pinned_bytes={} deployable_bytes={}", if withdrawal {"withdrawal"} else {"transfer"}, pinned.len(), proof.len());
    }
}

#[test]
fn nonzero_fee_native_residual_oracle_matches_compiled_relation() {
    for withdrawal in [false, true] {
        let f = r0_fixture::prepare_with_fee(withdrawal, 37);
        let residuals = |statement: &PoolV1PairForestTerminalStatementV1| match statement {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer {public,..} =>
                evaluate_pool_v1_pair_forest_private_transfer_constraint_residuals_v1(public, &f.compiled.public_statement, &f.compiled.semantic_c1),
            PoolV1PairForestTerminalStatementV1::Withdrawal {public,..} =>
                evaluate_pool_v1_pair_forest_withdrawal_constraint_residuals_v1(public, &f.compiled.public_statement, &f.compiled.semantic_c1),
        };
        assert!(residuals(&f.statement).unwrap().all_zero());
        let mut changed = f.statement;
        match &mut changed {
            PoolV1PairForestTerminalStatementV1::PrivateTransfer {public,..} => public.fee_amount += 1,
            PoolV1PairForestTerminalStatementV1::Withdrawal {public,..} => public.fee_amount += 1,
        }
        assert!(!residuals(&changed).unwrap().all_zero());
    }
}

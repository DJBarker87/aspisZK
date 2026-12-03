//! Regenerate explicitly insecure, deterministic v2 verifier test fixtures.
//! The output lane has a zero-filled prefix at each named pair index.
use aspis_core::{digest::LegacyHashFn, field::M31};
use aspis_prover::{r0_fixture::Fixture, HOST_HASH};
use aspis_r1_cost_probe::{prover, transport::Variant, verifier::{self, candidate::one_tx}};
use aspis_statement::pool_v1::*;
use std::{fs, path::PathBuf};

fn fixture(withdrawal: bool, index: u64) -> Fixture {
    let mut empty = [[M31::ZERO; 8]; 21];
    empty[0] = pool_v1_tree_parent(&[M31::ZERO; 8], &[M31::ZERO; 8]);
    for i in 0..20 { empty[i + 1] = pool_v1_tree_parent(&empty[i], &empty[i]); }
    let snapshot = PoolV1PairLiveSnapshotV1 {
        pool: [1; 32], deployment_domain: [5; 32], sequence: index,
        next_pair_index: index, current_root: empty[20],
        frontier: core::array::from_fn(|i| empty[i]),
    };
    let f = aspis_prover::v7_pair_forest_fixture::prepare_v7_pair_forest_transfer_fixture_v1(
        [1; 32], [2; 32], [3; 32], 0, [5; 32], snapshot,
    ).unwrap();
    let context = PoolV1PaymentRelationContextV1 {
        runtime_binding: PoolV1PaymentRuntimeBindingV1 {
            pool: f.public.pool, deployment_domain: f.public.deployment_domain,
            anchor_sequence: f.public.anchor_sequence, anchor_root: f.public.anchor_root,
            asset_id: f.public.asset_id,
        }, spent_nullifiers: &[],
    };
    if !withdrawal {
        let compiled = compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
            &f.public, &f.witness, context, snapshot,
        ).unwrap();
        return Fixture { statement: f.statement, compiled };
    }
    let change = PoolV1OutputNoteWitnessV1 {
        owner_key: core::array::from_fn(|i| M31(701 + 17 * i as u32)),
        salt: core::array::from_fn(|i| M31(801 + 17 * i as u32)), value: 750,
    };
    let public = PoolV1WithdrawalPublicV1 {
        pool: f.public.pool, deployment_domain: f.public.deployment_domain,
        anchor_sequence: f.public.anchor_sequence, anchor_root: f.public.anchor_root,
        nullifier: f.public.nullifier, asset_id: f.public.asset_id, amount: 250,
        destination_token_account: [6; 32],
        change_commitment: pool_v1_note_commitment(&change.owner_key, change.value, f.public.asset_id, &change.salt),
        fee_amount: 0, fee_payout_token_account: [0; 32], delivery_digest: [0x77; 32],
    };
    let witness = PoolV1PairForestWithdrawalWitnessV1 { input: f.witness.input, change };
    let compiled = compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(
        &public, &witness, context, snapshot,
    ).unwrap();
    let mut common = *f.statement.common();
    common.lane_transition = compiled.public_statement;
    Fixture { statement: PoolV1PairForestTerminalStatementV1::Withdrawal { common, public }, compiled }
}

fn main() {
    assert!(!cfg!(debug_assertions));
    let out = PathBuf::from(std::env::args().nth(1).expect("output directory"));
    for withdrawal in [false, true] {
        for index in [13, 255, 1023] {
            let f = fixture(withdrawal, index);
            let public = encode_pool_v1_pair_forest_terminal_statement_v1(&f.statement).unwrap();
            let seed = HOST_HASH(&[b"UNPROVED:RELAYER:V2:TEST-FIXTURE", &public]);
            let (proof, _) = prover::prove_masked_fixture(f.public(), &f.compiled, Variant::S2, HOST_HASH, &seed).unwrap();
            let hash = LegacyHashFn(HOST_HASH);
            let checkpoint = verifier::tx1(f.public(), &public, &proof, verifier::SPLIT, hash, None).unwrap();
            verifier::tx2(&public, &proof, &checkpoint, hash, None).unwrap();
            verifier::tx2_authenticated(&public, &proof, &checkpoint, hash, None).unwrap();
            aspis_r1_cost_probe::dense::verify(f.public(), &proof, HOST_HASH).unwrap();
            let packed = one_tx::pack(f.public(), &proof, hash).unwrap();
            one_tx::verify(f.public(), &packed, hash, None).unwrap();
            assert_eq!(proof.len(), 57_607);
            assert_eq!(public.len(), 1_948);
            let name = format!("{}-{index}", if withdrawal { "withdrawal" } else { "transfer" });
            let dir = out.join(&name); fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("r1-s2-proof.bin"), &proof).unwrap();
            fs::write(dir.join("r1-s2-public-asf8.bin"), &public).unwrap();
            // The committed bytes must verify through the decoded statement, as the regression tests use them.
            let decoded = decode_pool_v1_pair_forest_terminal_statement_v1(&public).unwrap();
            let again = verifier::tx1(decoded.semantic_public(), &public, &proof, verifier::SPLIT, hash, None);
            println!("{name}: decoded-statement tx1 {:?}", again.as_ref().map(|c| c.len()));
            assert_eq!(f.public().public_bytes().unwrap(), decoded.semantic_public().public_bytes().unwrap(), "decoded semantic public bytes differ");
            println!("{name}: native split/strict/authenticated/dense/packed verification passed");
        }
    }
}

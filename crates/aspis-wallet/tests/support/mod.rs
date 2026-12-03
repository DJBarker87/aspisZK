// Status: target not yet established. Shared compilation fixture, no proving.
use aspis_wallet::{spend::PreparedSpend, Error};
use aspis_core::field::M31;
use aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS;
use aspis_statement::{pool_v1::*, derive_owner_key};
pub fn redemption(value: u32, amount: u32, change_value: u32, calls: u32) -> Result<PreparedSpend, Error> {
        let input_note = aspis_wallet::notes::generate_note(value, 77).unwrap();
        let change_note = aspis_wallet::notes::generate_change(change_value, 77).unwrap();
        let salt = aspis_statement::decode_digest_canonical(input_note.opening().salt()).unwrap();
        let leaf = PoolV1PairLeafWitnessV1::single_output(input_note.commitment()).unwrap();
        let lane = pool_v1_pair_forest_deposit_lane_v1(&input_note.commitment()).unwrap() as usize;
        let mut root = leaf.leaf_digest().unwrap();
        for level in 0..20 {
            root = pool_v1_tree_parent(&root, &POOL_V1_PAIR_EMPTY_ROOTS[level]);
        }
        let mut roots = [POOL_V1_PAIR_EMPTY_ROOTS[20]; 8];
        roots[lane] = root;
        let mut supers = [root; 3];
        let mut directions = [false; 3];
        let mut idx = lane;
        let mut count = 8;
        for level in 0..3 {
            supers[level] = roots[idx ^ 1];
            directions[level] = idx % 2 == 1;
            idx >>= 1;
            for j in 0..count / 2 {
                roots[j] = pool_v1_tree_parent(&roots[j * 2], &roots[j * 2 + 1]);
            }
            count /= 2;
        }
        let nf = pool_v1_nullifier(input_note.nullifier_key(), &salt);
        let public = PoolV1WithdrawalPublicV1 {
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
            pool: [4; 32],
            deployment_domain: [5; 32],
            anchor_sequence: 0,
            anchor_root: roots[0],
            nullifier: nf,
            asset_id: M31(77),
            amount,
            destination_token_account: [8; 32],
            change_commitment: change_note.commitment(),
        };
        let witness = PoolV1PairForestWithdrawalWitnessV1 {
            input: PoolV1PairForestInputNoteWitnessV1 {
                pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                    nullifier_key: *input_note.nullifier_key(),
                    salt,
                    value,
                    pair_leaf: leaf,
                    selected_second: false,
                    membership: PoolV1MembershipWitnessV1 {
                        siblings: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
                        index: 0,
                    },
                },
                super_root_siblings: supers,
                super_root_directions: directions,
            },
            change: PoolV1OutputNoteWitnessV1 {
                owner_key: derive_owner_key(change_note.nullifier_key()),
                salt: aspis_statement::decode_digest_canonical(change_note.opening().salt())
                    .unwrap(),
                value: change_value,
            },
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: roots[0],
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: [4; 32],
            deployment_domain: [5; 32],
            sequence: 0,
            next_pair_index: 0,
            current_root: POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let viewing = aspis_wallet::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
        let delivery = aspis_wallet::delivery::SealedDelivery::seal(&request, live.next_pair_index, None, aspis_wallet::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing })?;
        let request = delivery.bind(request);
        PreparedSpend::withdrawal(request, delivery, &witness, context, live, calls)
    }

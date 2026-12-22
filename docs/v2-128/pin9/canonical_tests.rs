    fn canonical_case(
        nk0: u32,
    ) -> (
        PrivateTransferPublic24,
        WithdrawalPublic24,
        PairInputNoteWitness24,
        OutputNoteWitness24,
        OutputNoteWitness24,
        PairLiveSnapshot24,
        u8,
    ) {
        use aspis_statement::pool_v1::f5w24_types::IncrementalMerkleTree24;
        use aspis_statement::poseidon24::{derive_owner_key_24, note_commitment_24};
        let mut nk = [M31(17); 10];
        nk[0] = M31(nk0);
        let salt = derive_deposit_salt_24(0, 0).unwrap();
        let asset_id = M31(77);
        let cm = note_commitment_24(&derive_owner_key_24(&nk), 1000, asset_id, &salt);
        let leaf = PairLeafWitness24::single_output(cm).unwrap();
        let tree = IncrementalMerkleTree24::empty();
        let mut roots = [tree.root; 8];
        roots[0] = tree.append_one(leaf.leaf_digest()).unwrap().0.root;
        let pair = merkle_node_compress_24(&roots[2], &roots[3]);
        let input = PairInputNoteWitness24 {
            nullifier_key: nk,
            value: 1000,
            salt,
            pair_leaf: leaf,
            selected_second: false,
            membership_siblings: core::array::from_fn(|i| PAIR_EMPTY_ROOTS_24[i]),
            membership_index: 0,
            input_lane: 0,
            super_root_siblings: [roots[1], pair, merkle_node_compress_24(&pair, &pair)],
        };
        let (chg_salt, rec_salt) = derive_output_salts_24(&nk, &salt);
        let rec = OutputNoteWitness24 {
            owner_key: [M31(41); 10],
            value: 600,
        };
        let chg = OutputNoteWitness24 {
            owner_key: derive_owner_key_24(&nk),
            value: 363,
        };
        let public = PrivateTransferPublic24 {
            pool: [65; 32],
            deployment_domain: [85; 32],
            anchor_sequence: 1,
            anchor_root: pair_forest_global_root_24(&roots),
            nullifier: derive_note_nullifier_24(&nk, &salt),
            asset_id,
            recipient_commitment: note_commitment_24(&rec.owner_key, 600, asset_id, &rec_salt),
            change_commitment: note_commitment_24(&chg.owner_key, 363, asset_id, &chg_salt),
            fee_amount: 37,
            fee_payout_token_account: [153; 32],
            delivery_digest: [170; 32],
        };
        let wd = WithdrawalPublic24 {
            pool: public.pool,
            deployment_domain: public.deployment_domain,
            anchor_sequence: 1,
            anchor_root: public.anchor_root,
            nullifier: public.nullifier,
            asset_id,
            amount: 600,
            destination_token_account: [136; 32],
            change_commitment: public.change_commitment,
            fee_amount: 37,
            fee_payout_token_account: [153; 32],
            delivery_digest: [170; 32],
        };
        let lane = pair_forest_output_lane_24(&public.nullifier).unwrap();
        let live = if lane == 0 {
            tree.append_one(leaf.leaf_digest()).unwrap().0
        } else {
            tree
        };
        let snapshot = PairLiveSnapshot24 {
            pool: public.pool,
            deployment_domain: public.deployment_domain,
            sequence: live.next_leaf_index,
            next_pair_index: live.next_leaf_index,
            current_root: live.root,
            frontier: live.frontier,
        };
        (public, wd, input, rec, chg, snapshot, lane)
    }

    #[test]
    fn pin5r4_builders_accept_canonical_boundaries_and_reject_noncanonical_words() {
        use aspis_core::field::P;
        // Canonical boundaries: 0 and P - 1 (2^31 - 2) succeed with canonical traces.
        for ok_word in [0u32, P - 1] {
            let (pub_t, pub_w, input, rec, chg, snapshot, lane) = canonical_case(ok_word);
            let (tr_t, st_t) =
                build_transfer_trace_24_canonical(&pub_t, &input, &rec, &chg, snapshot, lane, 1)
                    .unwrap();
            assert!(st_t.validate().is_ok());
            assert!(check_trace_canonical(&tr_t).is_ok());
            let (tr_w, st_w) =
                build_withdrawal_trace_24_canonical(&pub_w, &input, &chg, snapshot, lane, 1)
                    .unwrap();
            assert!(st_w.validate().is_ok());
            assert!(check_trace_canonical(&tr_w).is_ok());
        }

        // Mismatched output_lane rejected before returning a trace.
        let (pub_t, pub_w, input, rec, chg, snapshot, lane) = canonical_case(0);
        assert!(build_transfer_trace_24_canonical(
            &pub_t,
            &input,
            &rec,
            &chg,
            snapshot,
            (lane + 1) % 8,
            1
        )
        .is_err());
        assert!(build_withdrawal_trace_24_canonical(
            &pub_w,
            &input,
            &chg,
            snapshot,
            (lane + 1) % 8,
            1
        )
        .is_err());

        // Non-canonical boundary words: p = 2^31 - 1, p + 1 = 2^31, and u32::MAX.
        for bad in [P, P + 1, u32::MAX] {
            assert_eq!(P, (1u32 << 31) - 1);

            // Exact COUPLING13 counterexample: non-canonical nullifier_key[0].
            let mut bad_input = input.clone();
            bad_input.nullifier_key[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical salt, pair_leaf, occupancy, and Merkle siblings.
            let mut bad_input = input.clone();
            bad_input.salt[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.first_commitment[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_commitment[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_occupied = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_occupancy_inverse = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.membership_siblings[0][0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.super_root_siblings[0][0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical public fields.
            let mut bad_pub_t = pub_t;
            bad_pub_t.asset_id = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.asset_id = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_t = pub_t;
            bad_pub_t.recipient_commitment[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.anchor_root[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_t = pub_t;
            bad_pub_t.nullifier[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.change_commitment[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical output owners and snapshot nodes.
            let mut bad_rec = rec;
            bad_rec.owner_key[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &input, &bad_rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_chg = chg;
            bad_chg.owner_key[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &input, &bad_chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_snap = snapshot;
            bad_snap.current_root[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &input, &rec, &chg, bad_snap, lane, 1
            )
            .is_err());
            let mut bad_snap = snapshot;
            bad_snap.frontier[0][0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &input, &chg, bad_snap, lane, 1
            )
            .is_err());

            // Post-build trace check catches any non-canonical cell.
            let mut bad_trace = Trace24::zero();
            bad_trace.state[0][12] = M31(bad);
            assert!(check_trace_canonical(&bad_trace).is_err());
            let mut bad_trace = Trace24::zero();
            bad_trace.aux[2][2] = M31(bad);
            assert!(check_trace_canonical(&bad_trace).is_err());
        }
        // Non-boolean occupancy word 2 is also rejected.
        let mut bad_input = input;
        bad_input.pair_leaf.second_occupied = M31(2);
        assert!(build_transfer_trace_24_canonical(
            &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
        )
        .is_err());
    }

    #[test]
    fn pin5r4_json_and_browser_parsers_reject_noncanonical_and_truncating_words() {
        use aspis_core::field::P;
        let base_deploy = json!({
            "pool": Pubkey::new_from_array([0x41; 32]).to_string(),
            "registry_program": Pubkey::new_from_array([0x44; 32]).to_string(),
            "verifier": Pubkey::new_from_array([0x45; 32]).to_string(),
            "upload": Pubkey::new_from_array([0x46; 32]).to_string(),
            "asset_id": P - 1,
        });
        assert_eq!(deployment24(&base_deploy).unwrap().asset_id, P - 1);
        assert_eq!(parse_u32_field(&json!(P - 1), "asset_id").unwrap(), P - 1);

        let canon_d = hex(&encode_digest24_canonical(&[M31(1); 10]));
        assert!(dg24(&json!(canon_d)).is_ok());

        for bad in [u64::from(P), u64::from(P) + 1, u64::from(u32::MAX), 1u64 << 32, (1u64 << 32) + 1] {
            let mut d = base_deploy.clone();
            d["asset_id"] = json!(bad);
            assert!(deployment24(&d).is_err(), "deployment24 must reject asset_id={bad}");
            assert!(parse_u32_field(&json!(bad), "asset_id").is_err());
            assert!(parse_u32_value(&json!(bad), "value").is_err());
            assert!(validate_deposit_amount_u64(bad).is_err());
            assert!(opening24(&json!({"owner": canon_d, "salt": canon_d, "value": bad, "asset": 1}), 1).is_err());
            assert!(opening24(&json!({"owner": canon_d, "salt": canon_d, "value": 1, "asset": bad}), 1).is_err());
            assert!(output24(&json!({"owner": canon_d, "value": bad})).is_err());
            if let Ok(bad32) = u32::try_from(bad) {
                let mut raw = [0u8; DIGEST24_BYTES];
                raw[..4].copy_from_slice(&bad32.to_le_bytes());
                assert!(dg24(&json!(hex(&raw))).is_err(), "dg24 must reject word={bad32}");
                assert!(validate_browser_note_args(10, 5, 0, bad32).is_err());
                assert!(validate_browser_note_args(bad32, 0, 0, 1).is_err());
                assert!(validate_browser_note_args(10, bad32, 0, 1).is_err());
                assert!(validate_browser_note_args(10, 0, bad32, 1).is_err());
            }
        }
        assert!(validate_deposit_amount_u64(0).is_err());
        assert!(validate_deposit_amount_u64(u64::from(aspis_statement::VALUE_LIMIT)).is_err());
        assert_eq!(validate_deposit_amount_u64(u64::from(aspis_statement::VALUE_LIMIT - 1)).unwrap(), aspis_statement::VALUE_LIMIT - 1);
        assert!(validate_browser_note_args(10, 5, 5, P - 1).is_ok());
        assert!(validate_browser_note_args(10, 6, 5, 1).is_err());
    }

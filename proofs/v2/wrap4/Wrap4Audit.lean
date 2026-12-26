import Rel2RelBrowserV4

/-!
# Wrap4Audit — Complete Axiom Audit for `Wrap4Step4` and `Rel2RelBrowserV4`
-/

-- 1. Seven Poseidon2-24 equivalence & canonicality specs
#print axioms V2.Wrap4.wrap4_permute24_eq_client
#print axioms V2.Wrap4.wrap4_pair_leaf_compress_24_spec
#print axioms V2.Wrap4.wrap4_merkle_node_compress_24_eq_client
#print axioms V2.Wrap4.wrap4_derive_owner_key_24_spec
#print axioms V2.Wrap4.wrap4_derive_nullifier_24_spec
#print axioms V2.Wrap4.wrap4_derive_output_salts_24_spec
#print axioms V2.Wrap4.wrap4_derive_deposit_salt_24_spec
#print axioms V2.Wrap4.wrap4_note_commitment_24_spec

-- 2. Identity-key derivation: partial correctness, totality/termination, necessity, RO failure bound
#print axioms V2.Wrap4.identity_block_24_spec
#print axioms V2.Wrap4.derive_identity_key_24_with_digest_canonical
#print axioms V2.Wrap4.derive_identity_key_24_with_digest_loop0_total
#print axioms V2.Wrap4.derive_identity_key_24_with_digest_total
#print axioms V2.Wrap4.derive_identity_key_24_with_digest_not_total_all_ff
#print axioms V2.Wrap4.derive_identity_key_ro_fail_lt_2_neg_203

-- 3. Core Wrap3 + extended Wrap4 glue specs (Bridge24, CanonicalTraceBuilderCore24, prepare_24,
--    sweep_phase_dispatch_24, NonceProverBackendCore24, ReadyPreparer24, browser_payment_execute_24)
#print axioms V2.Wrap4.hostDigest24_digest_spec
#print axioms V2.Wrap4.bridge24_new_spec
#print axioms V2.Wrap4.validate_owned_account_24_spec
#print axioms V2.Wrap4.validate_multiple_accounts_len_24_spec
#print axioms V2.Wrap4.reserve_nonce_accepted_24_spec
#print axioms V2.Wrap4.fixed_8_lane_order_24_spec
#print axioms V2.Wrap4.decode_owned_response_24_spec
#print axioms V2.Wrap4.bridge_read_owned_24_ok_spec
#print axioms V2.Wrap4.bridge_read_owned_24_err_spec
#print axioms V2.Wrap4.bridge_select_lane_from_8_24_bad_lane
#print axioms V2.Wrap4.bridge_select_lane_from_8_24_wrong_len
#print axioms V2.Wrap4.bridge_reserve_nonce_24_ok_spec
#print axioms V2.Wrap4.bridge_reserve_nonce_24_err_spec
#print axioms V2.Wrap4.check_m31_canonical_24_spec
#print axioms V2.Wrap4.check_output_lane_matches_24_ok_spec
#print axioms V2.Wrap4.canonical_trace_builder_withdrawal_ok_spec
#print axioms V2.Wrap4.canonical_trace_builder_withdrawal_noncanonical_trace
#print axioms V2.Wrap4.canonical_trace_builder_transfer_ok_spec
#print axioms V2.Wrap4.prepare_payment_core_24_owner_mismatch
#print axioms V2.Wrap4.prepare_payment_core_24_input_not_found
#print axioms V2.Wrap4.select_sweep_mode_24_spec
#print axioms V2.Wrap4.sweep_with_host_24_ok_spec
#print axioms V2.Wrap4.sweep_with_host_24_err_spec
#print axioms V2.Wrap4.sweep_phase_dispatch_24_bad_phase
#print axioms V2.Wrap4.sweep_phase_dispatch_24_valid_phase
#print axioms V2.Wrap4.nonce_prover_backend_core_24_seq_spec
#print axioms V2.Wrap4.nonce_prover_backend_core_24_par_spec
#print axioms V2.Wrap4.ready_preparer_24_some_spec
#print axioms V2.Wrap4.ready_preparer_24_none_spec
#print axioms V2.Wrap4.browser_prover_adapter_24_prove_spec
#print axioms V2.Wrap4.check_bytes32_eq_iff
#print axioms V2.Wrap4.check_carrier_digest_24_iff
#print axioms V2.Wrap4.check_digest24_eq_iff
#print axioms V2.Wrap4.withdrawal_amount_valid_24_iff
#print axioms V2.Wrap4.destination_valid_24_iff
#print axioms V2.Wrap4.conserves_24_iff
#print axioms V2.Wrap4.select_bump_hints_24_spec
#print axioms V2.Wrap4.delivery_digest_24_with_digest_none_spec
#print axioms V2.Wrap4.delivery_digest_24_with_digest_some_spec
#print axioms V2.Wrap4.assemble_withdrawal_public_24_spec
#print axioms V2.Wrap4.assemble_transfer_public_24_spec
#print axioms V2.Wrap4.assemble_and_hash_request_24_with_digest_ok_spec
#print axioms V2.Wrap4.prepare_finalize_withdrawal_24_guards
#print axioms V2.Wrap4.prepare_finalize_transfer_24_guards
#print axioms V2.Wrap4.prove_payment_for_publication_24_prover_err
#print axioms V2.Wrap4.prove_payment_for_publication_24_bad_len
#print axioms V2.Wrap4.prove_payment_for_publication_24_verify_err
#print axioms V2.Wrap4.prove_payment_for_publication_24_ok_spec
#print axioms V2.Wrap4.proof_of_expectedRelayBody
#print axioms V2.Wrap4.browser_payment_new_24_prep_err
#print axioms V2.Wrap4.browser_payment_new_24_prep_ok
#print axioms V2.Wrap4.browser_payment_execute_24_prep_err
#print axioms V2.Wrap4.browser_payment_execute_24_prep_ok
#print axioms V2.Wrap4.client_wallet_driver_non_s2

-- 4. Unified live-oracle + full-AS2REL01 privacy headlines from outermost browser_payment_execute_24
#print axioms V2.Wrap4.hostDigest24_eq_roDigest32At
#print axioms V2.Wrap4.observeBrowserNewFramed_eq_publicFrame24
#print axioms V2.Wrap4.observeBrowserExecuteFramed_eq_observeBrowserNewFramed
#print axioms V2.Wrap4.emittedBrowserNewFramedDrive_eq_clientDrive
#print axioms V2.Wrap4.emittedBrowserExecuteFramedDrive_eq_new
#print axioms V2.Wrap4.emittedBrowserExecuteHostFramedDrive_eq_ro
#print axioms V2.Wrap4.privacy_browser_payment_new_v2_ro_framed
#print axioms V2.Wrap4.privacy_browser_payment_new_host_v2_ro_framed
#print axioms V2.Wrap4.privacy_browser_payment_execute_v2_ro_framed
#print axioms V2.Wrap4.privacy_browser_payment_execute_host_v2_ro_framed
#print axioms V2.Wrap4.privacy_browser_v4_bound_lt_2_neg_130

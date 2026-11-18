import AspisStateRawPoolScope8

/-! One new integration/axiom audit; imported accepted sources are not replayed. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_pda_copy_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_lane_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_checkpoint_account_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_prepare_deposit_writable_page_v1
#check @AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms AspisRefine.State.RawCpi8.safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#check @AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_prepare_terminal_marker_v1
#check @AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account
#print axioms AspisRefine.State.RawCpi8.safe_processor_initialize_vault_account
#check @AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_create_initialize_accounts_v1
#check @AspisRefine.State.RawCpi8.good_append8
#print axioms AspisRefine.State.RawCpi8.good_append8
#check @AspisRefine.State.RawCpi8.good_pool8
#print axioms AspisRefine.State.RawCpi8.good_pool8
#check @AspisRefine.State.RawCpi8.root_shape8
#print axioms AspisRefine.State.RawCpi8.root_shape8
#check @AspisRefine.State.RawCpi8.initialize_writes_shape8
#print axioms AspisRefine.State.RawCpi8.initialize_writes_shape8
#check @AspisRefine.State.RawCpi8.checkpoint_writes_shape8
#print axioms AspisRefine.State.RawCpi8.checkpoint_writes_shape8
#check @AspisRefine.State.RawCpi8.deposit_writes_shape8
#print axioms AspisRefine.State.RawCpi8.deposit_writes_shape8
#check @AspisRefine.State.RawCpi8.initialize_shape8
#print axioms AspisRefine.State.RawCpi8.initialize_shape8
#check @AspisRefine.State.RawCpi8.checkpoint_shape8
#print axioms AspisRefine.State.RawCpi8.checkpoint_shape8
#check @AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1
#print axioms AspisRefine.State.RawCpi8.safe_pair_forest_settle_deposit_transfer_v1
#check @AspisRefine.State.RawCpi8.deposit_shape8
#print axioms AspisRefine.State.RawCpi8.deposit_shape8
#check @AspisRefine.State.RawCpi8.append_good8
#print axioms AspisRefine.State.RawCpi8.append_good8
#check @AspisRefine.State.RawCpi8.invoke_good8
#print axioms AspisRefine.State.RawCpi8.invoke_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_good8
#check @AspisRefine.State.RawCpi8.invoke_copy_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_copy_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_copy_two_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_owner_and_account_v1_good8
#check @AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8
#print axioms AspisRefine.State.RawCpi8.invoke_signed_copy_two_v1_good8
#check @AspisRefine.State.RawCpi8.safe_create_pda8
#print axioms AspisRefine.State.RawCpi8.safe_create_pda8
#check @AspisRefine.State.RawCpi8.scope_of_good8
#print axioms AspisRefine.State.RawCpi8.scope_of_good8
#check @AspisRefine.State.RawCpi8.scope_append8
#print axioms AspisRefine.State.RawCpi8.scope_append8
#check @AspisRefine.State.RawCpi8.scope_pool8
#print axioms AspisRefine.State.RawCpi8.scope_pool8
#check @AspisRefine.State.RawCpi8.scope_root8
#print axioms AspisRefine.State.RawCpi8.scope_root8
#check @AspisRefine.State.RawCpi8.terminal_scope8
#print axioms AspisRefine.State.RawCpi8.terminal_scope8
#check @AspisRefine.State.RawPool8.terminal_dispatch8
#print axioms AspisRefine.State.RawPool8.terminal_dispatch8
#check @AspisRefine.State.RawMarker8.decode_wire8
#print axioms AspisRefine.State.RawMarker8.decode_wire8
#check @AspisRefine.State.RawMarker8.wire_nonzero8
#print axioms AspisRefine.State.RawMarker8.wire_nonzero8
#check @AspisRefine.State.RawMarker8.marker_codec8
#print axioms AspisRefine.State.RawMarker8.marker_codec8
#check @AspisRefine.State.RawMarker8.new_endpoint8
#print axioms AspisRefine.State.RawMarker8.new_endpoint8
#check @AspisRefine.State.RawMarker8.source_image8
#print axioms AspisRefine.State.RawMarker8.source_image8
#check @AspisRefine.State.RawMarker8.run_image8
#print axioms AspisRefine.State.RawMarker8.run_image8
#check @AspisRefine.State.RawMarker8.same_last8
#print axioms AspisRefine.State.RawMarker8.same_last8
#check @AspisRefine.State.RawMarker8.writes_last8
#print axioms AspisRefine.State.RawMarker8.writes_last8
#check @AspisRefine.State.RawMarker8.source_last8
#print axioms AspisRefine.State.RawMarker8.source_last8
#check @AspisRefine.State.RawMarker8.encode_validated8
#print axioms AspisRefine.State.RawMarker8.encode_validated8
#check @AspisRefine.State.RawMarker8.validated_digests8
#print axioms AspisRefine.State.RawMarker8.validated_digests8
#check @AspisRefine.State.RawMarker8.encode_wire8
#print axioms AspisRefine.State.RawMarker8.encode_wire8
#check @AspisRefine.State.RawPool8.all_source_scope8
#print axioms AspisRefine.State.RawPool8.all_source_scope8
#check @AspisRefine.State.RawPool8.system_program_ne_pool8
#print axioms AspisRefine.State.RawPool8.system_program_ne_pool8
#check @AspisRefine.State.RawPool8.cpi_fields8
#print axioms AspisRefine.State.RawPool8.cpi_fields8
#check @AspisRefine.State.RawPool8.fold_fields8
#print axioms AspisRefine.State.RawPool8.fold_fields8
#check @AspisRefine.State.RawPool8.recorded_of_fields8
#print axioms AspisRefine.State.RawPool8.recorded_of_fields8
#check @AspisRefine.State.RawPool8.old_same_frame8
#print axioms AspisRefine.State.RawPool8.old_same_frame8
#check @AspisRefine.State.RawPool8.f5_same_frame8
#print axioms AspisRefine.State.RawPool8.f5_same_frame8
#check @AspisX2.readonly8_of_existing16
#print axioms AspisX2.readonly8_of_existing16
#print AspisContracts.CoreArraySliceOps.poolSliceArrayEq
#print AspisContracts.RuntimeCpi.poolReadonly8
#print AspisRefine.State.RawDesign1.Recorded1
#print AspisRefine.State.Fold8.ExistingMarker8
#print AspisContracts.RuntimePoolOutcome3
#print AspisContracts.RuntimeFaithfulPool6
#print AspisContracts.RuntimeCpi.readonly16
#print AspisContracts.RUNTIME_CUSTODY21.poolForeign12
#print AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12

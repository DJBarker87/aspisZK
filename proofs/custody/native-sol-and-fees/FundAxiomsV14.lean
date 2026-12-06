import AspisDepositLayer1Statement17m
import AspisGenesisStatement29
import AspisRolloverOwnedStatement34
import AspisWithdrawLayer1Statement25
import AspisAllKinds41
import AspisCheckpointClass58
import AspisWithdrawCarrierSource25
import AspisWithdrawJointWitness25
import AspisTxWithdraw42
import AspisTxWithdrawV1_42
import AspisTxWithdrawV2_42
import AspisTxRolloverOwned42
import AspisV2Witness37
import AspisDeliveryCarrierRequire26
import AspisWithdrawCarrierObs26
import AspisWithdrawTagFlag26
import AspisWithdrawFee27
import AspisWeak24_49
import AspisWithdrawFeeToken28
import AspisWithdrawFeeSettle28
import AspisFeeAllKinds31
import AspisFeeWeak49
import AspisFeeSeq58
import AspisDeliveryCarrierImage31
import AspisWithdrawCarrierObs31
import AspisFeeRelayerSatisfier32
import AspisNativeDepositLayer1
import AspisNativeWithdrawLayer1
import AspisNativeEntrypoints
import AspisNativeSeqSolvency
import AspisNativeTerminalEntrypoints
import AspisNativePhysicalSeq
import AspisNativeWithdrawFeeSatisfier

#print axioms AspisRefine.BorrowFix18m.deposit_layer1_17m
#print axioms AspisRefine.BorrowFix29.deposit_layer1_29
#print axioms AspisRefine.BorrowFix34.deposit_layer1_34
#print axioms AspisRefine.BorrowFix25.withdraw_layer1_25
#print axioms AspisRefine.BorrowFix41.layer2_all_kinds41
#print axioms AspisRefine.BorrowFix58.sequence_solvency58
#print axioms AspisRefine.BorrowFix24.carrier_at_source25
#print axioms AspisRefine.BorrowFix25.relative_whole_and_consistent25
#print axioms AspisRefine.BorrowFix42.tx_witness42_withdrawalV1
#print axioms AspisRefine.BorrowFix42.tx_witness42_withdrawalV2
#print axioms AspisRefine.BorrowFix42.poolCalls_withdrawRoot42
#print axioms AspisRefine.BorrowFix42.withdraw_inhabitant42
#print axioms AspisRefine.BorrowFix37.relative_coherent_v2_37
#print axioms AspisRefine.BorrowFix37.withdraw_v2_witness35
#print axioms AspisRefine.Carrier26.check_model26
#print axioms AspisRefine.Carrier26.image_model26
#print axioms AspisRefine.Carrier26.carrier_accepts26
#print axioms AspisRefine.Carrier26.require_carrier26
#print axioms AspisRefine.Carrier26.carrier_of_obs26
#print axioms AspisRefine.Carrier26.carrier_input_ne_marker26
#print axioms AspisRefine.Carrier26.carrier_consistent26
#print axioms AspisRefine.TagFlag26.decode_tag26
#print axioms AspisRefine.TagFlag26.load_tag_withdrawal26
#print axioms AspisRefine.TagFlag26.tag_flag26
#print axioms AspisRefine.BorrowFix19.load_relative19
#print axioms AspisRefine.BorrowFix22.relative_prefix22
#print axioms AspisRefine.BorrowFix25.relative_coherent25
#print axioms AspisRefine.BorrowFix24.source24
#print axioms AspisRefine.BorrowFix24.source24w
#print axioms AspisRefine.BorrowFix24.full_of_weak24
#print axioms AspisRefine.BorrowFix22.antecedent_from_source22
#print axioms AspisRefine.Fee27.layout_same_page_fee27
#print axioms AspisRefine.Fee27.handler_stages27
#print axioms AspisRefine.Fee27.prepare_fee27
#print axioms AspisRefine.Fee28.fee_plan27
#print axioms AspisRefine.Fee28.exact_five_fee27
#print axioms AspisRefine.Fee28.identity_checked_fee27
#print axioms AspisRefine.Fee28.fee_transfer27
#print axioms AspisRefine.Fee28.fee_settle28
#print axioms AspisRefine.Fee28.fee_settle_frame28
#print axioms AspisRefine.FeeL1.load_reduce19
#print axioms AspisRefine.FeeL1.source19
#print axioms AspisRefine.FeeL1.fee_values19
#print axioms AspisRefine.FeeL1.source_values19
#print axioms AspisRefine.FeeL1.write_physical_admission19
#print axioms AspisRefine.FeeL1.depth19
#print axioms AspisRefine.FeeL1.root_success19
#print axioms AspisRefine.FeeL1.endpoints19
#print axioms AspisRefine.FeeL1.frames19
#print axioms AspisRefine.FeeL1.nested19
#print axioms AspisRefine.FeeL1.token_effects19
#print axioms AspisRefine.FeeL1.scope19
#print axioms AspisRefine.FeeL1.physical19
#print axioms AspisRefine.FeeL1.withdraw_fee_layer1_30
#print axioms AspisRefine.FeeL1.withdraw_fee_layer2_30
#print axioms AspisRefine.FeeL1.layer2_all_kinds_fee31
#print axioms AspisRefine.FeeL1.source19w
#print axioms AspisRefine.FeeL1.source_values19w
#print axioms AspisRefine.FeeL1.full_of_weak19
#print axioms AspisRefine.FeeL1.fee_tag12_58
#print axioms AspisRefine.FeeL1.fee_step58
#print axioms AspisRefine.FeeL1.class_factsFee58
#print axioms AspisRefine.FeeL1.sequence_solvency_fee58
#print axioms AspisRefine.Carrier31.metas_len31
#print axioms AspisRefine.Carrier31.image_model31
#print axioms AspisRefine.Carrier31.carrier_accepts31
#print axioms AspisRefine.Carrier31.require_carrier31
#print axioms AspisRefine.Carrier31.carrier_of_obs31
#print axioms AspisRefine.Fee32.fee_satisfier32
#print axioms AspisRefine.Fee32.relative_whole_and_consistent32

-- Round 13 (G21): corrected V2 native-SOL runtime/boundary rows, satisfiers, and re-proved headlines.
-- Note: contracts.AccountWriteBoundary_transferLamports is excluded from this closure and refuted
-- standalone in contracts.AccountWriteBoundary_transferLamports_Refutation.
#print axioms AspisContracts.transferLamportsPoolFnV2_satisfier
#print axioms AspisContracts.committedLamportDebitRuleV2_satisfier
#print axioms AspisContracts.nativeVaultOutsideRuleV2_satisfier
#print axioms AspisContracts.nativeVaultOutsideRuleV2_violator
#print axioms AspisRefine.NativeSol.native_vault_outside_donation_solvent
#print axioms AspisRefine.NativeSol.native_deposit_layer1
#print axioms AspisRefine.NativeSol.native_withdraw_layer1
#print axioms AspisRefine.NativeSol.native_transfer_fee_layer1
#print axioms AspisRefine.NativeSol.native_withdraw_fee_layer1
#print axioms AspisRefine.NativeSol.native_deposit_entrypoint_layer1
#print axioms AspisRefine.NativeSol.prepare_terminal_marker_plans_spec
#print axioms AspisRefine.NativeSol.terminal_entrypoint_stages
#print axioms AspisRefine.NativeSol.native_withdraw_entrypoint_layer1
#print axioms AspisRefine.NativeSol.native_transfer_fee_entrypoint_layer1
#print axioms AspisRefine.NativeSol.native_withdraw_fee_entrypoint_layer1
#print axioms AspisRefine.NativeSol.native_private_transfer_no_fee_entrypoint
#print axioms AspisRefine.NativeSol.native_step_solvency
#print axioms AspisRefine.NativeSol.native_sequence_solvency
#print axioms AspisRefine.NativeSol.native_layer2_all_kinds
#print axioms AspisRefine.NativeSol.native_physical_sequence_solvency_from
#print axioms AspisRefine.NativeSol.native_physical_sequence_solvency
#print axioms AspisRefine.NativeSol.pool_initialize_dichotomy
#print axioms AspisRefine.NativeSol.concreteNativePost_satisfies_transferLamportsPoolFnV2
#print axioms AspisRefine.NativeSol.native_withdraw_fee_satisfier

-- Round 14 (G23): rollover-owned-page cone carried to pinned Pool emission + additive native-SOL sequence solvency.
#print axioms AspisRefine.BorrowFix34.rollover_owned_witness34
#print axioms AspisRefine.BorrowFix42.poolCalls_ownedRoot42
#print axioms AspisRefine.BorrowFix42.tx_witness42_rolloverOwned
#print axioms AspisRefine.NativeSol.native_layer2_all_kinds_additive
#print axioms AspisRefine.NativeSol.native_physical_sequence_solvency_additive
#print axioms AspisRefine.NativeSol.native_solvency_from_additive

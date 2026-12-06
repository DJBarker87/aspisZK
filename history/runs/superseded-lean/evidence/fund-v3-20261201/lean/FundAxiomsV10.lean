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

-- Round 10: forward fee witness, full observations, consistency, final satisfier.
#print axioms AspisRefine.Fee32.v19_eq_vg
#print axioms AspisRefine.Fee32.key_acc32
#print axioms AspisRefine.Fee32.data_acc32
#print axioms AspisRefine.Fee32.v32_accounts
#print axioms AspisRefine.Fee32.antecedent_from_source32
#print axioms AspisRefine.Fee32.account_bytes_return32
#print axioms AspisRefine.Fee32.carrier_background_image32
#print axioms AspisRefine.Fee32.relative_coherent32
#print axioms AspisRefine.Fee32.complete_observed32
#print axioms AspisRefine.Fee32.keys_consistent32
#print axioms AspisRefine.Fee32.signed_consistent32
#print axioms AspisRefine.Fee32.extra_consistent32
#print axioms AspisRefine.Fee32.carrier_consistent32
#print axioms AspisRefine.Fee32.writes32
#print axioms AspisRefine.Fee32.handler_from_stages32
#print axioms AspisRefine.Fee32.obs_consistent32
#print axioms AspisRefine.Fee32.vg_lift32
#print axioms AspisRefine.Fee32.vg_injective32
#print axioms AspisRefine.Fee32.relative_prefix32
#print axioms AspisRefine.Fee32.prepare_fee_from_plans32
#print axioms AspisRefine.Fee32.unique_nineteen32
#print axioms AspisRefine.Fee32.layout_fee32
#print axioms AspisRefine.Fee32.fee_satisfier32
#print axioms AspisRefine.Fee32.transfer_obs32
#print axioms AspisRefine.Fee32.child32
#print axioms AspisRefine.Fee32.relative_whole_and_consistent32
#print axioms AspisRefine.Fee32.settle_withdrawal32
#print axioms AspisRefine.Fee32.fee_slice32
#print axioms AspisRefine.Fee32.settle_fee32
#print axioms AspisRefine.Fee32.delta32
#print axioms AspisRefine.Fee32.infos32
#print axioms AspisRefine.Fee32.settle_core32
#print axioms AspisRefine.Fee32.identity_plan32
#print axioms AspisRefine.Fee32.token_suffix19
#print axioms AspisRefine.Fee32.unique_v19
#print axioms AspisRefine.Fee32.withdrawal_plan32
#print axioms AspisRefine.Fee32.fee_plan32
#print axioms AspisRefine.Fee32.fee_adjusted32
#print axioms AspisRefine.Fee32.checked_plan32
#print axioms AspisRefine.Fee32.verify_reduce32
#print axioms AspisRefine.Fee32.verify_from_calls32
#print axioms AspisRefine.Fee32.witness_sites32
#print axioms AspisRefine.Fee32.witness_runtime32
#print axioms AspisRefine.Fee32.cells_at19
#print axioms AspisRefine.Fee32.entry_at32
#print axioms AspisRefine.Fee32.entry_rows32
#print axioms AspisRefine.Fee32.metadata32
#print axioms AspisRefine.Fee32.source_sites_unique32
#print axioms AspisRefine.BorrowFix19.feeShape_zero19
#print axioms AspisRefine.BorrowFix19.feeDomain_of_shape19
#print axioms AspisRefine.BorrowFix22.load_relative22
#print axioms AspisRefine.BorrowFix22.continuation_values_final22c
#print axioms AspisRefine.Fee32.entry_selected32
#print axioms AspisRefine.Fee32.verifier_ranges18

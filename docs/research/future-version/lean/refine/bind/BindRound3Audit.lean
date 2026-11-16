import R1SpendRelationMap
import R1PublicSourceRawEncodingSuccess
import PublicRawCoreAgreement
import R1SpendDataMap
import PublicRawAmountGuard
import PublicPrimitiveDecoderWork
import R0P.Asset
import R0P.CopyConstants
import R0P.CoreExt
import R0P.EmptyRoots
import R0P.Occupancy
import R0P.Path
import R0P.PoseidonConstants
import R0P.Positive
import R0P.Positivity
import R0P.Value
import R1PublicSourceRaw
import R1PublicSourceRawMap
import R1TraceValueDecode
import BinLeafLengthWork
import BinLeafBoundedLength
import BinLeafListWork
import FixedWidthDecoderWork
import PublicRawCore
import BindRawDecodeCounterexample
import BindRecordedGates
import BindRecordedTeeth

set_option pp.universes true
set_option pp.proofs false
#print AspisR1.PublicPrimitiveDecoderWork.length_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.length_value
#print AspisR1.PublicPrimitiveDecoderWork.length_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.length_work
#print AspisR1.PublicPrimitiveDecoderWork.field_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.field_value
#print AspisR1.PublicPrimitiveDecoderWork.field_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.field_work
#print AspisR1.PublicPrimitiveDecoderWork.index_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.index_value
#print AspisR1.PublicPrimitiveDecoderWork.index_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.index_work
#print AspisR1.PublicPrimitiveDecoderWork.digest_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.digest_value
#print AspisR1.PublicPrimitiveDecoderWork.digest_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.digest_work
#print AspisR1.PublicPrimitiveDecoderWork.frontier_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.frontier_value
#print AspisR1.PublicPrimitiveDecoderWork.frontier_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.frontier_work
#print AspisR1.PublicPrimitiveDecoderWork.read_value
#print axioms AspisR1.PublicPrimitiveDecoderWork.read_value
#print AspisR1.PublicPrimitiveDecoderWork.read_work
#print axioms AspisR1.PublicPrimitiveDecoderWork.read_work
#print R0P.asset_selected_iff
#print axioms R0P.asset_selected_iff
#print R0P.asset_selected_add_iff
#print axioms R0P.asset_selected_add_iff
#print R0P.asset_holds_iff
#print axioms R0P.asset_holds_iff
#print R0P.pack4_eq_zero_iff
#print axioms R0P.pack4_eq_zero_iff
#print R0P.occupancy_lanes_zero_iff
#print axioms R0P.occupancy_lanes_zero_iff
#print R0P.occupancy_holds_iff
#print axioms R0P.occupancy_holds_iff
#print R0P.g2_fold_add
#print axioms R0P.g2_fold_add
#print R0P.g2_high_row
#print axioms R0P.g2_high_row
#print R0P.g2_low_row
#print axioms R0P.g2_low_row
#print R0P.g2_sum_high_row
#print axioms R0P.g2_sum_high_row
#print R0P.path_selector_row
#print axioms R0P.path_selector_row
#print R0P.path_holds_iff
#print axioms R0P.path_holds_iff
#print R0P.positive_claim_indices
#print axioms R0P.positive_claim_indices
#print R0P.positive_family_row_claims
#print axioms R0P.positive_family_row_claims
#print R0P.positive_holds_iff
#print axioms R0P.positive_holds_iff
#print R0P.bit_cases
#print axioms R0P.bit_cases
#print R0P.rec10_nat
#print axioms R0P.rec10_nat
#print R0P.value_nat
#print axioms R0P.value_nat
#print R0P.valueRow_nat
#print axioms R0P.valueRow_nat
#print R0P.positivity
#print axioms R0P.positivity
#print R0P.value_reconstruct10_eq
#print axioms R0P.value_reconstruct10_eq
#print R0P.value_bit_iff
#print axioms R0P.value_bit_iff
#print R0P.value_range_zero_iff
#print axioms R0P.value_range_zero_iff
#print R0P.value_range_selector
#print axioms R0P.value_range_selector
#print R0P.value_holds_rows_iff
#print axioms R0P.value_holds_rows_iff
#print R0P.value_holds_iff
#print axioms R0P.value_holds_iff
#print AspisR1.PublicSourceRawMap.rawField_canonical
#print axioms AspisR1.PublicSourceRawMap.rawField_canonical
#print AspisR1.PublicSourceRawMap.rawField_mapField
#print axioms AspisR1.PublicSourceRawMap.rawField_mapField
#print AspisR1.PublicSourceRawMap.rawField_zero
#print axioms AspisR1.PublicSourceRawMap.rawField_zero
#print AspisR1.PublicSourceRawMap.mapField_ne_zero
#print axioms AspisR1.PublicSourceRawMap.mapField_ne_zero
#print AspisR1.PublicSourceRawMap.rawDigest_map
#print axioms AspisR1.PublicSourceRawMap.rawDigest_map
#print AspisR1.PublicSourceRawMap.rawFrontier_map
#print axioms AspisR1.PublicSourceRawMap.rawFrontier_map
#print AspisR1.PublicSourceRawMap.rawCommon_mapCommon
#print axioms AspisR1.PublicSourceRawMap.rawCommon_mapCommon
#print AspisR1.PublicSourceRawMap.rawPublic_mapPublic
#print axioms AspisR1.PublicSourceRawMap.rawPublic_mapPublic
#print AspisR1.PublicSourceRawMap.toWire_reifies
#print axioms AspisR1.PublicSourceRawMap.toWire_reifies
#print AspisR1.PublicSourceRawMap.wordBytes_rawField
#print axioms AspisR1.PublicSourceRawMap.wordBytes_rawField
#print AspisR1.PublicSourceRawMap.fields_rawFields
#print axioms AspisR1.PublicSourceRawMap.fields_rawFields
#print AspisR1.PublicSourceRawMap.fields_rawField
#print axioms AspisR1.PublicSourceRawMap.fields_rawField
#print AspisR1.PublicSourceRawMap.digestBytes_rawDigest
#print axioms AspisR1.PublicSourceRawMap.digestBytes_rawDigest
#print AspisR1.PublicSourceRawMap.digests_rawDigests
#print axioms AspisR1.PublicSourceRawMap.digests_rawDigests
#print AspisR1.PublicSourceRawMap.frontierBytes_rawFrontier
#print axioms AspisR1.PublicSourceRawMap.frontierBytes_rawFrontier
#print AspisR1.PublicSourceRawMap.header_rawCommon
#print axioms AspisR1.PublicSourceRawMap.header_rawCommon
#print AspisR1.PublicSourceRawMap.afterBytes_rawCommon
#print axioms AspisR1.PublicSourceRawMap.afterBytes_rawCommon
#print AspisR1.PublicSourceRawMap.changeBytes_rawCommon
#print axioms AspisR1.PublicSourceRawMap.changeBytes_rawCommon
#print AspisR1.PublicSourceRawMap.serialize_rawPublic
#print axioms AspisR1.PublicSourceRawMap.serialize_rawPublic
#print AspisR1.PublicSourceRawMap.serialize_of_toWire
#print axioms AspisR1.PublicSourceRawMap.serialize_of_toWire
#print AspisR1.PublicSourceRawMap.mapPublic_canonical
#print axioms AspisR1.PublicSourceRawMap.mapPublic_canonical
#print AspisR1.PublicSourceRawMap.mapped_canonical
#print axioms AspisR1.PublicSourceRawMap.mapped_canonical
#print AspisR1.PublicSourceRawMap.nonzero_of_payment_guard
#print axioms AspisR1.PublicSourceRawMap.nonzero_of_payment_guard
#print AspisR1.PublicSourceRawMap.encode_of_serialize
#print axioms AspisR1.PublicSourceRawMap.encode_of_serialize
#print AspisR1.PublicSourceRawMap.decode_of_serialize
#print axioms AspisR1.PublicSourceRawMap.decode_of_serialize
#print AspisR1.TraceValueDecode.decode_of_values
#print axioms AspisR1.TraceValueDecode.decode_of_values
#print AspisR1.BinLeafLengthWork.lengthWork_exact
#print axioms AspisR1.BinLeafLengthWork.lengthWork_exact
#print AspisR1.BinLeafLengthWork.parse_value
#print axioms AspisR1.BinLeafLengthWork.parse_value
#print AspisR1.BinLeafLengthWork.parse_replicate_work
#print axioms AspisR1.BinLeafLengthWork.parse_replicate_work
#print AspisR1.BinLeafLengthWork.singleton_unbounded
#print axioms AspisR1.BinLeafLengthWork.singleton_unbounded
#print AspisR1.BinLeafLengthWork.no_entry_count_bound
#print axioms AspisR1.BinLeafLengthWork.no_entry_count_bound
#print AspisR1.BinLeafBoundedLength.test_value
#print axioms AspisR1.BinLeafBoundedLength.test_value
#print AspisR1.BinLeafBoundedLength.test_cost
#print axioms AspisR1.BinLeafBoundedLength.test_cost
#print AspisR1.BinLeafBoundedLength.parse_value
#print axioms AspisR1.BinLeafBoundedLength.parse_value
#print AspisR1.BinLeafBoundedLength.parse_length_test_cost
#print axioms AspisR1.BinLeafBoundedLength.parse_length_test_cost
#print AspisR1.BinLeafListWork.drop_value
#print axioms AspisR1.BinLeafListWork.drop_value
#print AspisR1.BinLeafListWork.drop_work
#print axioms AspisR1.BinLeafListWork.drop_work
#print AspisR1.BinLeafListWork.take_value
#print axioms AspisR1.BinLeafListWork.take_value
#print AspisR1.BinLeafListWork.take_work
#print axioms AspisR1.BinLeafListWork.take_work
#print AspisR1.BinLeafListWork.append_value
#print axioms AspisR1.BinLeafListWork.append_value
#print AspisR1.BinLeafListWork.append_work
#print axioms AspisR1.BinLeafListWork.append_work
#print AspisR1.BinLeafListWork.equal_value
#print axioms AspisR1.BinLeafListWork.equal_value
#print AspisR1.BinLeafListWork.equal_work
#print axioms AspisR1.BinLeafListWork.equal_work
#print AspisR1.BinLeafListWork.parse_value
#print axioms AspisR1.BinLeafListWork.parse_value
#print AspisR1.BinLeafListWork.parse_work
#print axioms AspisR1.BinLeafListWork.parse_work
#print AspisR1.FixedWidthDecoderWork.value
#print axioms AspisR1.FixedWidthDecoderWork.value
#print AspisR1.FixedWidthDecoderWork.work
#print axioms AspisR1.FixedWidthDecoderWork.work
#print AspisR1.BindRawDecodeCounterexample.serialize_success
#print axioms AspisR1.BindRawDecodeCounterexample.serialize_success
#print AspisR1.BindRawDecodeCounterexample.nonzero
#print axioms AspisR1.BindRawDecodeCounterexample.nonzero
#print AspisR1.BindRawDecodeCounterexample.decode_rejects
#print axioms AspisR1.BindRawDecodeCounterexample.decode_rejects
#print AspisR1.BindRawDecodeCounterexample.no_decoded_wire
#print axioms AspisR1.BindRawDecodeCounterexample.no_decoded_wire
#print AspisR1.BindRecordedGates.transfer.anchor_bytes
#print axioms AspisR1.BindRecordedGates.transfer.anchor_bytes
#print AspisR1.BindRecordedGates.transfer.nullifier_bytes
#print axioms AspisR1.BindRecordedGates.transfer.nullifier_bytes
#print AspisR1.BindRecordedGates.transfer.change_bytes
#print axioms AspisR1.BindRecordedGates.transfer.change_bytes
#print AspisR1.BindRecordedGates.transfer.recipient_bytes
#print axioms AspisR1.BindRecordedGates.transfer.recipient_bytes
#print AspisR1.BindRecordedGates.transfer.next_root_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_root_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier0_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier0_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier1_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier1_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier2_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier2_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier3_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier3_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier4_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier4_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier5_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier5_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier6_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier6_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier7_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier7_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier8_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier8_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier9_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier9_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier10_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier10_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier11_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier11_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier12_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier12_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier13_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier13_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier14_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier14_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier15_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier15_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier16_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier16_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier17_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier17_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier18_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier18_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier19_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier19_bytes
#print AspisR1.BindRecordedGates.transfer.snapshot_frontier_bytes
#print axioms AspisR1.BindRecordedGates.transfer.snapshot_frontier_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier0_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier0_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier1_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier1_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier2_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier2_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier3_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier3_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier4_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier4_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier5_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier5_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier6_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier6_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier7_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier7_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier8_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier8_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier9_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier9_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier10_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier10_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier11_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier11_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier12_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier12_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier13_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier13_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier14_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier14_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier15_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier15_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier16_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier16_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier17_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier17_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier18_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier18_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier19_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier19_bytes
#print AspisR1.BindRecordedGates.transfer.next_frontier_bytes
#print axioms AspisR1.BindRecordedGates.transfer.next_frontier_bytes
#print AspisR1.BindRecordedGates.transfer.asset_bytes
#print axioms AspisR1.BindRecordedGates.transfer.asset_bytes
#print AspisR1.BindRecordedGates.transfer.index_bytes
#print axioms AspisR1.BindRecordedGates.transfer.index_bytes
#print AspisR1.BindRecordedGates.transfer.encoded_recorded
#print axioms AspisR1.BindRecordedGates.transfer.encoded_recorded
#print AspisR1.BindRecordedGates.transfer.canonical
#print axioms AspisR1.BindRecordedGates.transfer.canonical
#print AspisR1.BindRecordedGates.transfer.accepted
#print axioms AspisR1.BindRecordedGates.transfer.accepted
#print AspisR1.BindRecordedGates.transfer.binding
#print axioms AspisR1.BindRecordedGates.transfer.binding
#print AspisR1.BindRecordedGates.withdrawal.anchor_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.anchor_bytes
#print AspisR1.BindRecordedGates.withdrawal.nullifier_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.nullifier_bytes
#print AspisR1.BindRecordedGates.withdrawal.change_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.change_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_root_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_root_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19_bytes
#print AspisR1.BindRecordedGates.withdrawal.snapshot_frontier_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.snapshot_frontier_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier0_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier0_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier1_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier1_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier2_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier2_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier3_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier3_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier4_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier4_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier5_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier5_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier6_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier6_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier7_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier7_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier8_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier8_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier9_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier9_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier10_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier10_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier11_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier11_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier12_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier12_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier13_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier13_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier14_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier14_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier15_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier15_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier16_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier16_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier17_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier17_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier18_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier18_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier19_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier19_bytes
#print AspisR1.BindRecordedGates.withdrawal.next_frontier_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.next_frontier_bytes
#print AspisR1.BindRecordedGates.withdrawal.asset_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.asset_bytes
#print AspisR1.BindRecordedGates.withdrawal.amount_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.amount_bytes
#print AspisR1.BindRecordedGates.withdrawal.index_bytes
#print axioms AspisR1.BindRecordedGates.withdrawal.index_bytes
#print AspisR1.BindRecordedGates.withdrawal.encoded_recorded
#print axioms AspisR1.BindRecordedGates.withdrawal.encoded_recorded
#print AspisR1.BindRecordedGates.withdrawal.canonical
#print axioms AspisR1.BindRecordedGates.withdrawal.canonical
#print AspisR1.BindRecordedGates.withdrawal.accepted
#print axioms AspisR1.BindRecordedGates.withdrawal.accepted
#print AspisR1.BindRecordedGates.withdrawal.binding
#print axioms AspisR1.BindRecordedGates.withdrawal.binding
#print AspisR1.BindRecordedTeeth.readDigest_append
#print axioms AspisR1.BindRecordedTeeth.readDigest_append
#print AspisR1.BindRecordedTeeth.readField_append
#print axioms AspisR1.BindRecordedTeeth.readField_append
#print AspisR1.BindRecordedTeeth.readIndex_append
#print axioms AspisR1.BindRecordedTeeth.readIndex_append
#print AspisR1.BindRecordedTeeth.readFrontier_append
#print axioms AspisR1.BindRecordedTeeth.readFrontier_append
#print AspisR1.BindRecordedTeeth.readBytes32_append
#print axioms AspisR1.BindRecordedTeeth.readBytes32_append
#print AspisR1.BindRecordedTeeth.decodeAfter_bad_tag
#print axioms AspisR1.BindRecordedTeeth.decodeAfter_bad_tag
#print AspisR1.BindRecordedTeeth.bad_tag_full
#print axioms AspisR1.BindRecordedTeeth.bad_tag_full
#print AspisR1.BindRecordedTeeth.trailing_wire
#print axioms AspisR1.BindRecordedTeeth.trailing_wire
#print AspisR1.BindRecordedTeeth.transfer.appended_rejected
#print axioms AspisR1.BindRecordedTeeth.transfer.appended_rejected
#print AspisR1.BindRecordedTeeth.transfer.prefix_recorded
#print axioms AspisR1.BindRecordedTeeth.transfer.prefix_recorded
#print AspisR1.BindRecordedTeeth.transfer.bad_tag_rejected
#print axioms AspisR1.BindRecordedTeeth.transfer.bad_tag_rejected
#print AspisR1.BindRecordedTeeth.transfer.destination_added_rejected
#print axioms AspisR1.BindRecordedTeeth.transfer.destination_added_rejected
#print AspisR1.BindRecordedTeeth.withdrawal.appended_rejected
#print axioms AspisR1.BindRecordedTeeth.withdrawal.appended_rejected
#print AspisR1.BindRecordedTeeth.withdrawal.prefix_recorded
#print axioms AspisR1.BindRecordedTeeth.withdrawal.prefix_recorded
#print AspisR1.BindRecordedTeeth.withdrawal.bad_tag_rejected
#print axioms AspisR1.BindRecordedTeeth.withdrawal.bad_tag_rejected
#print AspisR1.BindRecordedTeeth.withdrawal.destination_removed_rejected
#print axioms AspisR1.BindRecordedTeeth.withdrawal.destination_removed_rejected
#print AspisR1.PublicSourceRawSuccess.fields_success
#print axioms AspisR1.PublicSourceRawSuccess.fields_success
#print AspisR1.PublicSourceRawSuccess.digestBytes_success
#print axioms AspisR1.PublicSourceRawSuccess.digestBytes_success
#print AspisR1.PublicSourceRawSuccess.digests_success
#print axioms AspisR1.PublicSourceRawSuccess.digests_success
#print AspisR1.PublicSourceRawSuccess.frontierBytes_success
#print axioms AspisR1.PublicSourceRawSuccess.frontierBytes_success
#print AspisR1.PublicSourceRawSuccess.header_success
#print axioms AspisR1.PublicSourceRawSuccess.header_success
#print AspisR1.PublicSourceRawSuccess.afterBytes_success
#print axioms AspisR1.PublicSourceRawSuccess.afterBytes_success
#print AspisR1.PublicSourceRawSuccess.serialize_success_canonical
#print axioms AspisR1.PublicSourceRawSuccess.serialize_success_canonical
#print AspisR1.PublicSourceRawSuccess.toWire_of_serialize
#print axioms AspisR1.PublicSourceRawSuccess.toWire_of_serialize
#print AspisR1.PublicRawCoreAgreement.wordByte_eq
#print axioms AspisR1.PublicRawCoreAgreement.wordByte_eq
#print AspisR1.PublicRawCoreAgreement.wordBytes_eq
#print axioms AspisR1.PublicRawCoreAgreement.wordBytes_eq
#print AspisR1.PublicRawCoreAgreement.indexBytes_eq
#print axioms AspisR1.PublicRawCoreAgreement.indexBytes_eq
#print AspisR1.PublicRawCoreAgreement.canonical_iff
#print axioms AspisR1.PublicRawCoreAgreement.canonical_iff
#print AspisR1.PublicRawCoreAgreement.fields_canonical
#print axioms AspisR1.PublicRawCoreAgreement.fields_canonical
#print AspisR1.PublicRawCoreAgreement.digest_canonical
#print axioms AspisR1.PublicRawCoreAgreement.digest_canonical
#print AspisR1.PublicRawCoreAgreement.digests_canonical
#print axioms AspisR1.PublicRawCoreAgreement.digests_canonical
#print AspisR1.PublicRawCoreAgreement.frontier_canonical
#print axioms AspisR1.PublicRawCoreAgreement.frontier_canonical
#print AspisR1.PublicRawCoreAgreement.header_canonical
#print axioms AspisR1.PublicRawCoreAgreement.header_canonical
#print AspisR1.PublicRawCoreAgreement.after_canonical
#print axioms AspisR1.PublicRawCoreAgreement.after_canonical
#print AspisR1.PublicRawCoreAgreement.serialize_canonical
#print axioms AspisR1.PublicRawCoreAgreement.serialize_canonical
#print AspisR1.PublicRawCoreAgreement.serialize_eq
#print axioms AspisR1.PublicRawCoreAgreement.serialize_eq
#print AspisR1.PublicRawCoreAgreement.toCore_fromCore
#print axioms AspisR1.PublicRawCoreAgreement.toCore_fromCore
#print AspisR1.PublicRawCoreAgreement.serialize_fromCore
#print axioms AspisR1.PublicRawCoreAgreement.serialize_fromCore
#print AspisR1.PublicRawCoreAgreement.mapped_of_core_success
#print axioms AspisR1.PublicRawCoreAgreement.mapped_of_core_success
#print AspisR1.SpendDataMap.mapPublic_binding
#print axioms AspisR1.SpendDataMap.mapPublic_binding
#print AspisR1.SpendDataMap.witness_id
#print axioms AspisR1.SpendDataMap.witness_id
#print AspisR1.SpendDataMap.witness_comp
#print axioms AspisR1.SpendDataMap.witness_comp
#print AspisR1.SpendDataMap.mapPublic_id
#print axioms AspisR1.SpendDataMap.mapPublic_id
#print AspisR1.SpendDataMap.mapPublic_comp
#print axioms AspisR1.SpendDataMap.mapPublic_comp
#print AspisR1.PublicRawAmountGuard.nonzero_of_payment_guard
#print axioms AspisR1.PublicRawAmountGuard.nonzero_of_payment_guard
#print AspisR1.SpendRelationMap.canonical_map_iff
#print axioms AspisR1.SpendRelationMap.canonical_map_iff
#print AspisR1.SpendRelationMap.rspend_map_iff
#print axioms AspisR1.SpendRelationMap.rspend_map_iff

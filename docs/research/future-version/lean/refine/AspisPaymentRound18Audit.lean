import AspisPaymentAfterstateInverse
import AspisPaymentAfterstateValidation
import AspisPaymentAfterstateWire
import AspisPaymentCodecTransport
import AspisPaymentCommonAgreement
import AspisPaymentDigestAgreement
import AspisPaymentDigestImage
import AspisPaymentFrontierCanonical
import AspisPaymentFrontierDecodeStep
import AspisPaymentFrontierImage
import AspisPaymentFrontierInverse
import AspisPaymentFrontierNative
import AspisPaymentFrontierReadback
import AspisPaymentFrontierStep
import AspisPaymentPublicAgreement
import AspisPaymentRegistryJoin
import AspisPaymentRegistryRead
import AspisPaymentRequestAgreement
import AspisPaymentResultAgreement
import AspisPaymentResultValidation
import AspisPaymentResultWire
import AspisPaymentTreeDigest
import AspisPaymentValidationAgreement
import contracts.CoreOptionResultCombinators_poolResultOk

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @AspisRefine.Payment.Codecs.pool_afterstate_bytes
#print axioms AspisRefine.Payment.Codecs.pool_afterstate_bytes
#check @AspisRefine.Payment.Codecs.afterstate_wire_slice
#print axioms AspisRefine.Payment.Codecs.afterstate_wire_slice
#check @AspisRefine.Payment.Codecs.afterstate_wire_byte
#print axioms AspisRefine.Payment.Codecs.afterstate_wire_byte
#check @AspisRefine.Payment.Codecs.afterstate_decode_wire
#print axioms AspisRefine.Payment.Codecs.afterstate_decode_wire
#check @AspisRefine.Payment.Codecs.tree_digest_agreement
#print axioms AspisRefine.Payment.Codecs.tree_digest_agreement
#check @AspisRefine.Payment.Codecs.pair_capacity_agreement
#print axioms AspisRefine.Payment.Codecs.pair_capacity_agreement
#check @AspisRefine.Payment.Codecs.pool_frontier_validation_complete
#print axioms AspisRefine.Payment.Codecs.pool_frontier_validation_complete
#check @AspisRefine.Payment.Codecs.afterstate_validation_transport
#print axioms AspisRefine.Payment.Codecs.afterstate_validation_transport
#check @AspisRefine.Payment.Codecs.afterstate_encode_validated
#print axioms AspisRefine.Payment.Codecs.afterstate_encode_validated
#check @AspisRefine.Payment.Codecs.afterstate_encode_wire
#print axioms AspisRefine.Payment.Codecs.afterstate_encode_wire
#check @AspisRefine.Payment.Codecs.mapOuter_bind
#print axioms AspisRefine.Payment.Codecs.mapOuter_bind
#check @AspisRefine.Payment.Codecs.bind_mapOuter
#print axioms AspisRefine.Payment.Codecs.bind_mapOuter
#check @AspisRefine.Payment.Codecs.mapOuter_ok
#print axioms AspisRefine.Payment.Codecs.mapOuter_ok
#check @AspisRefine.Payment.Codecs.mapDecoded_outer
#print axioms AspisRefine.Payment.Codecs.mapDecoded_outer
#check @AspisRefine.Payment.Codecs.bind_same
#print axioms AspisRefine.Payment.Codecs.bind_same
#check @AspisRefine.Payment.Codecs.transfer_discriminant_agreement
#print axioms AspisRefine.Payment.Codecs.transfer_discriminant_agreement
#check @AspisRefine.Payment.Codecs.withdrawal_discriminant_agreement
#print axioms AspisRefine.Payment.Codecs.withdrawal_discriminant_agreement
#check @AspisRefine.Payment.Codecs.payment_header_agreement
#print axioms AspisRefine.Payment.Codecs.payment_header_agreement
#check @AspisRefine.Payment.Codecs.common_read_agreement
#print axioms AspisRefine.Payment.Codecs.common_read_agreement
#check @AspisRefine.Payment.Codecs.field_byte_read_agreement
#print axioms AspisRefine.Payment.Codecs.field_byte_read_agreement
#check @AspisRefine.Payment.Codecs.itree_to_std
#print axioms AspisRefine.Payment.Codecs.itree_to_std
#check @AspisRefine.Payment.Codecs.itree_bind_ok
#print axioms AspisRefine.Payment.Codecs.itree_bind_ok
#check @AspisRefine.Payment.Codecs.mapOuter_itree_bind
#print axioms AspisRefine.Payment.Codecs.mapOuter_itree_bind
#check @AspisRefine.Payment.Codecs.digest_read_agreement
#print axioms AspisRefine.Payment.Codecs.digest_read_agreement
#check @AspisRefine.Payment.Codecs.verifier_digest_image
#print axioms AspisRefine.Payment.Codecs.verifier_digest_image
#check @AspisRefine.Payment.Codecs.frontier_validation_next
#print axioms AspisRefine.Payment.Codecs.frontier_validation_next
#check @AspisRefine.Payment.Codecs.frontier_validation_all
#print axioms AspisRefine.Payment.Codecs.frontier_validation_all
#check @AspisRefine.Payment.Codecs.afterstate_validation_digests
#print axioms AspisRefine.Payment.Codecs.afterstate_validation_digests
#check @AspisRefine.Payment.Codecs.frontier_block_read
#print axioms AspisRefine.Payment.Codecs.frontier_block_read
#check @AspisRefine.Payment.Codecs.afterstate_exact32
#print axioms AspisRefine.Payment.Codecs.afterstate_exact32
#check @AspisRefine.Payment.Codecs.frontier_decode_step
#print axioms AspisRefine.Payment.Codecs.frontier_decode_step
#check @AspisRefine.Payment.Codecs.frontier_encode_image
#print axioms AspisRefine.Payment.Codecs.frontier_encode_image
#check @AspisRefine.Payment.Codecs.frontier_decode_suffix
#print axioms AspisRefine.Payment.Codecs.frontier_decode_suffix
#check @AspisRefine.Payment.Codecs.frontier_decode_image
#print axioms AspisRefine.Payment.Codecs.frontier_decode_image
#check @AspisRefine.Payment.Codecs.frontier_body_agreement
#print axioms AspisRefine.Payment.Codecs.frontier_body_agreement
#check @AspisRefine.Payment.Codecs.frontier_loop_agreement
#print axioms AspisRefine.Payment.Codecs.frontier_loop_agreement
#check @AspisRefine.Payment.Codecs.verifier_frontier_image
#print axioms AspisRefine.Payment.Codecs.verifier_frontier_image
#check @AspisRefine.Payment.Codecs.verifier_frontier_image_native
#print axioms AspisRefine.Payment.Codecs.verifier_frontier_image_native
#check @AspisRefine.Payment.Codecs.frontier_put_get
#print axioms AspisRefine.Payment.Codecs.frontier_put_get
#check @AspisRefine.Payment.Codecs.frontier_put_before
#print axioms AspisRefine.Payment.Codecs.frontier_put_before
#check @AspisRefine.Payment.Codecs.frontier_put_node
#print axioms AspisRefine.Payment.Codecs.frontier_put_node
#check @AspisRefine.Payment.Codecs.frontier_image_prefix
#print axioms AspisRefine.Payment.Codecs.frontier_image_prefix
#check @AspisRefine.Payment.Codecs.frontier_image_node
#print axioms AspisRefine.Payment.Codecs.frontier_image_node
#check @AspisRefine.Payment.Codecs.frontier_image_header_slice
#print axioms AspisRefine.Payment.Codecs.frontier_image_header_slice
#check @AspisRefine.Payment.Codecs.frontier_image_block
#print axioms AspisRefine.Payment.Codecs.frontier_image_block
#check @AspisRefine.Payment.Codecs.frontier_indices
#print axioms AspisRefine.Payment.Codecs.frontier_indices
#check @AspisRefine.Payment.Codecs.frontier_encode_step
#print axioms AspisRefine.Payment.Codecs.frontier_encode_step
#check @AspisRefine.Payment.Codecs.header_PrivateTransfer
#print axioms AspisRefine.Payment.Codecs.header_PrivateTransfer
#check @AspisRefine.Payment.Codecs.header_Withdrawal
#print axioms AspisRefine.Payment.Codecs.header_Withdrawal
#check @AspisRefine.Payment.Codecs.private_transfer_read_agreement
#print axioms AspisRefine.Payment.Codecs.private_transfer_read_agreement
#check @AspisRefine.Payment.Codecs.withdrawal_read_agreement
#print axioms AspisRefine.Payment.Codecs.withdrawal_read_agreement
#check @AspisRefine.Payment.planned_registry_id
#print axioms AspisRefine.Payment.planned_registry_id
#check @AspisRefine.Payment.payment_call_registry_id
#print axioms AspisRefine.Payment.payment_call_registry_id
#check @AspisRefine.Payment.registry_v2_entry_id
#print axioms AspisRefine.Payment.registry_v2_entry_id
#check @AspisRefine.Payment.registry_v2_immutable_field
#print axioms AspisRefine.Payment.registry_v2_immutable_field
#check @AspisRefine.Payment.registry_v2_read
#print axioms AspisRefine.Payment.registry_v2_read
#check @AspisRefine.Payment.registry_selection_read
#print axioms AspisRefine.Payment.registry_selection_read
#check @AspisRefine.Payment.Codecs.transition_read_agreement
#print axioms AspisRefine.Payment.Codecs.transition_read_agreement
#check @AspisRefine.Payment.Codecs.request_read_agreement
#print axioms AspisRefine.Payment.Codecs.request_read_agreement
#check @AspisRefine.Payment.Codecs.request_codec_agreement
#print axioms AspisRefine.Payment.Codecs.request_codec_agreement
#check @AspisRefine.Payment.Codecs.pool_result_bytes
#print axioms AspisRefine.Payment.Codecs.pool_result_bytes
#check @AspisRefine.Payment.Codecs.result_transition_tag
#print axioms AspisRefine.Payment.Codecs.result_transition_tag
#check @AspisRefine.Payment.Codecs.result_decode_wire
#print axioms AspisRefine.Payment.Codecs.result_decode_wire
#check @AspisRefine.Payment.Codecs.result_codec_roundtrip
#print axioms AspisRefine.Payment.Codecs.result_codec_roundtrip
#check @AspisRefine.Payment.Codecs.result_codec_agreement
#print axioms AspisRefine.Payment.Codecs.result_codec_agreement
#check @AspisRefine.Payment.Codecs.account_tree_digest_agreement
#print axioms AspisRefine.Payment.Codecs.account_tree_digest_agreement
#check @AspisRefine.Payment.Codecs.account_digest_agreement
#print axioms AspisRefine.Payment.Codecs.account_digest_agreement
#check @AspisRefine.Payment.Codecs.first_byte_agreement
#print axioms AspisRefine.Payment.Codecs.first_byte_agreement
#check @AspisRefine.Payment.Codecs.output_lane_agreement
#print axioms AspisRefine.Payment.Codecs.output_lane_agreement
#check @AspisRefine.Payment.Codecs.lane_success_canonical
#print axioms AspisRefine.Payment.Codecs.lane_success_canonical
#check @AspisRefine.Payment.Codecs.afterstate_encode_transport
#print axioms AspisRefine.Payment.Codecs.afterstate_encode_transport
#check @AspisRefine.Payment.Codecs.result_validation_bindings
#print axioms AspisRefine.Payment.Codecs.result_validation_bindings
#check @AspisRefine.Payment.Codecs.result_validation_transport
#print axioms AspisRefine.Payment.Codecs.result_validation_transport
#check @AspisRefine.Payment.Codecs.result_encode_validated
#print axioms AspisRefine.Payment.Codecs.result_encode_validated
#check @AspisRefine.Payment.Codecs.result_validation_afterstate
#print axioms AspisRefine.Payment.Codecs.result_validation_afterstate
#check @AspisRefine.Payment.Codecs.result_encode_wire
#print axioms AspisRefine.Payment.Codecs.result_encode_wire
#check @AspisRefine.Payment.Codecs.result_encode_layout
#print axioms AspisRefine.Payment.Codecs.result_encode_layout
#check @AspisRefine.Payment.Codecs.tree_digest_next
#print axioms AspisRefine.Payment.Codecs.tree_digest_next
#check @AspisRefine.Payment.Codecs.tree_digest_pool_canonical
#print axioms AspisRefine.Payment.Codecs.tree_digest_pool_canonical
#check @AspisRefine.Payment.Codecs.digest_canonical_agreement
#print axioms AspisRefine.Payment.Codecs.digest_canonical_agreement
#check @AspisRefine.Payment.Codecs.common_validation_agreement
#print axioms AspisRefine.Payment.Codecs.common_validation_agreement
#check @AspisRefine.Payment.Codecs.transfer_validation_agreement
#print axioms AspisRefine.Payment.Codecs.transfer_validation_agreement
#check @AspisRefine.Payment.Codecs.withdrawal_validation_agreement
#print axioms AspisRefine.Payment.Codecs.withdrawal_validation_agreement

#check @AspisContracts.CoreOptionResultCombinators.poolResultOk
#print axioms AspisContracts.CoreOptionResultCombinators.poolResultOk

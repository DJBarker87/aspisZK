import AspisFinalArithmeticNeeds
import AspisFinalDotPush
import AspisFinalDotRawLoop
import AspisFinalDotReduce
import AspisFinalDotScalar
import AspisFinalDotViews
import AspisFinalEquality
import AspisFinalEqualityAlgebra
import AspisFinalEqualityDigits
import AspisFinalEqualityLoop
import AspisFinalEqualityOuter
import AspisFinalEqualityStage
import AspisFinalEqualityStep
import AspisFinalKOf
import AspisFinalMessage
import AspisFinalMessageAlgebra
import AspisFinalMessageLoop
import AspisFinalMessageRead
import AspisFinalMessageStep
import AspisFinalPairAlgebra
import AspisFinalPairArithmetic
import AspisFinalPairCapture
import AspisFinalPairInner
import AspisFinalPairNoWrap
import AspisFinalPairStep
import AspisFinalPublicDots
import AspisFinalQuery
import AspisFinalQueryBasis
import AspisFinalQueryExtension
import AspisFinalQueryLoop
import AspisFinalQueryModel
import AspisFinalQueryStep
import AspisFinalRange
import AspisFinalRoundScalar
import AspisFinalRoundSchedule
import AspisFinalRoundStep
import AspisFinalRoundUpdate
import AspisFinalRounds
import AspisFinalRoundsAlgebra
import AspisFinalRoundsLoop
import AspisFinalRoundsParse
import AspisSecondFoldAlgebra
import AspisSecondFoldArithmetic
import AspisSecondFoldCubic
import AspisSecondFoldRead
import AspisSecondFoldRecord
import AspisSecondFoldStep


#check @AspisRefine.final_dot_raw_refines
#print axioms AspisRefine.final_dot_raw_refines
#check @AspisRefine.final_dot_push_refines
#print axioms AspisRefine.final_dot_push_refines
#check @AspisRefine.final_dot_raw_step
#print axioms AspisRefine.final_dot_raw_step
#check @AspisRefine.final_dot_raw_loop
#print axioms AspisRefine.final_dot_raw_loop
#check @AspisRefine.final_dot_sub_no_wrap
#print axioms AspisRefine.final_dot_sub_no_wrap
#check @AspisRefine.final_dot_reduce
#print axioms AspisRefine.final_dot_reduce
#check @AspisRefine.final_dot_prime
#print axioms AspisRefine.final_dot_prime
#check @AspisRefine.final_dot_fold
#print axioms AspisRefine.final_dot_fold
#check @AspisRefine.final_dot_add
#print axioms AspisRefine.final_dot_add
#check @AspisRefine.final_dot_checked
#print axioms AspisRefine.final_dot_checked
#check @AspisRefine.final_dot_from_wide
#print axioms AspisRefine.final_dot_from_wide
#check @AspisRefine.final_dot_qm31_of
#print axioms AspisRefine.final_dot_qm31_of
#check @AspisRefine.final_dot_finish
#print axioms AspisRefine.final_dot_finish
#check @AspisRefine.final_dot_new
#print axioms AspisRefine.final_dot_new
#check @AspisRefine.final_equality_tables_refines
#print axioms AspisRefine.final_equality_tables_refines
#check @AspisRefine.final_eqw_map
#print axioms AspisRefine.final_eqw_map
#check @AspisRefine.final_eqw_append
#print axioms AspisRefine.final_eqw_append
#check @AspisRefine.final_eqw_periodic
#print axioms AspisRefine.final_eqw_periodic
#check @AspisRefine.final_eqw_low
#print axioms AspisRefine.final_eqw_low
#check @AspisRefine.final_eqw_high
#print axioms AspisRefine.final_eqw_high
#check @AspisRefine.final_equality_digit
#print axioms AspisRefine.final_equality_digit
#check @AspisRefine.final_equality_digits
#print axioms AspisRefine.final_equality_digits
#check @AspisRefine.final_equality_inner
#print axioms AspisRefine.final_equality_inner
#check @AspisRefine.final_equality_outer
#print axioms AspisRefine.final_equality_outer
#check @AspisRefine.final_equality_stage
#print axioms AspisRefine.final_equality_stage
#check @AspisRefine.final_equality_step
#print axioms AspisRefine.final_equality_step
#check @AspisRefine.final_k_of_refines
#print axioms AspisRefine.final_k_of_refines
#check @AspisRefine.final_message_at_refines
#print axioms AspisRefine.final_message_at_refines
#check @AspisRefine.final_message_at_invalid
#print axioms AspisRefine.final_message_at_invalid
#check @AspisRefine.final_message_at_fold_refines
#print axioms AspisRefine.final_message_at_fold_refines
#check @AspisRefine.final_message_table_fold
#print axioms AspisRefine.final_message_table_fold
#check @AspisRefine.final_message_loop_refines
#print axioms AspisRefine.final_message_loop_refines
#check @AspisRefine.final_message_loop_invalid
#print axioms AspisRefine.final_message_loop_invalid
#check @AspisRefine.final_message_field_read
#print axioms AspisRefine.final_message_field_read
#check @AspisRefine.final_message_field_canonical
#print axioms AspisRefine.final_message_field_canonical
#check @AspisRefine.final_message_field_short
#print axioms AspisRefine.final_message_field_short
#check @AspisRefine.final_message_decode_bound
#print axioms AspisRefine.final_message_decode_bound
#check @AspisRefine.final_message_field_invalid
#print axioms AspisRefine.final_message_field_invalid
#check @AspisRefine.final_message_step
#print axioms AspisRefine.final_message_step
#check @AspisRefine.final_doubled_shift
#print axioms AspisRefine.final_doubled_shift
#check @AspisRefine.final_doubled_next
#print axioms AspisRefine.final_doubled_next
#check @AspisRefine.final_challenge_values
#print axioms AspisRefine.final_challenge_values
#check @AspisRefine.final_pair_product
#print axioms AspisRefine.final_pair_product
#check @AspisRefine.final_u64_zero_add
#print axioms AspisRefine.final_u64_zero_add
#check @AspisRefine.final_pair_limbs_bound
#print axioms AspisRefine.final_pair_limbs_bound
#check @AspisRefine.final_pair_factor_raw_refines
#print axioms AspisRefine.final_pair_factor_raw_refines
#check @AspisRefine.final_pair_widen
#print axioms AspisRefine.final_pair_widen
#check @AspisRefine.final_pair_capture_cell
#print axioms AspisRefine.final_pair_capture_cell
#check @AspisRefine.final_pair_capture
#print axioms AspisRefine.final_pair_capture
#check @AspisRefine.final_two_doubles
#print axioms AspisRefine.final_two_doubles
#check @AspisRefine.final_pair_inner_refines
#print axioms AspisRefine.final_pair_inner_refines
#check @AspisRefine.final_pair_product_bound
#print axioms AspisRefine.final_pair_product_bound
#check @AspisRefine.final_pair_limb_no_wrap
#print axioms AspisRefine.final_pair_limb_no_wrap
#check @AspisRefine.final_line_expanded
#print axioms AspisRefine.final_line_expanded
#check @AspisRefine.final_pair_step
#print axioms AspisRefine.final_pair_step
#check @AspisRefine.final_dot_max_terms
#print axioms AspisRefine.final_dot_max_terms
#check @AspisRefine.final_eby_push_refines
#print axioms AspisRefine.final_eby_push_refines
#check @AspisRefine.final_kby_push_refines
#print axioms AspisRefine.final_kby_push_refines
#check @AspisRefine.final_eby_finish_refines
#print axioms AspisRefine.final_eby_finish_refines
#check @AspisRefine.final_kby_finish_refines
#print axioms AspisRefine.final_kby_finish_refines
#check @AspisRefine.final_eby_new
#print axioms AspisRefine.final_eby_new
#check @AspisRefine.final_kby_new
#print axioms AspisRefine.final_kby_new
#check @AspisRefine.final_eby_full_reject
#print axioms AspisRefine.final_eby_full_reject
#check @AspisRefine.final_kby_full_reject
#print axioms AspisRefine.final_kby_full_reject
#check @AspisRefine.final_query_weight_refines
#print axioms AspisRefine.final_query_weight_refines
#check @AspisRefine.final_natural_basis_bits
#print axioms AspisRefine.final_natural_basis_bits
#check @AspisRefine.final_query_node
#print axioms AspisRefine.final_query_node
#check @AspisRefine.final_query_basis_bitProd
#print axioms AspisRefine.final_query_basis_bitProd
#check @AspisRefine.final_bitProd_map
#print axioms AspisRefine.final_bitProd_map
#check @AspisRefine.final_pair_expansion
#print axioms AspisRefine.final_pair_expansion
#check @AspisRefine.final_query_weight_extension
#print axioms AspisRefine.final_query_weight_extension
#check @AspisRefine.final_query_loop_refines
#print axioms AspisRefine.final_query_loop_refines
#check @AspisRefine.final_doubled_map
#print axioms AspisRefine.final_doubled_map
#check @AspisRefine.final_factors_map
#print axioms AspisRefine.final_factors_map
#check @AspisRefine.final_query_product_map
#print axioms AspisRefine.final_query_product_map
#check @AspisRefine.final_query_weight_model
#print axioms AspisRefine.final_query_weight_model
#check @AspisRefine.final_query_geometry_fold_refines
#print axioms AspisRefine.final_query_geometry_fold_refines
#check @AspisRefine.final_query_step
#print axioms AspisRefine.final_query_step
#check @AspisRefine.Final.result_of_spec
#print axioms AspisRefine.Final.result_of_spec
#check @AspisRefine.Final.range_next_some
#print axioms AspisRefine.Final.range_next_some
#check @AspisRefine.Final.range_next_none
#print axioms AspisRefine.Final.range_next_none
#check @AspisRefine.final_round_scalar_refines
#print axioms AspisRefine.final_round_scalar_refines
#check @AspisRefine.final_round_pair_reads
#print axioms AspisRefine.final_round_pair_reads
#check @AspisRefine.final_round_row
#print axioms AspisRefine.final_round_row
#check @AspisRefine.final_round_schedule_length
#print axioms AspisRefine.final_round_schedule_length
#check @AspisRefine.final_round_read_canon
#print axioms AspisRefine.final_round_read_canon
#check @AspisRefine.final_round_success
#print axioms AspisRefine.final_round_success
#check @AspisRefine.final_round_update_refines
#print axioms AspisRefine.final_round_update_refines
#check @AspisRefine.final_rounds_refines
#print axioms AspisRefine.final_rounds_refines
#check @AspisRefine.final_round_horner_next
#print axioms AspisRefine.final_round_horner_next
#check @AspisRefine.final_rounds_horner_claim
#print axioms AspisRefine.final_rounds_horner_claim
#check @AspisRefine.final_rounds_loop_refines
#print axioms AspisRefine.final_rounds_loop_refines
#check @AspisRefine.final_round_offsets
#print axioms AspisRefine.final_round_offsets
#check @AspisRefine.final_round_tag_no_wrap
#print axioms AspisRefine.final_round_tag_no_wrap
#check @AspisRefine.final_round_short
#print axioms AspisRefine.final_round_short
#check @AspisRefine.final_round_bad_c0
#print axioms AspisRefine.final_round_bad_c0
#check @AspisRefine.final_round_bad_c2
#print axioms AspisRefine.final_round_bad_c2
#check @AspisRefine.final_shared_radix4
#print axioms AspisRefine.final_shared_radix4
#check @AspisRefine.final_shared_model_geometry
#print axioms AspisRefine.final_shared_model_geometry
#check @AspisRefine.final_cubic_sum
#print axioms AspisRefine.final_cubic_sum
#check @AspisRefine.final_curve_cubic
#print axioms AspisRefine.final_curve_cubic
#check @AspisRefine.final_rhs2_channel_dots
#print axioms AspisRefine.final_rhs2_channel_dots
#check @AspisRefine.final_second_arithmetic
#print axioms AspisRefine.final_second_arithmetic
#check @AspisRefine.final_second_raw_scaled
#print axioms AspisRefine.final_second_raw_scaled
#check @AspisRefine.final_cubic_refines
#print axioms AspisRefine.final_cubic_refines
#check @AspisRefine.final_second_leaf_slice
#print axioms AspisRefine.final_second_leaf_slice
#check @AspisRefine.final_second_values_read
#print axioms AspisRefine.final_second_values_read
#check @AspisRefine.final_opening_size
#print axioms AspisRefine.final_opening_size
#check @AspisRefine.final_second_record_indices
#print axioms AspisRefine.final_second_record_indices
#check @AspisRefine.final_second_record_slice
#print axioms AspisRefine.final_second_record_slice
#check @AspisRefine.final_second_step
#print axioms AspisRefine.final_second_step

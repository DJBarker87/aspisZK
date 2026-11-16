import AspisCanonicalQRawRefine
import AspisChannelAccumulateRefine
import AspisChannelExecute
import AspisChannelReconstructRefine
import AspisDotDomainRefine
import AspisDotLengthFinding
import AspisM31DotGroupsRefine
import AspisM31DotRangeRefine
import AspisM31DotSevenRefine
import AspisM31DotStepRefine
import AspisM31SmallDotRefine
import AspisPackKernelRefine
import AspisPackRefine
import AspisPreparedChannelRefine
import AspisPreparedDotRefine
import AspisPreparedInvariantRefine
import AspisSmallDotRefine
import AspisWideArithmeticRefine
import AspisWideEqualityRefine
import AspisWideLimbsRefine
import AspisWideViewsRefine

namespace AspisRefine
#print axioms canonical_q_raw_refines
#print axioms channel_add_product_value
#print axioms qm31_accumulate_channels_refines
#print axioms range_three_next0
#print axioms range_three_next1
#print axioms range_three_next2
#print axioms range_three_next3
#print axioms channel_row0_exec
#print axioms channel_row1_exec
#print axioms channel_row2_exec
#print axioms channel_sweep_exec
#print axioms array_three_third
#print axioms channel_cm_reconstruct_refines
#print axioms channel_qm_reconstruct_refines
#print axioms qm31_m31_dot_length_mismatch
#print axioms dot_start_guard_insufficient
#print axioms dot_outer_accumulator_overflow_witness
#print axioms dot_outer_wrapping_add_witness
#print axioms dot_outer_add_value
#print axioms qm31_dot_reduce_group
#print axioms dot7_iter_next0
#print axioms dot7_iter_next4
#print axioms dot7_iter_next7
#print axioms range_next_successor
#print axioms range_4_next0
#print axioms range_4_next1
#print axioms range_4_next2
#print axioms range_4_next3
#print axioms range_4_next4
#print axioms range_7_next0
#print axioms range_7_next1
#print axioms range_7_next2
#print axioms range_7_next3
#print axioms range_7_next4
#print axioms range_7_next5
#print axioms range_7_next6
#print axioms range_7_next7
#print axioms qm31_dot_range_raw_step
#print axioms qm31_m31_dot7_refines
#print axioms qm31_dot_raw_step
#print axioms qm31_dot_finish
#print axioms qm31_m31_dot0_refines
#print axioms qm31_m31_dot1_refines
#print axioms qm31_m31_dot2_refines
#print axioms qm31_m31_dot3_refines
#print axioms qm31_m31_dot4_refines
#print axioms pack4Kernel_refines
#print axioms pack_source_factor
#print axioms pack_prefix_exact
#print axioms qm31_pack_base4_refines
#print axioms qm31_pack_base4_too_long
#print axioms prepared_invariant_unique
#print axioms prepared_invariant_new
#print axioms prepared_new_establishes
#print axioms prepared_channel_loop_eq
#print axioms prepared_channel_sweep_eq
#print axioms prepared_dot_accumulate_eq
#print axioms qm31_sum_products3_prepared_refines
#print axioms prepared_new_invariant
#print axioms prepared_mul_invariant_refines
#print axioms usize_small_add_one
#print axioms qm31_sum_products2_refines
#print axioms qm31_sum_products3_refines
#print axioms qm31_sum_products4_refines
#print axioms wide_canonical_limb
#print axioms wide_canonical_qm31
#print axioms wide_new_refines
#print axioms wide_from_qm31_refines
#print axioms wide_add_refines
#print axioms wide_sub_refines
#print axioms wide_mul_u_refines
#print axioms wide_mul_refines
#print axioms wide_mul_qm31_refines
#print axioms wide_mul_m31_refines
#print axioms absCM31_injective_on
#print axioms absQM31_injective_on
#print axioms absE_injective_on
#print axioms wide_clone_refines
#print axioms wide_equality_refines
#print axioms wide_to_limbs_exact
#print axioms wide_from_limbs_exact
#print axioms wide_from_limbs_refines
#print axioms wide_coordinates_refine
#print axioms array_eight_representation
#print axioms wide_from_limbs_total
#print axioms wide_to_limbs_refines
end AspisRefine

/- Final source-hygiene pass: the empty-dot declaration's trailing space was removed.
   The seven-term dot's terminal blank line is also normalized.
   Changed modules are recompiled before this final import/axioms receipt. -/

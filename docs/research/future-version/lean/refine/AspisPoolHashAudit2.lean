import AspisPoolHashAbsorb2
import AspisPoolHashDepositLane2
import AspisPoolHashDigestEncoding2
import AspisPoolHashEmptyRoots2
import AspisPoolHashEmptyShapeFinding2
import AspisPoolHashFields2
import AspisPoolHashNote2
import AspisPoolHashRequestDecode2
import AspisPoolHashRequestFinding2
import AspisPoolHashRequestWire2
import AspisPoolHashRootAppendBytes2
import AspisPoolHashRootLocation2
import AspisPoolHashSingleOutput2
import AspisPoolHashSponge2
import AspisPoolHashTreeLoops2
import AspisPoolHashTreeParent2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open AspisRefine.BorrowFix12

/-- Seven unchanged closed targets; the permutation is reused from round 1. -/
theorem closed_targets2 : TreeParentGoal12 ∧ EmptyRootsGoal12 ∧ SingleOutputGoal12 ∧
    DepositLaneGoal12 ∧ DigestEncodingGoal12 ∧ RootLocationGoal12 ∧ RootAppendBytesGoal12 :=
  ⟨tree_parent_success,empty_roots_success,single_output_success,deposit_lane_success,
    digest_encoding_success,root_location_success,root_append_bytes_success⟩

/-- Both results are conditional on an unadopted proposition. -/
theorem conditional_on_unadopted_targets2 : HashFieldsGoal12 ∧ NoteCommitmentGoal12 :=
  ⟨hash_fields_success,note_commitment_success⟩

#print axioms absorb_loop
#print axioms absorb_slice
#print axioms deposit_lane_success
#print axioms digest_encoding_success
#print axioms nodeListCanon_mem
#print axioms empty_data_canonical
#print axioms node_index
#print axioms empty_roots_spec
#print axioms empty_roots_success
#print axioms one_canonical2
#print axioms zero_ne_one2
#print axioms canonical_table_does_not_imply_first_step2
#print axioms canon_set
#print axioms hash_fields_spec
#print axioms hash_fields_success_weaker
#print axioms hash_fields_success
#print axioms append_digest_spec
#print axioms note_commitment_success_weaker
#print axioms note_commitment_success
#print axioms value_limit2
#print axioms checked_add_small2
#print axioms instruction_max2
#print axioms payment_check2
#print axioms decode_encoded2
#print axioms shared_array_slice2
#print axioms request_decode_cases2
#print axioms request_corrected_success2
#print axioms request_exact_amount_domain2
#print axioms request_counterexample2
#print axioms request_goal_false2
#print axioms request_wire_length2
#print axioms request_bytes_returns2
#print axioms request_wire_parts2
#print axioms root_append_bytes_success
#print axioms root_capacity
#print axioms root_location_success
#print axioms canonical_loop
#print axioms canonical_check
#print axioms profile_canonical_check
#print axioms zero_canonical
#print axioms single_validate
#print axioms single_output_success
#print axioms sponge_loop
#print axioms parent_step
#print axioms nodes_update
#print axioms carry_loop
#print axioms reconstruct_loop
#print axioms canon_setSlice
#print axioms small_sub
#print axioms permutation_step
#print axioms compress_spec
#print axioms tree_parent_success
#print axioms AspisContracts.CoreSliceIteratorModel.full_implies_eight2
#print axioms closed_targets2
#print axioms conditional_on_unadopted_targets2
end AspisRefine.PoolHash2
end

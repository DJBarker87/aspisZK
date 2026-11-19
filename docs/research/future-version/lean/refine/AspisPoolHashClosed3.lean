import AspisPoolHashAppendDomain3
import AspisPoolHashTreeAppend3
import AspisPoolHashPrepare3
import AspisPoolHashLane3
import AspisPoolHashAudit3
import AspisPoolHashAudit2

/-! Final computation-target audit. The old false propositions remain
unchanged; the positive results retain exactly their stated rows. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.PoolHash2

theorem remaining_positive_targets3 : PrepareAppendGoal12 ∧ EntryLaneCodecGoal12 ∧
    MasterCodecGoal12 ∧ PageImageDecodesGoal13 ∧ RequestCodecGoal14 :=
  ⟨prepare_append3,entry_lane_codec3,master_codec3,page_image_decodes3,request_codec14⟩

theorem corrected_append_targets3 : TreeAppendCoherentGoal3 ∧ LaneEncodingCoherentGoal3 :=
  ⟨append_coherent3,lane_encoding_coherent3⟩

theorem original_append_findings3 : (¬TreeAppendGoal12) ∧
    (AspisContracts.CoreArraySliceOps.poolSliceArrayNe → ¬LaneEncodingGoal12) :=
  ⟨unrestricted_tree_append_false3,unrestricted_lane_encoding_false3⟩

theorem adopted_hash_targets3 : HashFieldsGoal12 ∧ NoteCommitmentGoal12 :=
  ⟨hash_fields_success,note_commitment_success⟩

#print axioms append_shape3
#print axioms append_validation_cases3
#print axioms remaining_positive_targets3
#print axioms corrected_append_targets3
#print axioms original_append_findings3
#print axioms adopted_hash_targets3
end AspisRefine.PoolHash3
end

import AspisPrivacyCertificate63_70hg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A matched earlier read fixes the offset of an entire literal marked
block. Neither block length nor its other answers is assumed equal. This is
one alignment rule for the whole chain, with source-slot attachments explicit. -/
theorem chain_marked_alignment70
    (left right leftBefore leftAfter rightBefore rightAfter : List ((Occurrence33 × Bytes) × State))
    (attempt : Nat) (block : Block33) (leftReads rightReads : List (Bytes × State))
    (left_segment_added : left = leftBefore ++ markReads36s attempt block 0 leftReads ++ leftAfter)
    (right_segment_added : right = rightBefore ++ markReads36s attempt block 0 rightReads ++ rightAfter)
    (left_unique_added : (left.map (fun a => a.1.1)).Nodup)
    (right_unique_added : (right.map (fun a => a.1.1)).Nodup)
    (priorIndex priorOrdinal : Nat) (priorLeft priorRight : (Occurrence33 × Bytes) × State)
    (prior_left_added : left[priorIndex]? = some priorLeft)
    (prior_right_added : right[priorIndex]? = some priorRight)
    (prior_left_label_added : priorLeft.1.1 = (attempt,block,priorOrdinal))
    (prior_right_label_added : priorRight.1.1 = (attempt,block,priorOrdinal))
    (priorLeftRead priorRightRead : Bytes × State)
    (prior_left_slot_added : leftReads[priorOrdinal]? = some priorLeftRead)
    (prior_right_slot_added : rightReads[priorOrdinal]? = some priorRightRead)
    (ordinal : Nat) (leftRead rightRead : Bytes × State)
    (left_slot_added : leftReads[ordinal]? = some leftRead)
    (right_slot_added : rightReads[ordinal]? = some rightRead) :
    leftBefore.length = rightBefore.length ∧
    ∃ index : Nat, left[index]? = some (((attempt,block,ordinal),leftRead.1),leftRead.2) ∧
      right[index]? = some (((attempt,block,ordinal),rightRead.1),rightRead.2) := by
  have priorL := marked_read_index70 left leftBefore leftAfter attempt block 0 leftReads
    left_segment_added priorOrdinal priorLeftRead prior_left_slot_added
  have priorR := marked_read_index70 right rightBefore rightAfter attempt block 0 rightReads
    right_segment_added priorOrdinal priorRightRead prior_right_slot_added
  simp only [Nat.zero_add] at priorL priorR
  have offsetL := chain_label_index_unique70 (fun a : (Occurrence33 × Bytes) × State => a.1.1)
    left left_unique_added priorIndex (leftBefore.length+priorOrdinal) priorLeft _ prior_left_added priorL prior_left_label_added
  have offsetR := chain_label_index_unique70 (fun a : (Occurrence33 × Bytes) × State => a.1.1)
    right right_unique_added priorIndex (rightBefore.length+priorOrdinal) priorRight _ prior_right_added priorR prior_right_label_added
  have offsets : leftBefore.length = rightBefore.length := by omega
  refine ⟨offsets,leftBefore.length+ordinal,?_,?_⟩
  · simpa only [Nat.zero_add] using marked_read_index70 left leftBefore leftAfter attempt block 0 leftReads
      left_segment_added ordinal leftRead left_slot_added
  · rw [offsets]
    simpa only [Nat.zero_add] using marked_read_index70 right rightBefore rightAfter attempt block 0 rightReads
      right_segment_added ordinal rightRead right_slot_added

#print axioms chain_marked_alignment70
end PTOP.AspisPrivacyCertificate62

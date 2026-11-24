import AspisCheckpointPlanEncode82

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix116
open Aeneas Aeneas.Std AspisRefine.PoolHash59 AspisRefine.BorrowFix82

theorem checkpoint_common_sequences116
    (lanes : Array LaneState59 8#usize) (masterSeq checkpointSeq : Array U64 8#usize)
    (masterPointwise : ∀ i : Fin 8, masterSeq.val[i.val]'(by simp) =
      (lanes.val[i.val]'(by simp)).tree.next_leaf_index)
    (checkpointPointwise : ∀ i : Fin 8, checkpointSeq.val[i.val]'(by simp) =
      (lanes.val[i.val]'(by simp)).tree.next_leaf_index) :
    masterSeq = laneSequences82 lanes ∧ checkpointSeq = laneSequences82 lanes ∧
      masterSeq = checkpointSeq := by
  have eqPlan (seq : Array U64 8#usize)
      (h : ∀ i : Fin 8, seq.val[i.val]'(by simp) =
        (lanes.val[i.val]'(by simp)).tree.next_leaf_index) : seq = laneSequences82 lanes := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi8 : i < 8 := by simpa using hi
      interval_cases i <;> simpa [laneSequences82, Array.make] using h ⟨_, by omega⟩
  have hm := eqPlan masterSeq masterPointwise
  have hc := eqPlan checkpointSeq checkpointPointwise
  exact ⟨hm, hc, hm.trans hc.symm⟩

#print axioms checkpoint_common_sequences116
end AspisRefine.BorrowFix116
end

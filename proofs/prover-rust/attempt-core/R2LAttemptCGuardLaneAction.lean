import R2LAttemptCGuardMatrixWrite
import R2LAttemptCGuardPrefix
import R2LAttemptCGuardPrivateAction

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def GuardMatrixCanonical (matrix : GuardMatrix) : Prop :=
  ∀ k j,k<112 → j<258 → CanonM31 (matrix[k]!)[j]!

/-- Reached native lane-builder step: both eligibility branches, no assumed
source success. Prefix cardinality supplies the write bound before insertion. -/
theorem guard_lane_action_readback (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n row count : Usize) (matrix : GuardMatrix)
    (rowBound : row.val<1023) (width : n.val ≤ 112)
    (countEq : count.val=guardPrefixCount lane.val row.val)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cm : GuardMatrixCanonical matrix) :
    ∃ matrix1 count1, guardLaneAction raw lane n (matrix,count) row=ok (matrix1,count1) ∧
      count1.val=guardPrefixCount lane.val (row.val+1) ∧ GuardMatrixCanonical matrix1 ∧
      (∀ k j,k<112 → j<258 →
        (¬PTOP.TraceLinkP.eligible row.val lane.val ∨ j≠count.val ∨ n.val ≤ k) →
          (matrix1[k]!)[j]! = (matrix[k]!)[j]!) ∧
      (PTOP.TraceLinkP.eligible row.val lane.val → ∀ k : Fin n.val,
        absM31 (matrix1[k.val]!)[count.val]! = guardPrivateVector raw n row k) := by
  rw [guardLaneAction,guard_eligible_model hAny hPair platform]
  by_cases eligible : PTOP.TraceLinkP.eligible row.val lane.val
  · have capacity : count.val<258 := by
      rw [countEq]
      exact guard_prefix_insert_bound lane.val row.val rowBound eligible
    obtain ⟨column,read,post⟩ := guard_balanced_column_field platform raw row n (by omega) width canonical
    obtain ⟨matrix1,write,cells⟩ := guard_matrix_column_readback matrix column count n width capacity
    rw [guard_matrix_column_spec] at write
    refine ⟨matrix1,Usize.wrapping_add count 1#usize,?_,
      guard_prefix_increment platform lane.val row.val count rowBound eligible countEq,?_,?_,?_⟩
    · simp only [eligible,decide_true,ite_true,bind_ok,read,write]
    · intro k j hk hj
      rw [cells k j hk hj]
      split
      · exact (post k hk).1
      · exact cm k j hk hj
    · intro k j hk hj frame
      have outside : ¬(k<n.val ∧ j=count.val) := by
        rcases frame with h | h | h
        · exact False.elim (h eligible)
        · omega
        · omega
      rw [cells k j hk hj,if_neg outside]
    · intro _ k
      have hk : k.val<112 := by have := k.isLt;omega
      rw [cells k.val count.val hk capacity,if_pos ⟨k.isLt,rfl⟩]
      simpa only [guardPrivateVector,k.isLt,and_true] using (post k.val hk).2
  · refine ⟨matrix,count,?_,?_,cm,?_,?_⟩
    · simp only [eligible,decide_false,Bool.false_eq_true,ite_false,bind_ok]
    · rw [guard_prefix_succ,if_neg eligible,Nat.add_zero]
      exact countEq
    · intro k j hk hj _;rfl
    · exact fun h => False.elim (eligible h)

#print axioms guard_lane_action_readback
end PTOP.R2L.C
end

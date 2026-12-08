import R2LAttemptCGuardLaneAction

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Ordered transpose readback: an eligible row is stored at the number of
eligible predecessors. No record/model binding is assumed. -/
def GuardLaneHistory (raw : GuardRaw) (lane n : Usize) (stop : Nat) (matrix : GuardMatrix) : Prop :=
  ∀ r : Usize,r.val<stop → PTOP.TraceLinkP.eligible r.val lane.val → ∀ k : Fin n.val,
    absM31 (matrix[k.val]!)[guardPrefixCount lane.val r.val]! = guardPrivateVector raw n r k

theorem guard_prefix_before (lane r s : Nat) (before : r<s)
    (eligible : PTOP.TraceLinkP.eligible r lane) : guardPrefixCount lane r<guardPrefixCount lane s := by
  have le := guard_prefix_monotone lane (show r+1 ≤ s by omega)
  rw [guard_prefix_succ,if_pos eligible] at le
  omega

theorem guard_lane_action_history (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n row count : Usize) (matrix : GuardMatrix)
    (rowBound : row.val<1023) (width : n.val ≤ 112)
    (countEq : count.val=guardPrefixCount lane.val row.val)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cm : GuardMatrixCanonical matrix) (history : GuardLaneHistory raw lane n row.val matrix) :
    ∃ matrix1 count1, guardLaneAction raw lane n (matrix,count) row=ok (matrix1,count1) ∧
      count1.val=guardPrefixCount lane.val (row.val+1) ∧ GuardMatrixCanonical matrix1 ∧
      GuardLaneHistory raw lane n (row.val+1) matrix1 := by
  obtain ⟨matrix1,count1,success,count1Eq,cm1,frame,insert⟩ :=
    guard_lane_action_readback hAny hPair platform raw lane n row count matrix rowBound width countEq canonical cm
  refine ⟨matrix1,count1,success,count1Eq,cm1,?_⟩
  intro r hr eligible k
  by_cases old : r.val<row.val
  · have indexBound := guard_prefix_insert_bound lane.val r.val (by omega) eligible
    have distinct := guard_prefix_before lane.val r.val row.val old eligible
    rw [frame k.val (guardPrefixCount lane.val r.val) (by have := k.isLt;omega) indexBound
      (Or.inr (Or.inl (by omega)))]
    exact history r old eligible k
  · have same : r=row := UScalar.eq_of_val_eq (by omega)
    subst r
    rw [←countEq]
    exact insert eligible k

/-- Finite native builder traversal with derived success, final count and
ordered balanced rows. Fuel covers the actual source cursor; none is dropped. -/
theorem guard_lane_model_history (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n : Usize) (fuel : Nat) (matrix : GuardMatrix) (count row : Usize)
    (width : n.val ≤ 112) (rowBound : row.val ≤ 1023) (budget : 1023 ≤ row.val+fuel)
    (countEq : count.val=guardPrefixCount lane.val row.val)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cm : GuardMatrixCanonical matrix) (history : GuardLaneHistory raw lane n row.val matrix) :
    ∃ matrix1 count1,
      indexedModel 1023 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardLaneAction raw lane n) fuel (matrix,count) row=ok (matrix1,count1) ∧
      count1.val=guardPrefixCount lane.val 1023 ∧ GuardMatrixCanonical matrix1 ∧
      GuardLaneHistory raw lane n 1023 matrix1 := by
  induction fuel generalizing matrix count row with
  | zero =>
    have stop : row.val=1023 := by omega
    exact ⟨matrix,count,rfl,by simpa only [stop] using countEq,cm,by simpa only [stop] using history⟩
  | succ fuel ih =>
    by_cases entered : row.val<1023
    · obtain ⟨matrix1,count1,step,count1Eq,cm1,history1⟩ :=
        guard_lane_action_history hAny hPair platform raw lane n row count matrix entered width countEq canonical cm history
      have next := indexed_usize_progress platform 1023 (by decide) row entered
      obtain ⟨matrix2,count2,tail,count2Eq,cm2,history2⟩ :=
        ih matrix1 count1 (Usize.wrapping_add row 1#usize) (by rw [next];omega)
          (by rw [next];omega) (by simpa only [next] using count1Eq) cm1
          (by simpa only [next] using history1)
      refine ⟨matrix2,count2,?_,count2Eq,cm2,history2⟩
      simp only [indexedModel,entered,ite_true,step,bind_ok,tail]
    · have stop : row.val=1023 := by omega
      refine ⟨matrix,count,?_,by simpa only [stop] using countEq,cm,by simpa only [stop] using history⟩
      simp only [indexedModel,entered,ite_false]

/-- The emitted whole builder, starting at its actual zero count/cursor. -/
theorem guard_lane_matrix_history (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n : Usize) (matrix : GuardMatrix)
    (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cm : GuardMatrixCanonical matrix) :
    ∃ count out, prover.guard_lane_matrix raw lane n matrix=ok (count,out) ∧
      count.val=guardPrefixCount lane.val 1023 ∧ count.val ≤ 258 ∧
      GuardMatrixCanonical out ∧ GuardLaneHistory raw lane n 1023 out := by
  obtain ⟨out,count,success,countEq,cm1,history⟩ :=
    guard_lane_model_history hAny hPair platform raw lane n 1023 matrix 0#usize 0#usize width (by decide) (by decide)
      (by simpa only [show (0#usize).val=0 from rfl,guard_prefix_zero]) canonical cm
      (by intro r hr;change r.val<0 at hr;omega)
  refine ⟨count,out,?_,countEq,?_,cm1,history⟩
  · rw [guard_lane_matrix_spec platform,success,bind_ok]
    rfl
  · rw [countEq]
    exact guard_eligible_prefix_capacity lane.val 1023 (by decide)

#print axioms guard_prefix_before
#print axioms guard_lane_action_history
#print axioms guard_lane_model_history
#print axioms guard_lane_matrix_history
end PTOP.R2L.C
end

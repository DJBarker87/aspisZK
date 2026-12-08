import R2LAttemptCGuardLaneHistory
import R2LAttemptCGuardPositions
import R2LAttemptCGuardLaneSpan
import R2LAttemptCGuardTraversalSet

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def guardNativeLaneSet (raw : GuardRaw) (lane n : Usize) : Set (Fin n.val → M31Exact) :=
  {v | ∃ r : Usize,r.val<1023 ∧ PTOP.TraceLinkP.eligible r.val lane.val ∧ guardPrivateVector raw n r=v}

/-- Count plus ordered write history identifies EVERY populated matrix column,
including the reverse direction from a column position to its eligible row. -/
theorem guard_lane_history_set (raw : GuardRaw) (lane n count : Usize) (matrix : GuardMatrix)
    (countEq : count.val=guardPrefixCount lane.val 1023)
    (history : GuardLaneHistory raw lane n 1023 matrix) :
    {v | ∃ j : Usize,j<count ∧ guardLaneVector matrix n j=v}=guardNativeLaneSet raw lane n := by
  ext v
  constructor
  · rintro ⟨j,hj,hv⟩
    have position : j.val<guardPrefixCount lane.val 1023 := by change j.val<count.val at hj;omega
    obtain ⟨row,rowBound,eligible,prefixEq⟩ := guard_prefix_position lane.val 1023 j.val position
    let r : Usize := Usize.ofNatCore row (by scalar_tac)
    have rval : r.val=row := by simp only [r,Usize.ofNatCore_val_eq]
    have eqPrefix : guardPrefixCount lane.val r.val=j.val := by rw [rval];exact prefixEq
    have vector : guardLaneVector matrix n j=guardPrivateVector raw n r := by
      funext k
      change absM31 (matrix[k.val]!)[j.val]! = _
      rw [←eqPrefix]
      exact history r (by rw [rval];exact rowBound) (by rw [rval];exact eligible) k
    exact ⟨r,by rw [rval];exact rowBound,by rw [rval];exact eligible,vector.symm.trans hv⟩
  · rintro ⟨r,rowBound,eligible,hv⟩
    have small := guard_prefix_insert_bound lane.val r.val rowBound eligible
    let j : Usize := Usize.ofNatCore (guardPrefixCount lane.val r.val) (by scalar_tac)
    have jval : j.val=guardPrefixCount lane.val r.val := by simp only [j,Usize.ofNatCore_val_eq]
    have before := guard_prefix_before lane.val r.val 1023 rowBound eligible
    refine ⟨j,?_,?_⟩
    · change j.val<count.val
      rw [jval,countEq]
      exact before
    · have vector : guardLaneVector matrix n j=guardPrivateVector raw n r := by
        funext k
        change absM31 (matrix[k.val]!)[j.val]! = _
        rw [jval]
        exact history r rowBound eligible k
      exact vector.trans hv

/-- Actual lane builder AND actual elimination: mathematical rank of the
native eligible balanced rows, with no builder-success or rank-result premise. -/
theorem guard_native_lane_rank (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n : Usize) (matrix : GuardMatrix)
    (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cm : GuardMatrixCanonical matrix) :
    ∃ rank, (do
      let (count,out) ← prover.guard_lane_matrix raw lane n matrix
      prover.guard_lane_rank out count n)=ok rank ∧
      rank.val=Module.finrank M31Exact (Submodule.span M31Exact (guardNativeLaneSet raw lane n)) := by
  obtain ⟨count,out,build,countEq,capacity,cm1,history⟩ :=
    guard_lane_matrix_history hAny hPair platform raw lane n matrix width canonical cm
  obtain ⟨rank,search,rankEq⟩ := guard_lane_rank_search platform out count n width capacity
    (fun j hj k hk => cm1 k j hk (by omega))
  refine ⟨rank,?_,?_⟩
  · rw [build,bind_ok]
    exact search
  · rw [rankEq,PTOP.GuardSufficiencySearch.searchColumns_rank_eq,
      ←guard_traversal_span_columns,guard_traversal_span_set,
      guard_lane_history_set raw lane n count out countEq history]

#print axioms guard_lane_history_set
#print axioms guard_native_lane_rank
end PTOP.R2L.C
end

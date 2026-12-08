import R2LAttemptCGuardPrivateRank
import R2LAttemptCGuardReadback

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def guardLaneVector (matrix : GuardMatrix) (n j : Usize) : Fin n.val → M31Exact :=
  fun k => absM31 (matrix[k.val]!)[j.val]!

theorem guard_lane_action_span (platform : I1.PlatformWord64)
    (matrix : GuardMatrix) (n j : Usize) (basis : prover.GuardBasis)
    (limit : n.val ≤ 112) (columnBound : j.val < 258)
    (canonical : ∀ k,k < 112 → CanonM31 (matrix[k]!)[j.val]!)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) :
    ∃ basis1, laneRankAction matrix n basis j=ok basis1 ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      guardBasisSpan n basis1=guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardLaneVector matrix n j} := by
  have zeroCanonical : GuardColumnCanonical (Array.repeat 112#usize aspis_core.field.M31.ZERO) := by
    intro k hk
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (112#usize).val=112 from rfl,
      List.getElem!_replicate,hk,ite_true]
    exact m31_zero_canon
  obtain ⟨column,read,cc,post⟩ := guard_read_column_canonical
    (Array.repeat 112#usize aspis_core.field.M31.ZERO) matrix j n limit columnBound zeroCanonical canonical
  have vector : guardVector n column=guardLaneVector matrix n j := by
    funext k
    change absM31 column[k.val]! = _
    simpa only [k.isLt,ite_true,guardLaneVector] using post k.val (by omega)
  obtain ⟨basis1,out,insert,cb1,eb1,count1,_,span1⟩ :=
    guard_insert_column_span platform basis column n limit cb eb counted cc
  rw [guard_read_column_spec] at read
  refine ⟨basis1,?_,cb1,eb1,count1,?_⟩
  · simp only [laneRankAction,read,insert,bind_ok]
    dsimp! only
  · rw [span1,vector]

theorem guard_lane_loop_span (platform : I1.PlatformWord64)
    (matrix : GuardMatrix) (count n j : Usize) (basis : prover.GuardBasis)
    (limit : n.val ≤ 112) (capacity : count.val ≤ 258)
    (canonical : ∀ i,i < count.val → ∀ k,k < 112 → CanonM31 (matrix[k]!)[i]!)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) :
    ∃ basis1, prover.guard_lane_rank_loop matrix count n basis j=ok basis1 ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      guardBasisSpan n basis1=guardBasisSpan n basis ⊔
        guardTraversalSpan n count (guardLaneVector matrix n) (count.val-j.val) j := by
  rw [guard_lane_rank_loop_spec]
  refine guard_stopped_span n count (guardLaneVector matrix n)
    (laneRankAction matrix n) ?_ (count.val-j.val) basis j cb eb counted
  intro b i hi cb1 eb1 count1
  have bound : i.val < 258 := by change i.val < count.val at hi;omega
  exact guard_lane_action_span platform matrix n i b limit bound (canonical i.val hi) cb1 eb1 count1

/-- The actual lane-rank call, including read bounds and saturation. The lane
builder must still supply count<=258 and canonical populated matrix cells. -/
theorem guard_lane_rank_search (platform : I1.PlatformWord64)
    (matrix : GuardMatrix) (count n : Usize)
    (limit : n.val ≤ 112) (capacity : count.val ≤ 258)
    (canonical : ∀ i,i < count.val → ∀ k,k < 112 → CanonM31 (matrix[k]!)[i]!) :
    ∃ rank, prover.guard_lane_rank matrix count n=ok rank ∧
      rank.val=(PTOP.EndLink.searchColumns
        (guardTraversalColumns n count (guardLaneVector matrix n) count.val 0#usize)).rank := by
  obtain ⟨cb,eb,counted,empty⟩ := guard_initial_basis_invariants n
  obtain ⟨basis,success,cb1,eb1,count1,span1⟩ :=
    guard_lane_loop_span platform matrix count n 0#usize guardInitialBasis limit capacity canonical cb eb counted
  have loop := success
  rw [guard_lane_rank_loop_spec] at loop
  simp only [show (0#usize).val=0 from rfl,Nat.sub_zero] at loop span1
  have native : prover.guard_lane_rank matrix count n=ok basis.rank := by
    rw [guard_lane_rank_spec,loop,bind_ok]
  refine ⟨basis.rank,native,?_⟩
  rw [guard_basis_count_eq_dimension n basis eb1 count1,span1,empty,bot_sup_eq,
    guard_traversal_span_columns,PTOP.GuardSufficiencySearch.searchColumns_rank_eq]

#print axioms guard_lane_action_span
#print axioms guard_lane_loop_span
#print axioms guard_lane_rank_search
end PTOP.R2L.C
end

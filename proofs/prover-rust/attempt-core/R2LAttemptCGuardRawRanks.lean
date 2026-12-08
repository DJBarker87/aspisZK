import R2LAttemptCGuardLaneSet

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def guardNativePrivateSet (raw : GuardRaw) (n : Usize) : Set (Fin n.val → M31Exact) :=
  {v | ∃ r : Usize,r.val<1023 ∧ guardPrivateVector raw n r=v}

abbrev guardZeroMatrix : GuardMatrix := Array.repeat 112#usize
  (Array.repeat 258#usize aspis_core.field.M31.ZERO)

theorem guard_zero_matrix_canonical : GuardMatrixCanonical guardZeroMatrix := by
  intro k j hk hj
  simp only [guardZeroMatrix,Array.getElem!_Nat_eq,Array.repeat_val,
    show (112#usize).val=112 from rfl,show (258#usize).val=258 from rfl,
    List.getElem!_replicate,hk,hj,ite_true]
  exact m31_zero_canon

theorem guard_native_private_rank (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n : Usize) (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    ∃ rank, prover.guard_private_rank raw n=ok rank ∧
      rank.val=Module.finrank M31Exact (Submodule.span M31Exact (guardNativePrivateSet raw n)) := by
  obtain ⟨rank,success,rankEq⟩ := guard_private_rank_search platform raw n width canonical
  refine ⟨rank,success,?_⟩
  rw [rankEq,PTOP.GuardSufficiencySearch.searchColumns_rank_eq,←guard_traversal_span_columns]
  have shape := guard_traversal_span_set n 1023#usize (guardPrivateVector raw n)
  change guardTraversalSpan n 1023#usize (guardPrivateVector raw n) 1023 0#usize =
    Submodule.span M31Exact (guardNativePrivateSet raw n) at shape
  rw [shape]

/-- The two native rank suppliers require only bounded width and canonical
raw words. The literal source matrix initializer supplies its own condition. -/
theorem guard_native_lane_zero_rank (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n : Usize) (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    ∃ rank, (do
      let (count,out) ← prover.guard_lane_matrix raw lane n guardZeroMatrix
      prover.guard_lane_rank out count n)=ok rank ∧
      rank.val=Module.finrank M31Exact (Submodule.span M31Exact (guardNativeLaneSet raw lane n)) := by
  exact guard_native_lane_rank hAny hPair platform raw lane n guardZeroMatrix width canonical guard_zero_matrix_canonical

#print axioms guard_zero_matrix_canonical
#print axioms guard_native_private_rank
#print axioms guard_native_lane_zero_rank
end PTOP.R2L.C
end

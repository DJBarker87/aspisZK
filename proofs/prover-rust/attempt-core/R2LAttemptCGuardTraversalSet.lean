import R2LAttemptCGuardPrivateRank

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Exact membership in the full native ascending traversal. The budget
excludes truncation and the source range comparison excludes wrapping. -/
theorem guard_traversal_members (n limit : Usize)
    (vectors : Usize → Fin n.val → M31Exact) (fuel : Nat) (row : Usize)
    (budget : limit.val ≤ row.val+fuel) (v : Fin n.val → M31Exact) :
    v∈guardTraversalColumns n limit vectors fuel row ↔
      ∃ j : Usize,row.val ≤ j.val ∧ j<limit ∧ vectors j=v := by
  induction fuel generalizing row with
  | zero =>
    simp only [guardTraversalColumns,List.not_mem_nil,false_iff]
    rintro ⟨j,hlo,hhi,_⟩
    change j.val<limit.val at hhi
    omega
  | succ fuel ih =>
    by_cases run : row<limit
    · have next := usize_successor_below row limit run
      rw [guardTraversalColumns,if_pos run,List.mem_cons,ih _ (by rw [next];omega)]
      constructor
      · rintro (eq | ⟨j,hlo,hhi,hv⟩)
        · exact ⟨row,le_refl _,run,eq.symm⟩
        · exact ⟨j,by rw [next] at hlo;omega,hhi,hv⟩
      · rintro ⟨j,hlo,hhi,hv⟩
        by_cases same : j=row
        · subst j;exact Or.inl hv.symm
        · have distinct : j.val≠row.val := fun h => same (UScalar.eq_of_val_eq h)
          exact Or.inr ⟨j,by rw [next];omega,hhi,hv⟩
    · rw [guardTraversalColumns,if_neg run]
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨j,hlo,hhi,_⟩
      change ¬row.val<limit.val at run
      change j.val<limit.val at hhi
      omega

theorem guard_traversal_span_set (n limit : Usize)
    (vectors : Usize → Fin n.val → M31Exact) :
    guardTraversalSpan n limit vectors limit.val 0#usize =
      Submodule.span M31Exact {v | ∃ j : Usize,j<limit ∧ vectors j=v} := by
  rw [guard_traversal_span_columns]
  congr 1
  ext v
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,guard_traversal_members n limit vectors limit.val 0#usize (by omega)]
  simp only [show (0#usize).val=0 from rfl,Nat.zero_le,true_and]

#print axioms guard_traversal_members
#print axioms guard_traversal_span_set
end PTOP.R2L.C
end

import AspisSemanticSumcheckEquations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
/-- The returned mutable-array continuation changes exactly its indexed cell. -/
theorem point_mutation_value (a : Array aspis_core.field.QM31 10#usize)
    (i : Usize) (hi : i.val<10)
    (out : aspis_core.field.QM31 × (aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize))
    (h : Array.index_mut_usize a i=.ok out) :
    ∀ value j, arrayAt (out.2 value) j = if j.val=i.val then value else arrayAt a j := by
  rw [Array.index_mut_usize,array_index_at a i (by scalar_tac)] at h
  simp only [bind_tc_eq,bind_ok] at h
  have e := Result.ok_injective h
  cases e
  intro value j
  exact Relation.arrayAt_set a i value j
#print axioms point_mutation_value
end AspisRefine.Semantic

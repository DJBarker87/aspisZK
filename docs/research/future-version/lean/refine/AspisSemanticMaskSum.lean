import AspisSemanticMaskPolynomial
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators

theorem mask_scatter_terms_pairwise (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) :
    (c1ScatterTerms a ++ onlyScatterTerms m).Pairwise (fun a b => a.1 ≠ b.1) := by
  obtain ⟨hc,hm,hd⟩ := mask_scatter_exponents_unique
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rw [c1ScatterTerms,List.pairwise_ofFn]
    intro i j hij he
    have h := hc he
    subst j
    exact (lt_irrefl i) hij
  · rw [onlyScatterTerms,List.pairwise_ofFn]
    intro i j hij he
    have h := hm he
    subst j
    exact (lt_irrefl i) hij
  · intro t ht u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact hd i j

/-- The exact sparse source scatter polynomial is the two factor sums. -/
theorem mask_scatter_horner_sum (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (x : QM31Exact) :
    maskHorner (scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0))) x =
      (∑ c : Fin 16, x^(R0P.Mask.factorExponent c).val *
        (exactMaskBasis ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ * absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩))) +
      ∑ c : Fin 10, x^(R0P.Mask.maskOnlyFactorExponent c).val *
        (exactMaskBasis ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ * absQM31 (arrayAt m ⟨c.val,by have := c.isLt; scalar_tac⟩)) := by
  rw [maskHorner_sum]
  have happ : scatterApply (c1ScatterTerms a ++ onlyScatterTerms m) (fun _ => 0) =
      scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0)) := by
    simp only [scatterApply,List.foldl_append]
  rw [← happ,scatterApply_sum _ _ (fun e => x^e.val) (mask_scatter_terms_pairwise a m) (by simp)]
  simp only [mul_zero,Finset.sum_const_zero,zero_add,List.map_append,List.sum_append,
    c1ScatterTerms,onlyScatterTerms,List.map_ofFn,List.sum_ofFn]
  rfl

#print axioms mask_scatter_terms_pairwise
#print axioms mask_scatter_horner_sum
end AspisRefine.Semantic

import AspisSemanticMaskScatterLoops
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- The 26 writes have disjoint, injective exponent sets. This is a table
shape fact, independent of all field values and the Horner recurrence. -/
theorem mask_scatter_exponents_unique :
    Function.Injective R0P.Mask.factorExponent ∧
    Function.Injective R0P.Mask.maskOnlyFactorExponent ∧
    (∀ i j, R0P.Mask.factorExponent i ≠ R0P.Mask.maskOnlyFactorExponent j) := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [R0P.Mask.factorExponent] at hv
    split_ifs at hv <;> have := i.isLt <;> have := j.isLt <;> omega
  · intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [R0P.Mask.maskOnlyFactorExponent] at hv
    split_ifs at hv <;> have := i.isLt <;> have := j.isLt <;> omega
  · intro i j h
    have hv := congrArg Fin.val h
    simp only [R0P.Mask.factorExponent,R0P.Mask.maskOnlyFactorExponent] at hv
    split_ifs at hv <;> have := i.isLt <;> have := j.isLt <;> omega

/-- No update can affect an absent coordinate. -/
theorem scatterApply_absent (terms : List (Fin 27 × QM31Exact))
    (f : Fin 27 → QM31Exact) (j : Fin 27) (h : ∀ t ∈ terms, j ≠ t.1) :
    scatterApply terms f j = f j := by
  induction terms generalizing f with
  | nil => rfl
  | cons t ts ih =>
    change scatterApply ts (fun k => if k=t.1 then t.2 else f k) j = _
    rw [ih _ (by intro t ht; exact h t (List.mem_cons_of_mem _ ht))]
    exact if_neg (h t (by simp))

/-- Both complete source scatter loops preserve the degree-23 cell exactly. -/
theorem mask_scatter_degree23 (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (f : Fin 27 → QM31Exact) :
    scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) f) 23 = f 23 := by
  rw [scatterApply_absent,scatterApply_absent]
  · intro t ht
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
    subst t
    intro h
    have hv := congrArg Fin.val h
    exact (mask_exponent_23_absent.1 i) hv.symm
  · intro t ht
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
    subst t
    intro h
    have hv := congrArg Fin.val h
    exact (mask_exponent_23_absent.2 i) hv.symm

#print axioms mask_scatter_exponents_unique
#print axioms scatterApply_absent
#print axioms mask_scatter_degree23
end AspisRefine.Semantic

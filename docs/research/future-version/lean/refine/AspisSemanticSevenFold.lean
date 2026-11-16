import AspisSemanticPoseidonArithmetic
set_option autoImplicit false
namespace AspisRefine.Semantic

/-- Ordered fold of seven arbitrary values; no field literal is present. -/
theorem state_seven_fold {K : Type} [AddZeroClass K] (f : Fin 7 → K) :
    f 0+f 1+f 2+f 3+f 4+f 5+f 6 = (List.ofFn f).foldl (·+·) 0 := by
  simp only [List.ofFn_succ,List.ofFn_zero,List.foldl_cons,List.foldl_nil,zero_add]
  rfl

#print axioms state_seven_fold
end AspisRefine.Semantic

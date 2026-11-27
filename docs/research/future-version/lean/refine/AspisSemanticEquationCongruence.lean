import R3SemanticEquationCore
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisR1
/-- Pointwise alpha replacement without unfolding any field operations. -/
theorem equations_alpha_congr
    (claim terminal : AspisWideTower.WideExact)
    (a b : Fin 10 → AspisWideTower.WideExact)
    (polys : Fin 10 → Polynomial AspisWideTower.WideExact)
    (ha : ∀ j, a j=b j)
    (h : R3SemanticEquationCore.Equations claim terminal a polys) :
    R3SemanticEquationCore.Equations claim terminal b polys := by
  have e : a=b := funext ha
  rw [← e]
  exact h
#print axioms equations_alpha_congr
end AspisRefine.Semantic

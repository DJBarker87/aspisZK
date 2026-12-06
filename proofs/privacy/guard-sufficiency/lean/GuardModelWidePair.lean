import GuardModelWide

/-! Explicit two-coordinate linear equivalence in the wide model's own
representation. No basis choice or coordinate-identification premise. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

def widePair : WideE ≃ₗ[QM31] (Fin 2 → QM31) where
  toFun x := ![x.re,x.im]
  invFun x := ⟨x 0,x 1⟩
  left_inv x := by apply QuadraticAlgebra.ext <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by
    funext i
    fin_cases i <;> rfl

#print axioms widePair
end PTOP.GuardModel

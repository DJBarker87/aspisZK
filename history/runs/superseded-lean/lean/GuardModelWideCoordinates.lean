import GuardModelBaseCoordinates
import GuardModelWidePair

/-! Eight prime-field coordinates in the model wide field's own representation.
No abstract basis or coordinate identification is supplied as a premise. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

def wideCoordinates : WideE ≃ₗ[M31] (Fin 8 → M31) where
  toFun z := ![z.re.re.re,z.re.re.im,z.re.im.re,z.re.im.im,
    z.im.re.re,z.im.re.im,z.im.im.re,z.im.im.im]
  invFun z := ⟨⟨⟨z 0,z 1⟩,⟨z 2,z 3⟩⟩,⟨⟨z 4,z 5⟩,⟨z 6,z 7⟩⟩⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> rfl
  right_inv z := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

#print axioms wideCoordinates
end PTOP.GuardModel

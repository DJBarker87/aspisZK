import FieldInstance54a
import GuardSufficiencyPrimeLinear

/-! Concrete prime-field coordinates for the model source, without
coordinate or base-recovery hypotheses. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrimeLinear

def qmBase : Subfield QM31 := (algebraMap M31 QM31).fieldRange

def qmCoordinates : QM31 ≃ₗ[M31] (Fin 4 → M31) where
  toFun z := ![z.re.re,z.re.im,z.im.re,z.im.im]
  invFun z := ⟨⟨z 0,z 1⟩,⟨z 2,z 3⟩⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> rfl
  right_inv z := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

def qmBaseRead : QM31 →ₗ[M31] M31 :=
  additiveLinear
    { toFun := fun z => z.re.re
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem qmBaseRead_recover (z : QM31) (hz : z ∈ qmBase) :
    algebraMap M31 QM31 (qmBaseRead z) = z := by
  obtain ⟨t,rfl⟩ := hz
  rfl

theorem qmCoordinates_apply (z : QM31) :
    qmCoordinates z = ![z.re.re,z.re.im,z.im.re,z.im.im] := rfl

#synth Module M31 qmBase
#synth Algebra M31 WideE
#synth IsScalarTower M31 QM31 WideE
#print axioms qmCoordinates
#print axioms qmBaseRead_recover
end PTOP.GuardModel

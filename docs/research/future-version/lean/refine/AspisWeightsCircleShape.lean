import AspisWeightsFiveFactorBridge
import R1SelectedCircleWeightModel

/-! Symbolic natural-basis circle tensor shape from existing model lemmas. -/
set_option autoImplicit false
noncomputable section
namespace AspisWeightsFactors
open AspisCircleTensorBinding AspisV5FriNaturalBasisRadix4
variable {E : Type} [Field E]

def lineFactor (x : E) : Fin 4 → E :=
  ![1, x, doubledFactor x 1, x * doubledFactor x 1]

def lineFactors (x : E) : Nat → List (Fin 4 → E)
  | 0 => []
  | n + 1 => lineFactor x :: lineFactors (doubledFactor x 2) n

theorem naturalLine_eq_tensor (n : Nat) (x : E) (j : Nat) (hj : j < 4 ^ n) :
    naturalLineValue x j = tensor (lineFactors x n) j := by
  induction n generalizing x j with
  | zero =>
    have hz : j = 0 := by simpa using hj
    subst j
    simp [naturalLineValue, lineFactors, tensor]
  | succ n ih =>
    let a : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by omega)⟩
    have hsplit : 4 * (j / 4) + a.val = j := by dsimp [a]; omega
    have hhigh : j / 4 < 4 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 4)).mpr
      simpa only [pow_succ] using hj
    have hline := naturalLineValue_four_mul_add x (j / 4) a
    rw [hsplit, ih _ _ hhigh] at hline
    change naturalLineValue x j = lineFactor x a * tensor (lineFactors (doubledFactor x 2) n) (j / 4)
    simpa only [lineFactor, mul_comm] using hline

def circleFactor (x y : E) : Fin 4 → E := ![1, y, x, x * y]

def circleFactors (x y : E) : List (Fin 4 → E) :=
  circleFactor x y :: lineFactors (doubledFactor x 1) 4

theorem circleFactors_length (x y : E) : (circleFactors x y).length = 5 := by
  simp [circleFactors, lineFactors]

variable [NeZero (2 : E)]

theorem circleWeight_eq_tensor (x y : E) (j : Fin 1024) :
    AspisR1.SelectedCircleWeightModel.circleWeight x y j.val =
      tensor (circleFactors x y) j.val := by
  let a : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩
  have hsplit : 4 * (j.val / 4) + a.val = j.val := by dsimp [a]; omega
  have hhigh : j.val / 4 < 4 ^ 4 := by have := j.isLt; norm_num; omega
  have hcircle := AspisR1.SelectedCircleWeightModel.circle_four x y (j.val / 4) a
  rw [hsplit, naturalLine_eq_tensor 4 _ _ hhigh] at hcircle
  change AspisR1.SelectedCircleWeightModel.circleWeight x y j.val =
    circleFactor x y a * tensor (lineFactors (doubledFactor x 1) 4) (j.val / 4)
  simpa only [circleFactor, mul_comm] using hcircle

#print axioms naturalLine_eq_tensor
#print axioms circleFactors_length
#print axioms circleWeight_eq_tensor
end AspisWeightsFactors

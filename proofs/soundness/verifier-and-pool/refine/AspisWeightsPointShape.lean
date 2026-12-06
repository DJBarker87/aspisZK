import AspisWeightsFiveFactorBridge
import R1SelectedOpeningFunctionals

/-! Symbolic identification of the existing selected point coefficient rows
with finite-support five-factor tensors. No table/permutation evaluation. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisWeightsFactors

variable {E : Type} [Field E]

def digit (i : Nat) (d : Nat) : Fin 4 :=
  ⟨i / 4 ^ d % 4, Nat.mod_lt _ (by omega)⟩

theorem tensor_five_eq_prod (f : Fin 5 → Fin 4 → E) (i : Fin 1024) :
    tensor [f 0, f 1, f 2, f 3, f 4] i.val =
      ∏ d : Fin 5, f d (digit i.val d.val) := by
  simp only [tensor, Fin.prod_univ_succ, Fin.prod_univ_zero, digit,
    Fin.val_zero, Fin.val_succ]
  norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.div_one]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]
  have hz : i.val / 1024 = 0 := Nat.div_eq_of_lt i.isLt
  simp only [hz, ite_true, mul_one]
  rfl

/-- The same pair factors already used by tensorPoint, keeping d18Tau opaque. -/
def pointFactor (p : Fin 10 → E) (d : Fin 5) (a : Fin 4) : E :=
  AspisR1.pairFactor
    (p ⟨9 - 2 * (AspisR1.d18Tau d).val, by have := (AspisR1.d18Tau d).isLt; omega⟩)
    (p ⟨8 - 2 * (AspisR1.d18Tau d).val, by have := (AspisR1.d18Tau d).isLt; omega⟩)
    a.val

theorem tensorPoint_eq_tensor (p : Fin 10 → E) (i : Fin 1024) :
    AspisR1.tensorPoint p i =
      tensor [pointFactor p 0, pointFactor p 1, pointFactor p 2,
        pointFactor p 3, pointFactor p 4] i.val := by
  rw [tensor_five_eq_prod]
  rfl

#print axioms tensor_five_eq_prod
#print axioms tensorPoint_eq_tensor
end AspisWeightsFactors

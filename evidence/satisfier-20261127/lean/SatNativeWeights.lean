import SatFields
import MaskEncoding42b

noncomputable section
namespace PTOP.Satisfier.Native
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless

/-- The emitted selected-mask unit-lane polynomial determines all 29 weights. -/
def weights : Fin 29 → List F → F := I3.publicWeight42

theorem weights_record : I3.PublicWeightsOnPoints42 weights := by
  intro point _ l
  rfl

/-- Zero data remains zero through a symbolic coefficient writer. -/
theorem writer_zero (exponent : Nat → Nat) (k j : Nat) :
    I3.writerStage (fun _ => (0 : Polynomial F)) (fun _ => 0) exponent k j = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [I3.writerStage]; split <;> first | rfl | exact ih

/-- Helper lane 26 is absent from the selected mask; the point stays symbolic. -/
theorem weights26 (point : List F) : weights 26 point = 0 := by
  have hc (i : Nat) (hi : i < 16) :
      (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 i) = 0 := by
    rw [Pi.single_apply]
    apply if_neg
    intro he
    have := congrArg Fin.val he
    simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)] at this
    omega
  have hm (i : Nat) (hi : i < 10) :
      (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 (16+i)) = 0 := by
    rw [Pi.single_apply]
    apply if_neg
    intro he
    have := congrArg Fin.val he
    simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16+i < 29)] at this
    omega
  have coeff (j : Nat) : I3.maskCoefficientPolynomial
      (fun i => (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 i))
      (fun i => (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 (16+i))) j = 0 := by
    unfold I3.maskCoefficientPolynomial I3.maskCoefficients
    apply Eq.trans (I3.writerStage_congr _ (fun _ => 0) _ (fun _ => 0) _ 10 j ?_ ?_)
      (writer_zero _ 10 j)
    · apply Eq.trans (I3.writerStage_congr _ (fun _ => 0) _ (fun _ => 0) _ 16 j rfl ?_)
        (writer_zero _ 16 j)
      intro i hi
      dsimp only
      rw [hc i hi, zero_mul]
    · intro i hi
      dsimp only
      rw [hm i hi, zero_mul]
  have hu : (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) 27 = 0 := by
    exact Pi.single_eq_of_ne (by decide : (27 : Fin 29) ≠ 26) 1
  unfold weights I3.publicWeight42
  change (I3.selectedMaskPolynomial
    (fun i => (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 i))
    (fun i => (Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) (I3.maskIndex41 (16+i)))
    ((Pi.single (26 : Fin 29) (1 : Polynomial F) : Fin 29 → Polynomial F) 27)
    (fun i => C (point.getD i 0))).eval 0 = 0
  simp only [I3.selectedMaskPolynomial, I3.maskHornerPolynomial, coeff,
    zero_mul, Finset.sum_const_zero, hu, mul_zero, add_zero, Polynomial.eval_zero]

#print axioms weights26
end PTOP.Satisfier.Native
end

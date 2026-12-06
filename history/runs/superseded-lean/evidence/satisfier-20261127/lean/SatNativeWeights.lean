import SatFields
import SatMaskCore

noncomputable section
namespace PTOP.Satisfier.Native
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] I3.selectedMaskMap41 I3.selectedMaskPolynomial
attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless

/-- The emitted selected-mask unit-lane polynomial determines all 29 weights. -/
def weights : Fin 29 → List F → F := I3.publicWeight42

theorem weights_record : I3.PublicWeightsOnPoints42 weights := by
  intro point _ l
  rfl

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
  have he : I3.selectedMaskMap41 (fun i => C (point.getD i 0))
      (Pi.single (26 : Fin 29) 1) = 0 := by
    apply Eq.trans (mask_map_congr _ _ 0 ?_ ?_ ?_) (map_zero _)
    · intro i hi
      exact hc i hi
    · intro i hi
      exact hm i hi
    · exact Pi.single_eq_of_ne (by decide : (27 : Fin 29) ≠ 26) 1
  unfold weights I3.publicWeight42
  rw [he, Polynomial.eval_zero]

#print axioms weights26
end PTOP.Satisfier.Native
end

import AspisWeightsTensorBridge
import R1SelectedOpeningFunctionals

/-! Seven-kind tensor contraction for the existing selected model rows.
No constructor/emitted-code or final factored-component claim is made. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AspisWeightsSelected
open AspisR1.RoundPairing AspisR1.RawFunctionalWeights
open AspisFuture.StageD AspisWeightsTensor

variable {K E : Type} [Field K] [Fintype K] [Field E]

/-- One raw row's contraction against the high/low tensor probe. -/
def rowPart (iota : K →+* E) (r : List K) (alpha0 alpha1 : E)
    (row : Fin 1024 → K) : E :=
  (quarter : E) * quarter * rowMap iota row (probe iota r alpha0 alpha1)

/-- Raw-row form of the generic model bridge, with the seven kappa powers. -/
theorem fold_eq_row_parts (iota : K →+* E) (r : List K) (hr : r.length = 6)
    (alpha0 alpha1 kappa : E) (raw : Fin 7 → Fin 1024 → K) :
    foldAll iota r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0
        (AspisR1.FunctionalWeights.weights
          (rawFunctionals iota raw) (rawBaseFunctional iota raw) kappa)))) 0 =
      ∑ h : Fin 7, kappa ^ h.val * rowPart iota r alpha0 alpha1 (raw h) := by
  rw [fold_eq_functional_probe iota r hr]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [rowPart, rawFunctionals, rawBaseFunctional,
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  have hi : (⟨h.val + 1, by omega⟩ : Fin 7) = h.succ := by apply Fin.ext; rfl
  rw [hi]
  ring

/-- Explicit small low tensors and symbolic high equality tensor for a row. -/
theorem rowPart_eq_tensor (iota : K →+* E) (r : List K) (alpha0 alpha1 : E)
    (row : Fin 1024 → K) :
    rowPart iota r alpha0 alpha1 row =
      (quarter : E) * quarter *
        ∑ j : Fin 64, ∑ b : Fin 4, ∑ a : Fin 4,
          eqw iota r j.val * alpha1 ^ ((4 - b.val) % 4) *
            alpha0 ^ ((4 - a.val) % 4) *
              iota (row (AspisR1.childIndex (AspisR1.childIndex j b) a)) := by
  simp only [rowPart, probe, map_sum, map_smul, smul_eq_mul, rowMap_single]

section Selected
variable [Fintype E] [DecidableEq E] [Algebra (ZMod AspisCircleGroupOrder.P) E]

/-- Specialisation to the already-defined selected opening functionals.
The model's inactive, point, Libra and circle rows remain unchanged. -/
theorem fold_selected_eq_parts (r : List E) (hr : r.length = 6)
    (alpha0 alpha1 kappa : E) (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) :
    foldAll (RingHom.id E) r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0
        (AspisR1.FunctionalWeights.weights
          (AspisR1.SelectedOpeningFunctionals.functionals cs z)
          (AspisR1.SelectedOpeningFunctionals.rawBase cs z) kappa)))) 0 =
      ∑ h : Fin 7, kappa ^ h.val * rowPart (RingHom.id E) r alpha0 alpha1
        (AspisR1.SelectedOpeningFunctionals.rows cs z h) :=
  fold_eq_row_parts (RingHom.id E) r hr alpha0 alpha1 kappa _
end Selected

#print axioms fold_eq_row_parts
#print axioms rowPart_eq_tensor
#print axioms fold_selected_eq_parts
end AspisWeightsSelected

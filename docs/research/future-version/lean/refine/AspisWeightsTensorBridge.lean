import AspisAcceptanceAlgebra

/-! Generic tensor-probe bridge for the unchanged functional model.
This does not identify the functionals with Rust's concrete rows. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AspisWeightsTensor
open AspisR1.RoundPairing AspisR1.FunctionalWeights
open AspisFuture.StageD

variable {K E : Type} [Field K] [Fintype K] [Field E]

/-- High equality tensor times the two low dual radix-four tensors. -/
def probe (iota : K →+* E) (r : List K) (alpha0 alpha1 : E) : Fin 1024 → E :=
  ∑ j : Fin 64, ∑ b : Fin 4, ∑ a : Fin 4,
    (eqw iota r j.val * alpha1 ^ ((4 - b.val) % 4) *
      alpha0 ^ ((4 - a.val) % 4)) •
        Pi.single (AspisR1.childIndex (AspisR1.childIndex j b) a) 1

/-- Distribution over the low tensors; all indices remain symbolic. -/
theorem dualFold_twice (alpha0 alpha1 : E) (w : Fin 1024 → E) (j : Fin 64) :
    dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0 w) j =
      quarter * quarter * ∑ b : Fin 4, ∑ a : Fin 4,
        w (AspisR1.childIndex (AspisR1.childIndex j b) a) *
          alpha1 ^ ((4 - b.val) % 4) * alpha0 ^ ((4 - a.val) % 4) := by
  simp only [dualFold, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The six-round model fold as one evaluation of its weighted functional. -/
theorem fold_eq_weighted_probe (iota : K →+* E) (r : List K) (hr : r.length = 6)
    (alpha0 alpha1 kappa : E)
    (F : Fin 6 → (Fin 1024 → E) →ₗ[E] E)
    (F0 : (Fin 1024 → E) →ₗ[E] E) :
    foldAll iota r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1
        (dualFold (n := 256) alpha0 (weights F F0 kappa)))) 0 =
      (quarter : E) * quarter * weightedMap F F0 kappa (probe iota r alpha0 alpha1) := by
  rw [foldAll_zero_eq_sum]
  rw [hr]
  change (∑ j ∈ Finset.range 64, _) = _
  rw [Finset.sum_range]
  simp only [AspisAcceptance.natVec, Fin.isLt, dite_true, dualFold_twice,
    probe, map_sum, map_smul, smul_eq_mul, weights, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Explicit seven-kind combination after moving the functional through T. -/
theorem fold_eq_functional_probe (iota : K →+* E) (r : List K) (hr : r.length = 6)
    (alpha0 alpha1 kappa : E)
    (F : Fin 6 → (Fin 1024 → E) →ₗ[E] E)
    (F0 : (Fin 1024 → E) →ₗ[E] E) :
    foldAll iota r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1
        (dualFold (n := 256) alpha0 (weights F F0 kappa)))) 0 =
      (quarter : E) * quarter *
        (F0 (probe iota r alpha0 alpha1) +
          ∑ h : Fin 6, kappa ^ (h.val + 1) * F h (probe iota r alpha0 alpha1)) := by
  rw [fold_eq_weighted_probe iota r hr]
  simp [weightedMap]

#print axioms dualFold_twice
#print axioms fold_eq_weighted_probe
#print axioms fold_eq_functional_probe
end AspisWeightsTensor

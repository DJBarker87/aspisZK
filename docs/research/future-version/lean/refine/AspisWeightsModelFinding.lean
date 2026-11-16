import AspisAcceptanceAlgebra

/-! Model-only obstruction to a constructor-only factorisation for arbitrary
`MatchingSupport.Data.F/F0`. No emitted-code refinement is claimed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AspisWeightsModel
open AspisR1.RoundPairing AspisR1.FunctionalWeights
open AspisFuture.StageD

variable {K E : Type} [Field K] [Field E]

/-- At zero the radix-four dual fold selects slot zero symbolically. -/
theorem dualFold_zero {n : Nat} (w : Fin (4 * n) → E) (j : Fin n) :
    dualFold 0 w j = quarter * w (AspisR1.childIndex j 0) := by
  rw [dualFold, Fin.sum_univ_four]
  simp

/-- Repeated zero challenges select the leftmost descendant. -/
theorem foldAll_zero_challenges (iota : K →+* E) (n : Nat)
    (v : Nat → E) (m : Nat) :
    foldAll iota (List.replicate n 0) v m = v (2 ^ n * m) := by
  induction n generalizing v m with
  | zero => simp [foldAll]
  | succ n ih =>
    rw [List.replicate_succ, foldAll, ih]
    simp only [fold, map_zero, zero_mul, add_zero]
    congr 1
    rw [pow_succ]
    ring

/-- Exact model value at zero fold/MLE challenges, for arbitrary functionals.
Only small radix-four sums are simplified; no weight table is evaluated. -/
theorem model_zero_challenges (iota : K →+* E)
    (F : Fin 6 → (Fin 1024 → E) →ₗ[E] E)
    (F0 : (Fin 1024 → E) →ₗ[E] E) (kappa : E) :
    foldAll iota (List.replicate 6 0)
      (AspisAcceptance.natVec
        (dualFold (n := 64) 0
          (dualFold (n := 256) 0 (weights F F0 kappa)))) 0 =
      (quarter : E) * quarter * weightedMap F F0 kappa (Pi.single 0 1) := by
  rw [foldAll_zero_challenges]
  simp only [mul_zero, AspisAcceptance.natVec, Nat.ofNat_pos, dite_true]
  rw [dualFold_zero, dualFold_zero]
  change quarter * (quarter * weights F F0 kappa
    (AspisR1.childIndex (AspisR1.childIndex (0 : Fin 64) 0) 0)) = _
  have hindex : AspisR1.childIndex (AspisR1.childIndex (0 : Fin 64) 0) 0 =
      (0 : Fin 1024) := by apply Fin.ext; rfl
  rw [hindex]
  simp only [weights]
  ring

/-- Changing only the unrestricted model functional F0 changes the answer.
Consequently one fixed constructor-only answer cannot refine every F0. -/
theorem no_functional_independent_answer (iota : K →+* E)
    (hfour : (4 : E) ≠ 0) :
    ¬ ∃ answer : E, ∀ F0 : (Fin 1024 → E) →ₗ[E] E,
      foldAll iota (List.replicate 6 0)
        (AspisAcceptance.natVec
          (dualFold (n := 64) 0
            (dualFold (n := 256) 0 (weights (fun _ => 0) F0 0)))) 0 = answer := by
  rintro ⟨answer, h⟩
  have hz := h 0
  have ho := h (LinearMap.proj (0 : Fin 1024))
  rw [model_zero_challenges] at hz ho
  simp [weightedMap] at hz ho
  have hq : (quarter : E) ≠ 0 := inv_ne_zero hfour
  exact (mul_ne_zero hq hq) (by simpa [hz.symm] using ho)

#print axioms dualFold_zero
#print axioms foldAll_zero_challenges
#print axioms model_zero_challenges
#print axioms no_functional_independent_answer
end AspisWeightsModel

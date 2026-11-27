import GuardSufficiencyGammaSeparation

/-! Smallest G/D source carrier: one E scalar. Extend pointwise only after
this scalar test. Balancing, source decoding and native limb binding are
separate obligations. -/
noncomputable section
namespace PTOP.GuardSufficiencyGDSource
open PTOP.GuardSufficiencyCompensation
open PTOP.LateRowsPivot
open scoped BigOperators
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def splitA (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma z : E) : K :=
  coefficientA (pair (gamma^27)) (pair (gamma^28)) (pair z)
def splitB (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma z : E) : K :=
  coefficientB (pair (gamma^27)) (pair (gamma^28)) (pair z)

/-- One E scalar is the minimal carrier supporting the two K compensators. -/
def GDSourceEquation (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) : Prop :=
  ∀ z : E, gamma^27*algebraMap K E (splitA pair gamma z)+
    gamma^28*algebraMap K E (splitB pair gamma z)=z

/-- The issued guard's determinant is exactly the retained premise. -/
theorem gd_scalar_test (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0) :
    GDSourceEquation pair gamma := by
  intro z
  have hp : splitA pair gamma z • pair (gamma^27)+
      splitB pair gamma z • pair (gamma^28)=pair z := by
    funext i
    exact gamma_coordinates _ _ _ AddedDet i
  apply pair.injective
  calc
    pair (gamma^27*algebraMap K E (splitA pair gamma z)+
        gamma^28*algebraMap K E (splitB pair gamma z)) =
        splitA pair gamma z • pair (gamma^27)+splitB pair gamma z • pair (gamma^28) := by
      simp only [mul_comm (gamma^27),mul_comm (gamma^28),← Algebra.smul_def,map_add,map_smul]
    _ = pair z := hp

/-- Physical columns in the two remaining a-lanes; no trace/H1/M data. -/
def gdColumns {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (q : Fin r → E) :
    PTOP.EarlyRows.Columns K n := fun l row =>
  if l=27 then splitA pair gamma (q (order.symm row))
  else if l=28 then splitB pair gamma (q (order.symm row)) else 0

/-- Sparse sum proof, independent of the row/recurrence size. -/
theorem gd_batched {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0)
    (q : Fin r → E) : batchedLift order (algebraMap K E) gamma (gdColumns order pair gamma q)=q := by
  funext j
  have hs : (∑ l ∈ ({27,28}:Finset (Fin 29)),
      gamma^l.val*algebraMap K E (gdColumns order pair gamma q l (order j))) =
      ∑ l : Fin 29, gamma^l.val*algebraMap K E (gdColumns order pair gamma q l (order j)) := by
    apply Finset.sum_subset (by intro _ _; exact Finset.mem_univ _)
    intro l _ hn
    have h27 : l ≠ 27 := by intro h; apply hn; simp [h]
    have h28 : l ≠ 28 := by intro h; apply hn; simp [h]
    simp [gdColumns,h27,h28]
  change (∑ l : Fin 29, gamma^l.val*algebraMap K E (gdColumns order pair gamma q l (order j))) = q j
  rw [← hs]
  simpa [gdColumns] using gd_scalar_test pair gamma AddedDet (q j)

#print axioms gd_scalar_test
#print axioms gd_batched
end PTOP.GuardSufficiencyGDSource

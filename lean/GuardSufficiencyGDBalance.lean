import GuardSufficiencyGDSource

/-! G/D source lift commutes with the specified dependent-row balancing.
No local search, native field representation, or source sampler premise. -/
noncomputable section
namespace PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyCompensation
open PTOP.EarlyRows PTOP.LateRowsPivot
open scoped BigOperators
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def splitALinear (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) : E →ₗ[K] K where
  toFun := splitA pair gamma
  map_add' x y := by
    dsimp [splitA,coefficientA]
    rw [map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' a z := by
    dsimp [splitA,coefficientA]
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def splitBLinear (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) : E →ₗ[K] K where
  toFun := splitB pair gamma
  map_add' x y := by
    dsimp [splitB,coefficientB]
    rw [map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' a z := by
    dsimp [splitB,coefficientB]
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

/-- Pure carrier-independent balancing identity, before using G/D. -/
theorem balance_map {n : ℕ} (pivot : Fin n → Bool)
    (inactive : Finset (Fin n → Bool)) (L : E →ₗ[K] K) (q : Column E n) :
    balancedAt pivot inactive (fun row => L (q row)) =
      fun row => L (balancedAt pivot inactive q row) := by
  funext row
  simp only [balancedAt,LinearMap.coe_mk,AddHom.coe_mk]
  split_ifs <;> simp only [map_neg,map_sum]

def balanceCoefficients {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool)) (q : Fin r → E) : Fin r → E :=
  fun j => balancedAt pivot inactive (fun row => q (order.symm row)) (order j)

theorem gd_balancedColumns {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (q : Fin r → E) :
    balanceColumnsAt pivot inactive (gdColumns order pair gamma q) =
      gdColumns order pair gamma (balanceCoefficients order pivot inactive q) := by
  simp only [balanceColumnsAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  funext l
  by_cases h27 : l=27
  · subst l
    have hcol (v : Fin r → E) : gdColumns order pair gamma v 27 =
        fun row => splitALinear pair gamma (v (order.symm row)) := by
      funext row; simp [gdColumns,splitALinear]
    rw [hcol,hcol,balance_map]
    funext row
    simp [balanceCoefficients]
  · by_cases h28 : l=28
    · subst l
      have hcol (v : Fin r → E) : gdColumns order pair gamma v 28 =
          fun row => splitBLinear pair gamma (v (order.symm row)) := by
        funext row; simp [gdColumns,splitBLinear]
      rw [hcol,hcol,balance_map]
      funext row
      simp [balanceCoefficients]
    · funext row
      simp [balanceColumnsAt,gdColumns,h27,h28,balancedAt]

theorem gd_aColumns {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (q : Fin r → E) :
    aColumns (gdColumns order pair gamma q)=gdColumns order pair gamma q := by
  funext l row
  by_cases h27 : l=27
  · subst l; simp [aColumns,aLane]
  · by_cases h28 : l=28
    · subst l; simp [aColumns,aLane]
    · dsimp only [aColumns]
      split_ifs <;> simp [gdColumns,h27,h28]

/-- Actual a-projection and balancing followed by batching; no rank premise. -/
theorem gd_balanced_batch {n r : ℕ} (order : Fin r ≃ (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0)
    (q : Fin r → E) :
    batchedLift order (algebraMap K E) gamma
      (aColumns (balanceColumnsAt pivot inactive (gdColumns order pair gamma q))) =
        balanceCoefficients order pivot inactive q := by
  rw [gd_balancedColumns,gd_aColumns,gd_batched order pair gamma AddedDet]

#print axioms balance_map
#print axioms gd_balancedColumns
#print axioms gd_aColumns
#print axioms gd_balanced_batch
end PTOP.GuardSufficiencyGDBalance

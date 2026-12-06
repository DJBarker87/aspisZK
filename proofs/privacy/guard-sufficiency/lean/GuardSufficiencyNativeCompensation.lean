import GuardSufficiencyGDOwnZero

/-! Native Cramer compensation, tested on one K scalar before the
source-column and local-chart constructions. -/
noncomputable section
namespace PTOP.GuardSufficiencyNativeCompensation
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyCompensation PTOP.LateRowsPivot PTOP.EarlyRows
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
open scoped BigOperators

def NativeCompensationEquation (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) : Prop :=
  ∀ (lane : Fin 29) (z : K), gamma^lane.val*algebraMap K E z -
    gamma^27*algebraMap K E (splitA pair gamma (gamma^lane.val)*z) -
    gamma^28*algebraMap K E (splitB pair gamma (gamma^lane.val)*z)=0

/-- Exactly the native a_lane*z,b_lane*z formula, not a new compensator. -/
theorem native_compensation_scalar_test (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0) :
    NativeCompensationEquation pair gamma := by
  intro lane z
  have h := gd_scalar_test pair gamma AddedDet (gamma^lane.val)
  rw [map_mul,map_mul]
  calc
    _ = (gamma^lane.val -
      (gamma^27*algebraMap K E (splitA pair gamma (gamma^lane.val))+
       gamma^28*algebraMap K E (splitB pair gamma (gamma^lane.val))))*algebraMap K E z := by ring
    _ = 0 := by rw [h]; ring

/-- Batching commutes with the SAME dependent-row projection. -/
theorem batch_balance {n r : ℕ} (order : _root_.Equiv (Fin r) (Fin n → Bool))
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (embedding : K →+* E) (gamma : E) (C : Columns K n) :
    batchedLift order embedding gamma (balanceColumnsAt pivot inactive C) =
      balanceCoefficients order pivot inactive (batchedLift order embedding gamma C) := by
  funext j
  unfold balanceColumnsAt
  have hr : (fun row => batchedLift order embedding gamma C (order.symm row)) =
      (fun row => ∑ l : Fin 29, gamma^l.val*embedding (C l row)) := by
    funext row
    simp [batchedLift,coefficient]
  change (∑ l : Fin 29, gamma^l.val * embedding (balancedAt pivot inactive (C l) (order j))) =
    balancedAt pivot inactive (fun row => batchedLift order embedding gamma C (order.symm row)) (order j)
  rw [hr]
  by_cases hp : order j=pivot
  · simp only [balancedAt,LinearMap.coe_mk,AddHom.coe_mk,hp,ite_true,
      map_neg,map_sum,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp [balancedAt,hp]

#print axioms native_compensation_scalar_test
#print axioms batch_balance
end PTOP.GuardSufficiencyNativeCompensation

import GuardBridgeEarlyMGBalanced2
import GuardBridgeEarlyLinear2

/-! Balanced round wires as a difference of the same actual unit producers. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGBalancedRounds2
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlyLinear2
variable {F : Type*} [Field F] {n : Nat}

theorem oracle_sub (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (a b : Columns F n) :
    linearOracle w dc (a-b) = linearOracle w dc a-linearOracle w dc b := by
  have h : a-b = a+(-1 : F) • b := by ext l r; simp [sub_eq_add_neg]
  rw [h,linearOracle_add,linearOracle_smul]
  simp [sub_eq_add_neg]

theorem rounds_sub (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (O P : List F → F) :
    honestRounds encode n alpha (O-P) = honestRounds encode n alpha O-honestRounds encode n alpha P := by
  have h : O-P = O+(-1 : F) • P := by ext x; simp [sub_eq_add_neg]
  rw [h,honestRounds_add,honestRounds_smul]
  simp [sub_eq_add_neg]

theorem balanced_rounds (encode : (F → F) →ₗ[F] Wire F) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (lane : Fin 29) (pivot row : Fin n → Bool) (I : Finset (Fin n → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F) :
    honestRounds encode n alpha (linearOracle w dc
      (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v)))) =
    honestRounds encode n alpha (linearOracle w dc (Pi.single lane (Pi.single row v))) -
      if row ∈ I then honestRounds encode n alpha (linearOracle w dc (Pi.single lane (Pi.single pivot v))) else 0 := by
  classical
  rw [balance_single_lane,balanced_single pivot row I AddedDirectionNonpivot]
  by_cases h : row ∈ I
  · simp only [if_pos h]
    have hc : (Pi.single lane (Pi.single row v - Pi.single pivot v) : Columns F n) =
        Pi.single lane (Pi.single row v) - Pi.single lane (Pi.single pivot v) := by
      ext l r
      by_cases hl : l = lane <;> simp [Pi.single_apply,hl]
    rw [hc,oracle_sub,rounds_sub]
  · simp only [if_neg h,sub_zero]

#print axioms oracle_sub
#print axioms rounds_sub
#print axioms balanced_rounds
end PTOP.GuardBridgeEarlyMGBalancedRounds2

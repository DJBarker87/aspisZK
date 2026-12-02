import GuardModelPolynomialClosure
import GuardBridgeEarlyLinear2

/-! G1 source-shape dictionary on abstract carriers. Concrete field and row
instances stay opaque when this dictionary is later specialized. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EarlyRows PTOP.GuardBridgeEarlyLinear2
open scoped BigOperators

 theorem mask_unit_expansion {F : Type*} [Field F] {n : Nat}
    (w : Fin 29 → List F → F) (C : Columns F n) :
    (fun x => mask w C x) =
      (fun x => ∑ l : Fin 29, ∑ row : Fin n → Bool,
        C l row*mask w (Pi.single l (Pi.single row 1)) x) := by
  funext x
  simp_rw [PTOP.GuardBridgeEarlyDelta2.mask_single,mul_one]
  unfold mask mle PTOP.GuardBridgeEarlyDelta2.rowWeight
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro lane hl
  apply Finset.sum_congr rfl
  intro row hr
  ring

 theorem mask_prefixDegree_of_units {F : Type*} [Field F] {n : Nat}
    (w : Fin 29 → List F → F)
    (h : ∀ (lane : Fin 29) (row : Fin n → Bool),
      PrefixDegree n (fun x => mask w (Pi.single lane (Pi.single row 1)) x))
    (C : Columns F n) : PrefixDegree n (fun x => mask w C x) := by
  rw [mask_unit_expansion]
  apply prefixDegree_sum Finset.univ _ n
  intro lane hl
  apply prefixDegree_sum Finset.univ _ n
  intro row hr
  exact prefixDegree_smul (C lane row) _ (h lane row)

 theorem linearOracle_aColumns_weights_congr {F : Type*} [Field F] {n : Nat}
    (w z : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (C : Columns F n) (h : ∀ lane, aLane lane → w lane=z lane) :
    linearOracle w dc (aColumns C) = linearOracle z dc (aColumns C) := by
  funext x
  unfold linearOracle
  congr 1
  unfold mask
  apply Finset.sum_congr rfl
  intro lane hl
  by_cases ha : aLane lane
  · rw [h lane ha]
  · have hz : aColumns C lane=0 := by simp [aColumns,ha]
    rw [hz]
    simp [mle]

#print axioms mask_unit_expansion
#print axioms mask_prefixDegree_of_units
#print axioms linearOracle_aColumns_weights_congr
end PTOP.GuardModel

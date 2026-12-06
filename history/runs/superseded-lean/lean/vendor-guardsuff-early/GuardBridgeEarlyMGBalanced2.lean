import GuardBridgeEarlyMGTable

/-! Initial M/G claim for balanced unit directions. This is source-side
algebra, not an identification of the issued weights or search arrays. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGBalanced2
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlyMGTable
open PTOP.GuardBridgeEarlyPolynomialCore PTOP.GuardBridgeEarlyWeightTable
variable {F : Type*} [Field F]

theorem balanced_initial_nonD {n : Nat} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (lane : Fin 29)
    (AddedLaneNonD : lane ≠ 28) (pivot row : Fin n → Bool)
    (I : Finset (Fin n → Bool)) (AddedDirectionNonpivot : row ≠ pivot) (v : F) :
    row14 w dc (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v))) =
      (w lane (booleanPoint row) - if row ∈ I then w lane (booleanPoint pivot) else 0)*v := by
  classical
  change cube n (linearOracle w dc (balanceColumnsAt pivot I
    (Pi.single lane (Pi.single row v)))) = _
  have hz : (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v)) : Columns F n) 28 = 0 := by
    rw [balance_single_lane]
    simp [Pi.single_apply, Ne.symm AddedLaneNonD]
  have ho : linearOracle w dc (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v))) =
      mask w (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v))) := by
    funext x
    change mask w _ x + extraL dc _ _ ((balanceColumnsAt pivot I
      (Pi.single lane (Pi.single row v))) 28) = _
    rw [hz, map_zero, add_zero]
  rw [ho]
  exact cube_mask_balanced_single w lane pivot row I AddedDirectionNonpivot v

theorem m_balanced_initial (tower : Fin 4 → F) (j : Fin 10)
    (pivot row : Fin 10 → Bool) (I : Finset (Fin 10 → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) :
    row14 (weights tower) dc (balanceColumnsAt pivot I (Pi.single (mLane j) (Pi.single row v))) =
      (mWeight tower j (booleanPoint row) - if row ∈ I then mWeight tower j (booleanPoint pivot) else 0)*v := by
  rw [balanced_initial_nonD _ _ _ (by intro h; have := congrArg Fin.val h; dsimp [mLane] at this; omega)
    pivot row I AddedDirectionNonpivot, weights_m]

theorem g_balanced_initial (tower : Fin 4 → F)
    (pivot row : Fin 10 → Bool) (I : Finset (Fin 10 → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F)
    (dc : Column F 10 →ₗ[F] (Fin 56 → F)) :
    row14 (weights tower) dc (balanceColumnsAt pivot I (Pi.single 27 (Pi.single row v))) =
      (gWeight (booleanPoint row) - if row ∈ I then gWeight (booleanPoint pivot) else 0)*v := by
  rw [balanced_initial_nonD _ _ _ (by decide) pivot row I AddedDirectionNonpivot, weights_g]

#print axioms balanced_initial_nonD
#print axioms m_balanced_initial
#print axioms g_balanced_initial
end PTOP.GuardBridgeEarlyMGBalanced2

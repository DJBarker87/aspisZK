import GuardBridgeEarlyPowerLoop

/-! Delta directions in the actual EarlyRows MLE and mask, including the
row-zero compensation used by coverage_column. No native reader attachment. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyDelta2
open PTOP.EarlyRows PTOP.LateRowsPivot
open scoped BigOperators
variable {F : Type*} [Field F] {n : Nat}

def rowWeight (row : Fin n → Bool) (x : List F) : F :=
  ∏ i : Fin n, if row i then x.getD i.val 0 else 1-x.getD i.val 0

theorem mle_single (row : Fin n → Bool) (v : F) (x : List F) :
    mle (Pi.single row v) x = rowWeight row x*v := by
  classical
  simp [mle,rowWeight,Pi.single_apply]

theorem mask_single_lane (w : Fin 29 → List F → F) (lane : Fin 29)
    (v : Column F n) (x : List F) :
    mask w (Pi.single lane v) x = w lane x*mle v x := by
  classical
  unfold mask
  rw [Finset.sum_eq_single lane]
  · simp
  · intro l _ hl
    simp [Pi.single_apply,hl,mle]
  · simp

theorem mask_single (w : Fin 29 → List F → F) (lane : Fin 29)
    (row : Fin n → Bool) (v : F) (x : List F) :
    mask w (Pi.single lane (Pi.single row v)) x =
      w lane x*(rowWeight row x*v) := by
  rw [mask_single_lane,mle_single]

theorem balanced_single (pivot row : Fin n → Bool) (I : Finset (Fin n → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F) :
    balancedAt pivot I (Pi.single row v) =
      Pi.single row v - if row ∈ I then Pi.single pivot v else 0 := by
  classical
  funext r
  by_cases hr : r=pivot
  · subst r
    by_cases hi : row ∈ I <;>
      simp [balancedAt,Pi.single_apply,Ne.symm AddedDirectionNonpivot,hi]
  · by_cases hi : row ∈ I <;> simp [balancedAt,Pi.single_apply,hr,hi]

theorem mle_balanced_single (pivot row : Fin n → Bool)
    (I : Finset (Fin n → Bool)) (AddedDirectionNonpivot : row ≠ pivot)
    (v : F) (x : List F) :
    mle (balancedAt pivot I (Pi.single row v)) x =
      (rowWeight row x - if row ∈ I then rowWeight pivot x else 0)*v := by
  classical
  rw [balanced_single pivot row I AddedDirectionNonpivot]
  change mleL x (_ - _) = _
  rw [map_sub]
  by_cases h : row ∈ I
  · simp only [if_pos h]
    change mle (Pi.single row v) x - mle (Pi.single pivot v) x = _
    rw [mle_single,mle_single]
    ring
  · simp only [if_neg h,map_zero,sub_zero]
    exact mle_single row v x

theorem balance_single_lane (pivot : Fin n → Bool)
    (I : Finset (Fin n → Bool)) (lane : Fin 29) (v : Column F n) :
    balanceColumnsAt pivot I (Pi.single lane v) =
      Pi.single lane (balancedAt pivot I v) := by
  classical
  funext l
  by_cases h : l=lane
  · subst l; simp [balanceColumnsAt]
  · simp [balanceColumnsAt,Pi.single_apply,h]

theorem mask_balanced_single (w : Fin 29 → List F → F)
    (pivot row : Fin n → Bool) (I : Finset (Fin n → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (lane : Fin 29) (v : F) (x : List F) :
    mask w (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v))) x =
      w lane x*((rowWeight row x-if row ∈ I then rowWeight pivot x else 0)*v) := by
  rw [balance_single_lane,mask_single_lane,
    mle_balanced_single pivot row I AddedDirectionNonpivot]

#print axioms mle_single
#print axioms mask_single_lane
#print axioms mask_single
#print axioms balanced_single
#print axioms mle_balanced_single
#print axioms balance_single_lane
#print axioms mask_balanced_single
end PTOP.GuardBridgeEarlyDelta2

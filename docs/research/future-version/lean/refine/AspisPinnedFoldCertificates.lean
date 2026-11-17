import AspisPinnedFinalRecurrence

/-! Width-generic finite fold step. Both the supported interval and zero tail
are proved symbolically, so no generated fold tree is kernel-normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisFuture.StageD

def finiteValues {K : Type} [Zero K] {n : Nat} (v : Fin n → K) (j : Nat) : K :=
  if h : j < n then v ⟨j,h⟩ else 0

theorem finite_fold {K : Type} [Field K] {n : Nat} (r : K)
    (v : Fin (2*n) → K) (u : Fin n → K)
    (cells : ∀ j : Fin n,
      v ⟨2*j.val,by omega⟩ + r*(v ⟨2*j.val+1,by omega⟩-v ⟨2*j.val,by omega⟩) = u j) :
    fold r (finiteValues v) = finiteValues u := by
  funext j
  by_cases hj : j < n
  · simpa only [fold,finiteValues,dif_pos hj,
      dif_pos (show 2*j < 2*n by omega),dif_pos (show 2*j+1 < 2*n by omega)] using cells ⟨j,hj⟩
  · simp only [fold,finiteValues,dif_neg hj,
      dif_neg (show ¬ 2*j < 2*n by omega),dif_neg (show ¬ 2*j+1 < 2*n by omega),
      sub_self,mul_zero,add_zero]

theorem fold_cell {K : Type} [Field K] (a b r d z : K)
    (delta : b-a = d) (cell : a+r*d = z) : a+r*(b-a) = z := by rw [delta,cell]

#print axioms finite_fold
#print axioms fold_cell
end AspisRefine.PinnedArithmetic

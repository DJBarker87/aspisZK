import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace AspisRefine.CompleteV2Guard
open MvPolynomial
variable {F : Type} [CommRing F]
/-- Use each column's own degree instead of n times the largest degree. -/
theorem totalDegree_det_le_columns {σ : Type} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F))
    (D : Fin n → ℕ) (h : ∀ i j, (M i j).totalDegree ≤ D j) :
    M.det.totalDegree ≤ ∑ j, D j := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro p _
  have hp : (∏ i, M (p i) i).totalDegree ≤ ∑ i, D i :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum (fun i _ => h _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, totalDegree_neg]; exact hp
#print axioms totalDegree_det_le_columns
end AspisRefine.CompleteV2Guard

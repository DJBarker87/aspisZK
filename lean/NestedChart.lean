import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! Generic fixed-order Schur elimination. A schedule can be a permutation of
any finite square matrix. No pivot search is performed. Source refinement and
polynomial degrees are paper obligations, not hypotheses hidden in this model. -/
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace NestedChart
variable {F I : Type*} [Field F]

def leading (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  fun i j => A (r i.val) (c j.val)
def right (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) : Matrix (Fin k) (Fin 1) F :=
  fun i _ => A (r i.val) (c k)
def below (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) : Matrix (Fin 1) (Fin k) F :=
  fun _ j => A (r k) (c j.val)
def corner (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) : Matrix (Fin 1) (Fin 1) F :=
  fun _ _ => A (r k) (c k)
def pivot (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) : F :=
  (corner A r c k - below A r c k * (leading A r c k)⁻¹ * right A r c k) 0 0

theorem border (A : Matrix I I F) (r c : ℕ → I) (k : ℕ) :
    (leading A r c (k+1)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (leading A r c k) (right A r c k) (below A r c k) (corner A r c k) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  | inr i =>
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    cases j with
    | inl j => rfl
    | inr j =>
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

/-- The next pivot is the ratio of consecutive leading scheduled minors. -/
theorem det_step (A : Matrix I I F) (r c : ℕ → I) (k : ℕ)
    (h : (leading A r c k).det ≠ 0) :
    (leading A r c (k+1)).det = (leading A r c k).det * pivot A r c k := by
  letI := Matrix.invertibleOfIsUnitDet (leading A r c k) (isUnit_iff_ne_zero.mpr h)
  have hb := congrArg Matrix.det (border A r c k)
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁] at hb
  simpa only [Matrix.invOf_eq_nonsing_inv, Matrix.det_unique, Fin.default_eq_zero, pivot] using hb

def reachesEnd (A : Matrix I I F) (r c : ℕ → I) (n : ℕ) : Prop :=
  ∀ k < n, pivot A r c k ≠ 0

/-- All leading minors nonzero suffices for every no-search Schur step. -/
theorem leading_nonzero_reachesEnd (A : Matrix I I F) (r c : ℕ → I) (n : ℕ)
    (h : ∀ k ≤ n, (leading A r c k).det ≠ 0) : reachesEnd A r c n := by
  intro k hk hp
  have he := det_step A r c k (h k (Nat.le_of_lt hk))
  rw [hp, mul_zero] at he
  exact h (k+1) hk he

/-- Conversely, reaching every step gives nonzero leading scheduled minors. -/
theorem reachesEnd_iff (A : Matrix I I F) (r c : ℕ → I) (n : ℕ) :
    reachesEnd A r c n ↔ ∀ k ≤ n, (leading A r c k).det ≠ 0 := by
  constructor
  · intro hp k hk
    induction k with
    | zero => simp [leading]
    | succ k ih =>
      rw [det_step A r c k (ih (Nat.le_trans (Nat.le_succ k) hk))]
      exact mul_ne_zero (ih (Nat.le_trans (Nat.le_succ k) hk)) (hp k hk)
  · exact leading_nonzero_reachesEnd A r c n

/-- Finite-event union bound, with arbitrary supplied per-event upper bounds. -/
theorem refusal_union_bound {Ω J : Type*} [Fintype J]
    (μ : OuterMeasure Ω) (refuse : Set Ω) (bad : J → Set Ω) (b : J → ENNReal)
    (cover : refuse ⊆ ⋃ j, bad j) (hb : ∀ j, μ (bad j) ≤ b j) :
    μ refuse ≤ ∑ j, b j := by
  exact (measure_mono cover).trans ((measure_iUnion_fintype_le μ bad).trans
    (Finset.sum_le_sum fun j _ => hb j))

#print axioms det_step
#print axioms leading_nonzero_reachesEnd
#print axioms reachesEnd_iff
#print axioms refusal_union_bound
end NestedChart

import R2LAttemptExtraRankPost

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def extraLeadingCombination (rows : Fin 4 → Nat → M31Exact) (rank : Nat)
    (weights : Fin 4 → M31Exact) (k : Nat) : M31Exact :=
  ∑ r : Fin 4, if r.val < rank then weights r * rows r k else 0

def extraLeadingIndependentRows (rows : Fin 4 → Nat → M31Exact) (rank col : Nat) : Prop :=
  ∀ weights : Fin 4 → M31Exact,
    (∀ k : Nat, k < col → extraLeadingCombination rows rank weights k = 0) →
    ∀ r : Fin 4, r.val < rank → weights r = 0

def extraLeadingRows (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) :
    Fin 4 → Nat → M31Exact := fun r k => absM31 (matrix[r.val]!)[k]!

def extraLeadingIndependent (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank col : Nat) : Prop := extraLeadingIndependentRows (extraLeadingRows matrix) rank col

/-- Pure core of adding one normalized echelon row. Independence is tested
only on the processed columns, so old rows need no condition at the new pivot. -/
theorem extra_leading_independent_extend
    (rows nextRows : Fin 4 → Nat → M31Exact) (rank col : Nat) (hr : rank < 4)
    (independent : extraLeadingIndependentRows rows rank col)
    (earlier : ∀ r : Fin 4, r.val < rank → ∀ k : Nat, k < col → nextRows r k = rows r k)
    (newZero : ∀ k : Nat, k < col → nextRows ⟨rank,hr⟩ k = 0)
    (newOne : nextRows ⟨rank,hr⟩ col = 1) :
    extraLeadingIndependentRows nextRows (rank+1) (col+1) := by
  intro weights equations
  have oldEquations : ∀ k : Nat, k < col → extraLeadingCombination rows rank weights k = 0 := by
    intro k hk
    have same : extraLeadingCombination nextRows (rank+1) weights k =
        extraLeadingCombination rows rank weights k := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases old : r.val < rank
      · rw [if_pos (by omega), if_pos old, earlier r old k hk]
      · rw [if_neg old]
        by_cases sameRow : r.val = rank
        · have eqr : r = (⟨rank,hr⟩ : Fin 4) := Fin.ext sameRow
          subst r
          rw [if_pos (by omega), newZero k hk, mul_zero]
        · rw [if_neg (by omega)]
    exact same.symm.trans (equations k (by omega))
  have oldZero := independent weights oldEquations
  have single : extraLeadingCombination nextRows (rank+1) weights col = weights ⟨rank,hr⟩ := by
    unfold extraLeadingCombination
    rw [Finset.sum_eq_single (⟨rank,hr⟩ : Fin 4)]
    · rw [if_pos (show (⟨rank,hr⟩ : Fin 4).val < rank+1 from Nat.lt_succ_self rank), newOne, mul_one]
    · intro r _ different
      by_cases old : r.val < rank
      · rw [if_pos (by omega), oldZero r old, zero_mul]
      · rw [if_neg (by intro h; exact different (Fin.ext (show r.val = rank by omega)))]
    · intro absent; exact False.elim (absent (Finset.mem_univ _))
  intro r hri
  by_cases old : r.val < rank
  · exact oldZero r old
  · have sameRow : r = (⟨rank,hr⟩ : Fin 4) := Fin.ext (show r.val = rank by omega)
    subst r
    exact single.symm.trans (equations col (by omega))

/-- Processing a zero column keeps the same independent leading family. -/
theorem extra_leading_independent_more_columns (rows : Fin 4 → Nat → M31Exact)
    (rank col : Nat) (independent : extraLeadingIndependentRows rows rank col) :
    extraLeadingIndependentRows rows rank (col+1) := by
  intro weights equations
  exact independent weights (fun k hk => equations k (by omega))

#print axioms extra_leading_independent_extend
#print axioms extra_leading_independent_more_columns
end PTOP.R2L
end

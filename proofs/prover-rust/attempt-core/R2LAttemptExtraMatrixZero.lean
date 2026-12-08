import R2LAttemptExtraMatrixInvariant

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- A complete elimination pass extends each trailing row's zero prefix through
the pivot column. Earlier rows are unchanged after field decoding. -/
theorem extra_mask_matrix_loop_zero_prefix (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col row : Usize) (hc : col.val < 5) (hr : row.val ≤ 4)
    (pivot : Array aspis_core.field.M31 5#usize)
    (cm : extraMatrixCanonical matrix)
    (cp : ∀ k : Nat, k < 5 → CanonM31 pivot[k]!)
    (pivotOne : pivot[col.val]! = aspis_core.field.M31.ONE)
    (prefixZero : ∀ r k : Nat, row.val ≤ r → r < 4 → k < col.val →
      absM31 (matrix[r]!)[k]! = 0) :
    ∃ out, prover.extra_mask_full_rank_loop1_loop1 matrix col pivot row = ok out ∧
      extraMatrixCanonical out ∧
      (∀ r k : Nat, r < row.val → k < 5 →
        absM31 (out[r]!)[k]! = absM31 (matrix[r]!)[k]!) ∧
      (∀ r k : Nat, row.val ≤ r → r < 4 → k ≤ col.val → absM31 (out[r]!)[k]! = 0) := by
  let Inv := fun (n : Nat) (m : Array (Array aspis_core.field.M31 5#usize) 4#usize) =>
    row.val ≤ n ∧ extraMatrixCanonical m ∧
    (∀ r k : Nat, r < row.val → k < 5 →
      absM31 (m[r]!)[k]! = absM31 (matrix[r]!)[k]!) ∧
    (∀ r k : Nat, row.val ≤ r → r < 4 → k < col.val → absM31 (m[r]!)[k]! = 0) ∧
    (∀ r : Nat, row.val ≤ r → r < n → r < 4 → absM31 (m[r]!)[col.val]! = 0)
  have step : ∀ m r, r.val < 4 → Inv r.val m →
      Inv (r.val+1) (extraEliminateMatrixCell m col pivot r) := by
    intro m r hri inv
    obtain ⟨lower, canonical, earlier, prefixFact, processed⟩ := inv
    obtain ⟨canonical1, field⟩ := extra_matrix_cell_field platform m col r hc hri pivot canonical cp
    refine ⟨by omega, canonical1, ?_, ?_, ?_⟩
    · intro t k ht hk
      rw [field t k (by omega) hk, if_neg (by omega)]
      exact earlier t k ht hk
    · intro t k ht hti hk
      rw [field t k hti (by omega), if_neg (by omega)]
      exact prefixFact t k ht hti hk
    · intro t ht htn hti
      rw [field t col.val hti hc]
      by_cases same : t = r.val
      · simp only [same, le_refl, and_self, ite_true, pivotOne, absM31_one, mul_one, sub_self]
      · rw [if_neg (by exact fun h => same h.1)]
        exact processed t ht (by omega) hti
  have initial : Inv row.val matrix :=
    ⟨le_refl _, cm, by intros; rfl, prefixZero, by intros; omega⟩
  obtain ⟨out, hout, post⟩ := extra_matrix_loop_invariant platform col hc pivot Inv step
    (4-row.val) matrix row (by omega) initial
  refine ⟨out, ?_, post.2.1, post.2.2.1, ?_⟩
  · rw [extra_mask_matrix_loop_spec platform]
    exact hout
  · intro r k hstart hri hk
    by_cases same : k = col.val
    · subst k; exact post.2.2.2.2 r hstart hri hri
    · exact post.2.2.2.1 r k hstart hri (by omega)

#print axioms extra_mask_matrix_loop_zero_prefix
end PTOP.R2L
end

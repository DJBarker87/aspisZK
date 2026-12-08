import R2LAttemptExtraIndependentLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The finite coefficient invariant supplies ordinary linear independence
of the leading mathematical rows. No source execution is involved in this core. -/
theorem extra_leading_linear_independent
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (rank : Nat)
    (independent : extraLeadingIndependent matrix rank 5) :
    LinearIndependent M31Exact
      (fun r : {r : Fin 4 // r.val < rank} => extraMatrixRows matrix r.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let weights : Fin 4 → M31Exact := fun r => if h : r.val < rank then g ⟨r,h⟩ else 0
  have equations : ∀ k : Nat, k < 5 → extraLeadingCombination (extraLeadingRows matrix) rank weights k = 0 := by
    intro k hk
    have sumEq : extraLeadingCombination (extraLeadingRows matrix) rank weights k =
        ∑ r : {r : Fin 4 // r.val < rank}, g r * absM31 (matrix[r.1.val]!)[k]! := by
      apply Finset.sum_congr_set {r : Fin 4 | r.val < rank}
      · intro r hr
        simp only [Set.mem_setOf_eq] at hr
        simp only [weights, hr, dif_pos, ite_true, extraLeadingRows]
      · intro r hr
        simp only [Set.mem_setOf_eq] at hr
        simp only [hr, ite_false]
    rw [sumEq]
    have coord := congrFun hg (⟨k,hk⟩ : Fin 5)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      extraMatrixRows, extraRowValue] using coord
  have zero := independent weights equations
  intro r
  simpa only [weights, dif_pos r.2] using zero r.1 r.2

/-- A zero trailing block and independent leading rows identify the actual
row-span dimension. The rank may be zero. -/
theorem extra_echelon_linear_rank
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (rank : Nat)
    (hr : rank ≤ 4) (zeros : extraTrailingZero matrix rank 5)
    (independent : extraLeadingIndependent matrix rank 5) :
    Module.finrank M31Exact (extraMatrixSpan matrix) = rank := by
  have hli := extra_leading_linear_independent matrix rank independent
  have spanEq : extraMatrixSpan matrix = Submodule.span M31Exact
      (Set.range (fun r : {r : Fin 4 // r.val < rank} => extraMatrixRows matrix r.1)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨r, rfl⟩
      by_cases leading : r.val < rank
      · exact Submodule.subset_span ⟨⟨r,leading⟩, rfl⟩
      · have rowZero : extraMatrixRows matrix r = 0 := by
          funext k
          exact zeros r.val k.val (by omega) r.isLt k.isLt
        rw [rowZero]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro v ⟨r, rfl⟩
      exact Submodule.subset_span ⟨r.1,rfl⟩
  rw [spanEq, finrank_span_eq_card hli, Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

/-- Starting the exact emitted loop at (col,rank)=(0,0) returns the mathematical
rank on every canonical matrix. No nonzero-inverse or successful-run premise. -/
theorem extra_mask_rank_counter_eq (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (canonical : extraMatrixCanonical matrix) :
    ∃ rank, prover.extra_mask_full_rank_loop1 matrix 0#usize 0#usize = ok rank ∧
      rank.val ≤ 4 ∧ rank.val = Module.finrank M31Exact (extraMatrixSpan matrix) := by
  obtain ⟨rank, out, hout, lower, upper, co, zo, span, ind⟩ :=
    extra_mask_rank_loop_independent platform 5 matrix 0#usize 0#usize (by decide) (by decide)
      canonical (by intro r k hr hri hk; change k < 0 at hk; omega)
      (by intro weights equations r hr; change r.val < 0 at hr; omega)
  refine ⟨rank, hout, upper, ?_⟩
  rw [← span, extra_echelon_linear_rank out rank.val upper zo ind]

#print axioms extra_leading_linear_independent
#print axioms extra_echelon_linear_rank
#print axioms extra_mask_rank_counter_eq
end PTOP.R2L
end

import R2LAttemptExtraRankInvariant
import R2LAttemptExtraRankLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Every active outer step succeeds on canonical echelon input. The only
inverse is reached after the exact first-nonzero scan and swap. -/
theorem extra_mask_rank_body_invariant (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col rank : Usize) (hc : col.val < 5) (hr : rank.val < 4)
    (cm : extraMatrixCanonical matrix) (zeros : extraTrailingZero matrix rank.val col.val) :
    ∃ out nextRank,
      prover.extra_mask_full_rank_loop1.body matrix col rank =
        ok (.cont (out, Usize.wrapping_add col 1#usize, nextRank)) ∧
      extraMatrixCanonical out ∧ extraTrailingZero out nextRank.val (col.val+1) ∧
      extraMatrixSpan out = extraMatrixSpan matrix ∧
      rank.val ≤ nextRank.val ∧ nextRank.val ≤ rank.val+1 := by
  obtain ⟨pivot, hpivot, lower, upper, skipped, found⟩ :=
    extra_mask_pivot_minimal platform matrix col rank hc (by omega)
  by_cases hp : pivot < 4#usize
  · obtain ⟨swapped, inverse, normalized, out, hswap, hinv, hnorm, helim, co, zo, span⟩ :=
      extra_mask_pivot_arm_invariant platform matrix rank pivot col hr hp hc lower cm zeros (found hp)
    have next : (Usize.wrapping_add rank 1#usize).val = rank.val+1 := by
      simpa only [show (1#usize).val = 1 from rfl] using
        I2.wrap_add_small platform rank 1#usize (by change rank.val+1 < 65536; omega)
    refine ⟨out, Usize.wrapping_add rank 1#usize, ?_, co, ?_, span, ?_, ?_⟩
    · simp only [prover.extra_mask_full_rank_loop1.body, show col < 5#usize from hc,
        show rank < 4#usize from hr, ite_true, hpivot, bind_ok, hp, hswap]
      rw [I2.idx_ok29 swapped rank hr, bind_ok, hinv, bind_ok, hnorm, bind_ok,
        guard_update_ok (n := 4#usize) _ rank _ hr, bind_ok]
      simp only [lift, bind_ok, helim]
    · rw [next]; exact zo
    · rw [next]; omega
    · rw [next]
  · refine ⟨matrix, rank, ?_, cm, ?_, rfl, le_refl _, Nat.le_succ _⟩
    · simp only [prover.extra_mask_full_rank_loop1.body, show col < 5#usize from hc,
        show rank < 4#usize from hr, ite_true, hpivot, bind_ok, hp, ite_false, lift]
    · have endpoint : pivot.val = 4 := by change ¬pivot.val < 4 at hp; omega
      intro r k lowerR hri hk
      by_cases before : k < col.val
      · exact zeros r k lowerR hri before
      · have atCol : k = col.val := by omega
        subst k
        rw [skipped r lowerR (by rw [endpoint]; exact hri), absM31_zero]

/-- Whole-loop canonical/echelon certificate. No successful-run or nonzero
inverse hypothesis is assumed. Leading-row independence is still separate. -/
theorem extra_mask_rank_loop_invariant (platform : I1.PlatformWord64) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col rank : Usize) (budget : col.val+fuel = 5) (hr : rank.val ≤ 4)
    (cm : extraMatrixCanonical matrix) (zeros : extraTrailingZero matrix rank.val col.val) :
    ∃ result out, prover.extra_mask_full_rank_loop1 matrix col rank = ok result ∧
      rank.val ≤ result.val ∧ result.val ≤ 4 ∧ extraMatrixCanonical out ∧
      extraTrailingZero out result.val 5 ∧ extraMatrixSpan out = extraMatrixSpan matrix := by
  induction fuel generalizing matrix col rank with
  | zero =>
    have endpoint : col.val = 5 := by omega
    refine ⟨rank, matrix, ?_, le_refl _, hr, cm, ?_, rfl⟩
    · rw [extra_mask_rank_loop_step]
      simp only [prover.extra_mask_full_rank_loop1.body, show ¬col < 5#usize by change ¬col.val < 5; omega,
        ite_false, bind_ok]
    · rw [← endpoint]; exact zeros
  | succ fuel ih =>
    by_cases active : rank.val < 4
    · have hc : col.val < 5 := by omega
      obtain ⟨nextMatrix, nextRank, body, canonical, prefixZero, span, lower, upper⟩ :=
        extra_mask_rank_body_invariant platform matrix col rank hc active cm zeros
      have next : (Usize.wrapping_add col 1#usize).val = col.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform col 1#usize (by change col.val+1 < 65536; omega)
      obtain ⟨result, out, hout, lower1, upper1, co, zo, span1⟩ := ih
        nextMatrix (Usize.wrapping_add col 1#usize) nextRank (by rw [next]; omega)
        (by omega) canonical (by rw [next]; exact prefixZero)
      refine ⟨result, out, ?_, by omega, upper1, co, zo, span1.trans span⟩
      rw [extra_mask_rank_loop_step, body, bind_ok]
      exact hout
    · have endpoint : rank.val = 4 := by omega
      refine ⟨rank, matrix, ?_, le_refl _, hr, cm, ?_, rfl⟩
      · rw [extra_mask_rank_loop_step]
        simp only [prover.extra_mask_full_rank_loop1.body,
          show col < 5#usize by change col.val < 5; omega,
          show ¬rank < 4#usize from active, ite_true, ite_false, bind_ok]
      · intro r k lower hri hk
        omega

#print axioms extra_mask_rank_body_invariant
#print axioms extra_mask_rank_loop_invariant
end PTOP.R2L
end

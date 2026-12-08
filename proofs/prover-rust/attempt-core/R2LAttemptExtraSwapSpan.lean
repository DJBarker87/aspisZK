import R2LAttemptExtraMatrixSpan
import R2LAttemptExtraSwapPost

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def extraSwapIndex {I : Type} [DecidableEq I] (i p r : I) : I :=
  if r = i then p else if r = p then i else r

/-- The permutation core includes coincident selected indices. -/
theorem extra_swap_index_involutive {I : Type} [DecidableEq I] (i p r : I) :
    extraSwapIndex i p (extraSwapIndex i p r) = r := by
  by_cases ri : r = i
  · subst r
    by_cases ip : i = p
    · subst p; simp only [extraSwapIndex, ite_true]
    · simp only [extraSwapIndex, ip, Ne.symm ip, ite_false, ite_true]
  · by_cases rp : r = p
    · subst r
      simp only [extraSwapIndex, ri, Ne.symm ri, ite_false, ite_true]
    · simp only [extraSwapIndex, ri, rp, ite_false]

/-- Row span is invariant under the literal two-row permutation. -/
theorem extra_rowspan_swap {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (rows : I → V) (i p : I) :
    Submodule.span K (Set.range (fun r => rows (extraSwapIndex i p r))) =
      Submodule.span K (Set.range rows) := by
  have ranges : Set.range (fun r => rows (extraSwapIndex i p r)) = Set.range rows := by
    ext v
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨extraSwapIndex i p r, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨extraSwapIndex i p r, ?_⟩
      change rows (extraSwapIndex i p (extraSwapIndex i p r)) = rows r
      rw [extra_swap_index_involutive]
  rw [ranges]

/-- The exact emitted complete swap preserves matrix row span, without
assuming distinct rows, canonical words or a reached successful result. -/
theorem extra_mask_swap_preserves_span (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot : Usize) (hr : rank.val < 4) (hp : pivot.val < 4) :
    ∃ out, prover.extra_mask_swap_rows matrix rank pivot = ok out ∧
      extraMatrixSpan out = extraMatrixSpan matrix := by
  obtain ⟨out, hout, post⟩ := extra_mask_swap_rows_readback platform matrix rank pivot hr hp
  refine ⟨out, hout, ?_⟩
  let i : Fin 4 := ⟨rank.val, hr⟩
  let p : Fin 4 := ⟨pivot.val, hp⟩
  have rows : extraMatrixRows out = fun r => extraMatrixRows matrix (extraSwapIndex i p r) := by
    funext r k
    have read := congrArg absM31 (post r.val k.val k.isLt)
    by_cases ri : r = i
    · subst r
      simpa only [extraMatrixRows, extraRowValue, extraSwapIndex, i, p, ite_true] using read
    · have nri : r.val ≠ rank.val := by intro h; exact ri (Fin.ext h)
      by_cases rp : r = p
      · subst r
        simpa only [extraMatrixRows, extraRowValue, extraSwapIndex, i, p, ri, nri, ite_false, ite_true] using read
      · have nrp : r.val ≠ pivot.val := by intro h; exact rp (Fin.ext h)
        simpa only [extraMatrixRows, extraRowValue, extraSwapIndex, i, p, ri, rp, nri, nrp, ite_false] using read
  unfold extraMatrixSpan
  rw [rows]
  exact extra_rowspan_swap (extraMatrixRows matrix) i p

#print axioms extra_swap_index_involutive
#print axioms extra_rowspan_swap
#print axioms extra_mask_swap_preserves_span
end PTOP.R2L
end

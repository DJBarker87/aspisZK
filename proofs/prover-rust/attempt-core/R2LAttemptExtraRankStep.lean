import R2LAttemptExtraMatrix
import R2LAttemptExtraSwapLoop
import R2LAttemptGuardPivot

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- One symbolic column step. The emitted raw inverse is deliberately retained:
its assertion/panic behaviour is not replaced by total field inversion. All
other inner loops are the already source-attached bounded models. -/
def extraRankStepModel
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col rank : Usize) :
    Result (ControlFlow ((Array (Array aspis_core.field.M31 5#usize) 4#usize) × Usize × Usize) Usize) := do
  if col < 5#usize then
    if rank < 4#usize then
      let pivot ← extraMaskPivotModel matrix col (4-rank.val) rank
      if pivot < 4#usize then
        let swapped ← extraSwapModel rank pivot 5 matrix 0#usize
        let pivotRow := swapped[rank.val]!
        let inverse ← aspis_core.field.M31.inv pivotRow[col.val]!
        let normalized := extraRowModel (fun _ x => guardProductWord x inverse) (5-col.val) pivotRow col
        let nextRow := Usize.wrapping_add rank 1#usize
        let eliminated ← extraEliminateMatrixModel col normalized (4-nextRow.val)
          (swapped.set rank normalized) nextRow
        ok (.cont (eliminated, Usize.wrapping_add col 1#usize, nextRow))
      else ok (.cont (matrix, Usize.wrapping_add col 1#usize, rank))
    else ok (.done rank)
  else ok (.done rank)

/-- Full result equation for every raw matrix and starting index. This is an
operational specification; field/rank attachment requires canonical invariants. -/
theorem extra_mask_rank_body_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col rank : Usize) :
    prover.extra_mask_full_rank_loop1.body matrix col rank = extraRankStepModel matrix col rank := by
  by_cases hc : col < 5#usize
  · by_cases hr : rank < 4#usize
    · simp only [prover.extra_mask_full_rank_loop1.body, extraRankStepModel, hc, hr, ite_true]
      rw [extra_mask_pivot_loop_spec platform]
      apply congrArg (fun g => extraMaskPivotModel matrix col (4-rank.val) rank >>= g)
      funext pivot
      by_cases hp : pivot < 4#usize
      · simp only [hp, ite_true]
        rw [extra_mask_swap_rows_spec platform]
        apply congrArg (fun g => extraSwapModel rank pivot 5 matrix 0#usize >>= g)
        funext swapped
        rw [I2.idx_ok29 swapped rank hr, bind_ok]
        unfold prover.extra_mask_pivot_inverse
        rw [I2.idx_ok29 (swapped[rank.val]!) col hc, bind_ok]
        apply congrArg (fun g => aspis_core.field.M31.inv (swapped[rank.val]!)[col.val]! >>= g)
        funext inverse
        rw [extra_mask_normalize_row_spec platform, bind_ok]
        rw [guard_update_ok (n := 4#usize) _ rank _ hr, bind_ok]
        simp only [lift, bind_ok]
        rw [extra_mask_matrix_loop_spec platform]
      · simp only [hp, ite_false, lift, bind_ok]
    · simp only [prover.extra_mask_full_rank_loop1.body, extraRankStepModel, hc, hr, ite_true, ite_false]
  · simp only [prover.extra_mask_full_rank_loop1.body, extraRankStepModel, hc, ite_false]

#print axioms extra_mask_rank_body_spec
end PTOP.R2L
end

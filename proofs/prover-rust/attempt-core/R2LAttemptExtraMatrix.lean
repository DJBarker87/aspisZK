import R2LAttemptExtraRowLoops
import R2LAttemptExtraSwapCell
import PathFrame

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- One exact trailing-row elimination, with the factor read from the current
matrix and the pivot row kept fixed as in the source. -/
def extraEliminateMatrixCell
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col : Usize) (pivot : Array aspis_core.field.M31 5#usize) (row : Usize) :=
  let target := matrix[row.val]!
  let factor := target[col.val]!
  matrix.set row (extraRowModel
    (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!))
    (5-col.val) target col)

/-- All outcomes of one emitted matrix elimination step. The column read
can fail before the row writer; a stopped row performs no column read. -/
theorem extra_mask_matrix_body_spec (platform : I1.PlatformWord64)
    (col : Usize) (pivot : Array aspis_core.field.M31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (row : Usize) :
    prover.extra_mask_full_rank_loop1_loop1.body col pivot matrix row =
      if row < 4#usize then
        if col.val < 5 then
          ok (.cont (extraEliminateMatrixCell matrix col pivot row,
            Usize.wrapping_add row 1#usize))
        else fail .arrayOutOfBounds
      else ok (.done matrix) := by
  by_cases hr : row < 4#usize
  · have hri : row.val < 4 := hr
    simp only [prover.extra_mask_full_rank_loop1_loop1.body, hr, ite_true]
    rw [I2.idx_ok29 matrix row hri, bind_ok]
    by_cases hc : col.val < 5
    · simp only [hc, ite_true]
      rw [I2.idx_ok29 matrix[row.val]! col hc, bind_ok,
        extra_mask_eliminate_row_spec platform, bind_ok,
        guard_update_ok (n := 4#usize) _ row _ hri, bind_ok]
      simp only [lift, bind_ok, extraEliminateMatrixCell]
    · simp only [hc, ite_false]
      rw [guard_index_invalid matrix[row.val]! col (by change 5 ≤ col.val; omega), bind_fail]
  · simp only [prover.extra_mask_full_rank_loop1_loop1.body, hr, ite_false]

/-- Finite trailing-row elimination with explicit column failures. -/
def extraEliminateMatrixModel (col : Usize) (pivot : Array aspis_core.field.M31 5#usize) :
    Nat → Array (Array aspis_core.field.M31 5#usize) 4#usize → Usize →
      Result (Array (Array aspis_core.field.M31 5#usize) 4#usize)
  | 0, matrix, _ => ok matrix
  | fuel+1, matrix, row =>
    if row < 4#usize then
      if col.val < 5 then
        extraEliminateMatrixModel col pivot fuel
          (extraEliminateMatrixCell matrix col pivot row) (Usize.wrapping_add row 1#usize)
      else fail .arrayOutOfBounds
    else ok matrix

theorem extra_mask_matrix_loop_step
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (pivot : Array aspis_core.field.M31 5#usize) (row : Usize) :
    prover.extra_mask_full_rank_loop1_loop1 matrix col pivot row = (do
      let flow ← prover.extra_mask_full_rank_loop1_loop1.body col pivot matrix row
      match flow with
      | .cont next => prover.extra_mask_full_rank_loop1_loop1 next.1 col pivot next.2
      | .done out => ok out) := by
  unfold prover.extra_mask_full_rank_loop1_loop1
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_full_rank_loop1_loop1.body col pivot matrix row >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

/-- The fuel invariant excludes truncation, with all malformed indices kept. -/
theorem extra_mask_matrix_loop_fuel (platform : I1.PlatformWord64)
    (col : Usize) (pivot : Array aspis_core.field.M31 5#usize) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (row : Usize)
    (budget : 4 ≤ row.val + fuel) :
    prover.extra_mask_full_rank_loop1_loop1 matrix col pivot row =
      extraEliminateMatrixModel col pivot fuel matrix row := by
  induction fuel generalizing matrix row with
  | zero =>
    have stop : ¬row < 4#usize := by change ¬row.val < 4; omega
    rw [extra_mask_matrix_loop_step]
    simp only [extra_mask_matrix_body_spec platform, extraEliminateMatrixModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_matrix_loop_step]
    by_cases hr : row < 4#usize
    · by_cases hc : col.val < 5
      · have next : (Usize.wrapping_add row 1#usize).val = row.val + 1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform row 1#usize
              (by change row.val+1 < 65536; change row.val < 4 at hr; omega)
        have budget1 : 4 ≤ (Usize.wrapping_add row 1#usize).val + fuel := by rw [next]; omega
        simp only [extra_mask_matrix_body_spec platform, extraEliminateMatrixModel, hr, hc, ite_true, bind_ok]
        exact ih _ _ budget1
      · simp only [extra_mask_matrix_body_spec platform, extraEliminateMatrixModel, hr, hc, ite_true, ite_false, bind_fail]
    · simp only [extra_mask_matrix_body_spec platform, extraEliminateMatrixModel, hr, ite_false, bind_ok]

/-- Complete result of the exact emitted trailing-row elimination loop. -/
theorem extra_mask_matrix_loop_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (pivot : Array aspis_core.field.M31 5#usize) (row : Usize) :
    prover.extra_mask_full_rank_loop1_loop1 matrix col pivot row =
      extraEliminateMatrixModel col pivot (4-row.val) matrix row := by
  exact extra_mask_matrix_loop_fuel platform col pivot (4-row.val) matrix row (by omega)

#print axioms extra_mask_matrix_body_spec
#print axioms extra_mask_matrix_loop_step
#print axioms extra_mask_matrix_loop_fuel
#print axioms extra_mask_matrix_loop_spec
end PTOP.R2L
end

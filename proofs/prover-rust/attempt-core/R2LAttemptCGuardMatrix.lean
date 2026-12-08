import R2LAttemptCWeightWrite

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev GuardMatrix := Array (Array aspis_core.field.M31 258#usize) 112#usize

/-- A matrix column is read at the source transpose, with both bounds explicit. -/
def guardReadAction (matrix : GuardMatrix) (j : Usize) (column : WeightColumn)
    (i : Usize) : Result WeightColumn :=
  if i.val < 112 then
    if j.val < 258 then ok (column.set i (matrix[i.val]!)[j.val]!)
    else fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

theorem guard_read_body_spec (matrix : GuardMatrix) (j n : Usize)
    (column : WeightColumn) (i : Usize) :
    prover.guard_read_column_loop.body matrix j n column i =
      indexedStep n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardReadAction matrix j) column i := by
  by_cases run : i < n
  · simp only [prover.guard_read_column_loop.body, indexedStep,run,
      show i.val < n.val from run,ite_true,guardReadAction]
    by_cases bi : i.val < 112
    · rw [I2.idx_ok29 matrix i bi,bind_ok]
      by_cases bj : j.val < 258
      · rw [I2.idx_ok29 matrix[i.val]! j bj,bind_ok,guard_update_ok column i _ bi,bind_ok]
        simp only [bi,bj,ite_true,lift,bind_ok]
      · rw [guard_index_invalid _ j (by change 258 ≤ j.val;omega),bind_fail]
        simp only [bi,bj,ite_true,ite_false,bind_fail]
    · rw [guard_index_invalid matrix i (by change 112 ≤ i.val;omega),bind_fail]
      simp only [bi,ite_false,bind_fail]
  · simp only [prover.guard_read_column_loop.body,indexedStep,run,
      show ¬i.val<n.val from run,ite_false]

theorem guard_read_loop_spec (column : WeightColumn) (matrix : GuardMatrix) (j n i : Usize) :
    prover.guard_read_column_loop column matrix j n i =
      indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardReadAction matrix j) (n.val-i.val) column i := by
  unfold prover.guard_read_column_loop
  simp only [guard_read_body_spec]
  exact indexed_loop_spec n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
    (guardReadAction matrix j) (fun k h => usize_successor_below k n h) column i

theorem guard_read_column_spec (column : WeightColumn) (matrix : GuardMatrix) (j n : Usize) :
    prover.guard_read_column column matrix j n =
      indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardReadAction matrix j) n.val column 0#usize := by
  exact guard_read_loop_spec column matrix j n 0#usize

/-- Raw matrix insertion, preserving every other row and position. -/
def guardMatrixWrite (matrix : GuardMatrix) (column : WeightColumn) (atIndex i : Usize) :
    Result GuardMatrix :=
  if i.val < 112 then
    if atIndex.val < 258 then
      ok (matrix.set i (matrix[i.val]!.set atIndex column[i.val]!))
    else fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

theorem guard_matrix_cell_spec (matrix : GuardMatrix) (column : WeightColumn) (atIndex i : Usize) :
    prover.guard_matrix_cell matrix column atIndex i = guardMatrixWrite matrix column atIndex i := by
  unfold prover.guard_matrix_cell
  by_cases bi : i.val < 112
  · rw [I2.idx_ok29 matrix i bi,bind_ok,I2.idx_ok29 column i bi,bind_ok]
    by_cases ba : atIndex.val < 258
    · rw [guard_update_ok matrix[i.val]! atIndex column[i.val]! ba,bind_ok,guard_update_ok matrix i _ bi]
      simp only [guardMatrixWrite,bi,ba,ite_true]
    · have length : matrix[i.val]!.val.length = 258 := matrix[i.val]!.property
      have absent : matrix[i.val]!.val[atIndex.val]? = none := by
        simp only [List.getElem?_eq_none_iff];omega
      simp only [Array.update,Array.getElem?_Usize_eq,absent,bind_fail,guardMatrixWrite,bi,ba,ite_true,ite_false]
  · rw [guard_index_invalid matrix i (by change 112 ≤ i.val;omega),bind_fail]
    simp only [guardMatrixWrite,bi,ite_false]

theorem guard_matrix_body_spec (column : WeightColumn) (atIndex n : Usize)
    (matrix : GuardMatrix) (i : Usize) :
    prover.guard_matrix_column_loop.body column atIndex n matrix i =
      indexedStep n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (fun m k => guardMatrixWrite m column atIndex k) matrix i := by
  by_cases run : i < n
  · simp only [prover.guard_matrix_column_loop.body,indexedStep,run,show i.val<n.val from run,
      ite_true,guard_matrix_cell_spec,lift,bind_ok]
  · simp only [prover.guard_matrix_column_loop.body,indexedStep,run,show ¬i.val<n.val from run,ite_false]

theorem guard_matrix_loop_spec (matrix : GuardMatrix) (column : WeightColumn) (atIndex n i : Usize) :
    prover.guard_matrix_column_loop matrix column atIndex n i =
      indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (fun m k => guardMatrixWrite m column atIndex k) (n.val-i.val) matrix i := by
  unfold prover.guard_matrix_column_loop
  simp only [guard_matrix_body_spec]
  exact indexed_loop_spec n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
    (fun m k => guardMatrixWrite m column atIndex k) (fun k h => usize_successor_below k n h) matrix i

theorem guard_matrix_column_spec (matrix : GuardMatrix) (column : WeightColumn) (atIndex n : Usize) :
    prover.guard_matrix_column matrix column atIndex n =
      indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (fun m k => guardMatrixWrite m column atIndex k) n.val matrix 0#usize := by
  exact guard_matrix_loop_spec matrix column atIndex n 0#usize

#print axioms guard_read_body_spec
#print axioms guard_read_loop_spec
#print axioms guard_read_column_spec
#print axioms guard_matrix_cell_spec
#print axioms guard_matrix_body_spec
#print axioms guard_matrix_loop_spec
#print axioms guard_matrix_column_spec
end PTOP.R2L.C
end

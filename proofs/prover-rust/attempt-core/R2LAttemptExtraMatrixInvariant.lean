import R2LAttemptExtraMatrix
import R2LAttemptExtraMatrixSpan

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Induction principle for the exact trailing-row loop. The invariant is
indexed by the next unprocessed row; no successful execution is assumed. -/
theorem extra_matrix_loop_invariant (platform : I1.PlatformWord64)
    (col : Usize) (hc : col.val < 5)
    (pivot : Array aspis_core.field.M31 5#usize)
    (Inv : Nat → Array (Array aspis_core.field.M31 5#usize) 4#usize → Prop)
    (step : ∀ matrix row, row.val < 4 → Inv row.val matrix →
      Inv (row.val+1) (extraEliminateMatrixCell matrix col pivot row))
    (fuel : Nat) (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (row : Usize) (budget : row.val + fuel = 4) (initial : Inv row.val matrix) :
    ∃ out, extraEliminateMatrixModel col pivot fuel matrix row = ok out ∧ Inv 4 out := by
  induction fuel generalizing matrix row with
  | zero =>
    refine ⟨matrix, rfl, ?_⟩
    simpa only [Nat.add_zero] using budget ▸ initial
  | succ fuel ih =>
    have hr : row.val < 4 := by omega
    have next : (Usize.wrapping_add row 1#usize).val = row.val+1 := by
      simpa only [show (1#usize).val = 1 from rfl] using
        I2.wrap_add_small platform row 1#usize (by change row.val+1 < 65536; omega)
    obtain ⟨out, hout, post⟩ := ih
      (extraEliminateMatrixCell matrix col pivot row) (Usize.wrapping_add row 1#usize)
      (by rw [next]; omega) (by rw [next]; exact step matrix row hr initial)
    refine ⟨out, ?_, post⟩
    simpa only [extraEliminateMatrixModel, show row < 4#usize from hr, hc, ite_true] using hout

def extraMatrixCanonical (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) : Prop :=
  ∀ r k : Nat, r < 4 → k < 5 → CanonM31 (matrix[r]!)[k]!

/-- One native trailing-row replacement has exact field readback and preserves
canonical words. This pure cell is tied to the emitted row operation. -/
theorem extra_matrix_cell_field (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col row : Usize) (hc : col.val < 5) (hr : row.val < 4)
    (pivot : Array aspis_core.field.M31 5#usize)
    (cm : extraMatrixCanonical matrix)
    (cp : ∀ k : Nat, k < 5 → CanonM31 pivot[k]!) :
    extraMatrixCanonical (extraEliminateMatrixCell matrix col pivot row) ∧
    ∀ r k : Nat, r < 4 → k < 5 →
      absM31 ((extraEliminateMatrixCell matrix col pivot row)[r]!)[k]! =
        if r = row.val ∧ col.val ≤ k then
          absM31 (matrix[r]!)[k]! - absM31 (matrix[r]!)[col.val]! * absM31 pivot[k]!
        else absM31 (matrix[r]!)[k]! := by
  obtain ⟨out, hout, post⟩ := extra_mask_eliminate_row_field platform
    matrix[row.val]! pivot (matrix[row.val]!)[col.val]! col
    (cm row.val · hr) cp (cm _ _ hr hc)
  have model := extra_mask_eliminate_row_spec platform matrix[row.val]! pivot
    (matrix[row.val]!)[col.val]! col
  have eqout : extraRowModel
      (fun k x => guardDifferenceWord x (guardProductWord (matrix[row.val]!)[col.val]! pivot[k]!))
      (5-col.val) matrix[row.val]! col = out := by
    exact Result.ok_injective (model.symm.trans hout)
  have cell : extraEliminateMatrixCell matrix col pivot row = matrix.set row out := by
    exact congrArg (matrix.set row) eqout
  rw [cell]
  constructor
  · intro r k hri hk
    rw [guard_set_read matrix row r out hr]
    by_cases same : r = row.val
    · subst r; simpa only [ite_true] using (post k hk).1
    · simpa only [same, ite_false] using cm r k hri hk
  · intro r k hri hk
    rw [guard_set_read matrix row r out hr]
    by_cases same : r = row.val
    · subst r
      simpa only [ite_true, true_and] using (post k hk).2
    · simp only [same, false_and, ite_false]

/-- A complete source elimination pass preserves row span, canonicality and
the fixed pivot row. Canonicality/prefix-zero are explicit input invariants. -/
theorem extra_mask_matrix_loop_preserves_span (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col pivot row : Usize) (hc : col.val < 5) (hp : pivot.val < row.val)
    (hr : row.val ≤ 4) (cm : extraMatrixCanonical matrix)
    (prefixZero : ∀ k : Nat, k < col.val → absM31 (matrix[pivot.val]!)[k]! = 0) :
    ∃ out, prover.extra_mask_full_rank_loop1_loop1 matrix col matrix[pivot.val]! row = ok out ∧
      extraMatrixCanonical out ∧ out[pivot.val]! = matrix[pivot.val]! ∧
      extraMatrixSpan out = extraMatrixSpan matrix := by
  have hpi : pivot.val < 4 := by omega
  let Inv := fun (n : Nat) (m : Array (Array aspis_core.field.M31 5#usize) 4#usize) =>
    pivot.val < n ∧ extraMatrixCanonical m ∧ m[pivot.val]! = matrix[pivot.val]! ∧
      extraMatrixSpan m = extraMatrixSpan matrix
  have step : ∀ m r, r.val < 4 → Inv r.val m →
      Inv (r.val+1) (extraEliminateMatrixCell m col matrix[pivot.val]! r) := by
    intro m r hri inv
    obtain ⟨less, canonical, fixed, span⟩ := inv
    have different : pivot.val ≠ r.val := by omega
    obtain ⟨out, hout, span1⟩ := extra_mask_eliminate_preserves_span platform m r pivot hri hpi
      different col hc (canonical _ · hri) (canonical _ · hpi)
      (by rw [fixed]; exact prefixZero)
    have model := extra_mask_eliminate_row_spec platform m[r.val]! m[pivot.val]!
      (m[r.val]!)[col.val]! col
    rw [hout] at model
    have cell : extraEliminateMatrixCell m col matrix[pivot.val]! r = m.set r out := by
      exact (congrArg (fun v => extraEliminateMatrixCell m col v r) fixed).symm.trans
        (congrArg (m.set r) (Result.ok_injective model).symm)
    have field := extra_matrix_cell_field platform m col r hc hri matrix[pivot.val]!
      canonical (cm _ · hpi)
    refine ⟨by omega, field.1, ?_, ?_⟩
    · rw [cell, guard_set_read m r pivot.val out hri, if_neg different, fixed]
    · rw [cell, span1, span]
  obtain ⟨out, hout, post⟩ := extra_matrix_loop_invariant platform col hc matrix[pivot.val]!
    Inv step (4-row.val) matrix row (by omega) ⟨hp, cm, rfl, rfl⟩
  refine ⟨out, ?_, post.2⟩
  rw [extra_mask_matrix_loop_spec platform]
  exact hout

#print axioms extra_matrix_loop_invariant
#print axioms extra_matrix_cell_field
#print axioms extra_mask_matrix_loop_preserves_span
end PTOP.R2L
end

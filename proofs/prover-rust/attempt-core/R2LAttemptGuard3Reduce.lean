import R2LAttemptGuardIndices
import R2LAttemptGuardReduce
import R2LAttemptExtraSwapCell

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Only the block containing p starts at its offset. Arbitrary loop starts are
preserved; the wrapper supplies the quotient start. -/
def guardBlockStart (p b : Usize) : Usize := if b = guardBlock p then guardOffset p else 0#usize

theorem guard3_reduce_pivot_body_spec (platform : I1.PlatformWord64)
    (pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize) :
    prover.guard3.coverage_reduce_pivot_loop.body pivot factor p column b =
      if b < 12#usize then do
        let row ← guardReduceModel pivot[b.val]! factor 112#usize
          (112-(guardBlockStart p b).val) column[b.val]! (guardBlockStart p b)
        ok (ControlFlow.cont (column.set b row, Usize.wrapping_add b 1#usize))
      else ok (ControlFlow.done column) := by
  by_cases hb : b < 12#usize
  · simp only [prover.guard3.coverage_reduce_pivot_loop.body, hb, ite_true,
      (guard_block_spec p).1, bind_ok]
    have startEq : (if b = guardBlock p then p % 112#usize else ok 0#usize) = ok (guardBlockStart p b) := by
      split <;> simp only [guardBlockStart, *, ite_true, ite_false, guard_offset_eq]
    rw [startEq, bind_ok, guard_index_mut_ok column b hb, bind_ok]
    simp only [uncurry_apply_pair]
    rw [I2.idx_ok29 pivot b hb, bind_ok, guard_reduce_column_spec platform]
    apply congrArg (fun g => guardReduceModel pivot[b.val]! factor 112#usize
      (112-(guardBlockStart p b).val) column[b.val]! (guardBlockStart p b) >>= g)
    funext row
    simp only [lift, bind_ok]
  · simp only [prover.guard3.coverage_reduce_pivot_loop.body, hb, ite_false]

def guard3ReducePivotModel (pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize) : Nat →
    Array (Array aspis_core.field.M31 112#usize) 12#usize → Usize →
      Result (Array (Array aspis_core.field.M31 112#usize) 12#usize)
  | 0, column, _ => ok column
  | fuel+1, column, b =>
    if b < 12#usize then do
      let row ← guardReduceModel pivot[b.val]! factor 112#usize
        (112-(guardBlockStart p b).val) column[b.val]! (guardBlockStart p b)
      guard3ReducePivotModel pivot factor p fuel (column.set b row) (Usize.wrapping_add b 1#usize)
    else ok column

theorem guard3_reduce_pivot_loop_step
    (column pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p b : Usize) :
    prover.guard3.coverage_reduce_pivot_loop column pivot factor p b = (do
      let flow ← prover.guard3.coverage_reduce_pivot_loop.body pivot factor p column b
      match flow with
      | .cont next => prover.guard3.coverage_reduce_pivot_loop next.1 pivot factor p next.2
      | .done out => ok out) := by
  unfold prover.guard3.coverage_reduce_pivot_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.guard3.coverage_reduce_pivot_loop.body pivot factor p column b >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

theorem guard3_reduce_pivot_loop_fuel (platform : I1.PlatformWord64)
    (pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize) (fuel : Nat)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize)
    (budget : 12 ≤ b.val+fuel) :
    prover.guard3.coverage_reduce_pivot_loop column pivot factor p b =
      guard3ReducePivotModel pivot factor p fuel column b := by
  induction fuel generalizing column b with
  | zero =>
    have stop : ¬b < 12#usize := by change ¬b.val < 12; omega
    rw [guard3_reduce_pivot_loop_step]
    simp only [guard3_reduce_pivot_body_spec platform, guard3ReducePivotModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [guard3_reduce_pivot_loop_step]
    by_cases hb : b < 12#usize
    · have next : (Usize.wrapping_add b 1#usize).val = b.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform b 1#usize
            (by change b.val+1 < 65536; change b.val < 12 at hb; omega)
      simp only [guard3_reduce_pivot_body_spec platform, guard3ReducePivotModel, hb, ite_true, Std.bind_assoc, bind_ok]
      apply congrArg (fun g => guardReduceModel pivot[b.val]! factor 112#usize
        (112-(guardBlockStart p b).val) column[b.val]! (guardBlockStart p b) >>= g)
      funext row
      exact ih _ _ (by rw [next]; omega)
    · simp only [guard3_reduce_pivot_body_spec platform, guard3ReducePivotModel, hb, ite_false, bind_ok]

theorem guard3_reduce_pivot_loop_spec (platform : I1.PlatformWord64)
    (column pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p b : Usize) :
    prover.guard3.coverage_reduce_pivot_loop column pivot factor p b =
      guard3ReducePivotModel pivot factor p (12-b.val) column b := by
  exact guard3_reduce_pivot_loop_fuel platform pivot factor p _ column b (by omega)

/-- Full wrapper result for every raw matrix and flattened starting index. -/
theorem guard3_reduce_pivot_spec (platform : I1.PlatformWord64)
    (column pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize) :
    prover.guard3.coverage_reduce_pivot column pivot factor p =
      guard3ReducePivotModel pivot factor p (12-(guardBlock p).val) column (guardBlock p) := by
  simp only [prover.guard3.coverage_reduce_pivot, (guard_block_spec p).1, bind_ok]
  exact guard3_reduce_pivot_loop_spec platform column pivot factor p _

#print axioms guard3_reduce_pivot_body_spec
#print axioms guard3_reduce_pivot_loop_step
#print axioms guard3_reduce_pivot_loop_fuel
#print axioms guard3_reduce_pivot_loop_spec
#print axioms guard3_reduce_pivot_spec
end PTOP.R2L
end

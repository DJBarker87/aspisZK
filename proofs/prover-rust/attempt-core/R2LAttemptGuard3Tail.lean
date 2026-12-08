import R2LAttemptExtraSwapCell
import R2LAttemptGuardLoops

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Every raw-input block-normalization step, including a stopped start. The
inverse is an input scalar; this function performs no inversion. -/
theorem guard3_normalize_tail_body_spec (platform : I1.PlatformWord64)
    (inverse : aspis_core.field.M31)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize) :
    prover.guard3.coverage_normalize_tail_loop.body inverse column b =
      if b < 12#usize then do
        let row ← guardNormalizeModel inverse 112#usize 112 column[b.val]! 0#usize
        ok (ControlFlow.cont (column.set b row, Usize.wrapping_add b 1#usize))
      else ok (ControlFlow.done column) := by
  by_cases hb : b < 12#usize
  · simp only [prover.guard3.coverage_normalize_tail_loop.body, hb, ite_true]
    rw [guard_index_mut_ok column b hb, bind_ok]
    simp only [uncurry_apply_pair]
    rw [guard_normalize_column_spec platform]
    apply congrArg (fun g => guardNormalizeModel inverse 112#usize 112 column[b.val]! 0#usize >>= g)
    funext row
    simp only [lift, bind_ok]
  · simp only [prover.guard3.coverage_normalize_tail_loop.body, hb, ite_false]

def guard3TailModel (inverse : aspis_core.field.M31) : Nat →
    Array (Array aspis_core.field.M31 112#usize) 12#usize → Usize →
      Result (Array (Array aspis_core.field.M31 112#usize) 12#usize)
  | 0, column, _ => ok column
  | fuel+1, column, b =>
    if b < 12#usize then do
      let row ← guardNormalizeModel inverse 112#usize 112 column[b.val]! 0#usize
      guard3TailModel inverse fuel (column.set b row) (Usize.wrapping_add b 1#usize)
    else ok column

theorem guard3_normalize_tail_loop_step
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (inverse : aspis_core.field.M31) (b : Usize) :
    prover.guard3.coverage_normalize_tail_loop column inverse b = (do
      let flow ← prover.guard3.coverage_normalize_tail_loop.body inverse column b
      match flow with
      | .cont next => prover.guard3.coverage_normalize_tail_loop next.1 inverse next.2
      | .done out => ok out) := by
  unfold prover.guard3.coverage_normalize_tail_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.guard3.coverage_normalize_tail_loop.body inverse column b >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

theorem guard3_normalize_tail_loop_fuel (platform : I1.PlatformWord64)
    (inverse : aspis_core.field.M31) (fuel : Nat)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize)
    (budget : 12 ≤ b.val+fuel) :
    prover.guard3.coverage_normalize_tail_loop column inverse b = guard3TailModel inverse fuel column b := by
  induction fuel generalizing column b with
  | zero =>
    have stop : ¬b < 12#usize := by change ¬b.val < 12; omega
    rw [guard3_normalize_tail_loop_step]
    simp only [guard3_normalize_tail_body_spec platform, guard3TailModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [guard3_normalize_tail_loop_step]
    by_cases hb : b < 12#usize
    · have next : (Usize.wrapping_add b 1#usize).val = b.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform b 1#usize
            (by change b.val+1 < 65536; change b.val < 12 at hb; omega)
      simp only [guard3_normalize_tail_body_spec platform, guard3TailModel, hb, ite_true, Std.bind_assoc, bind_ok]
      apply congrArg (fun g => guardNormalizeModel inverse 112#usize 112 column[b.val]! 0#usize >>= g)
      funext row
      exact ih _ _ (by rw [next]; omega)
    · simp only [guard3_normalize_tail_body_spec platform, guard3TailModel, hb, ite_false, bind_ok]

theorem guard3_normalize_tail_loop_spec (platform : I1.PlatformWord64)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (inverse : aspis_core.field.M31) (b : Usize) :
    prover.guard3.coverage_normalize_tail_loop column inverse b =
      guard3TailModel inverse (12-b.val) column b := by
  exact guard3_normalize_tail_loop_fuel platform inverse _ column b (by omega)

/-- The wrapper preserves every starting block, including starts past twelve. -/
theorem guard3_normalize_tail_spec (platform : I1.PlatformWord64)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (inverse : aspis_core.field.M31) (b : Usize) :
    prover.guard3.coverage_normalize_tail column inverse b =
      guard3TailModel inverse (12-b.val) column b := by
  exact guard3_normalize_tail_loop_spec platform column inverse b

#print axioms guard3_normalize_tail_body_spec
#print axioms guard3_normalize_tail_loop_step
#print axioms guard3_normalize_tail_loop_fuel
#print axioms guard3_normalize_tail_loop_spec
#print axioms guard3_normalize_tail_spec
end PTOP.R2L
end

import R2LAttemptExtraSwapCell
import PathFrame

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Ordered symbolic swapping, retaining invalid-row failures without
attempting to execute five concrete mutable writes in the kernel. -/
def extraSwapModel (rank pivot : Usize) : Nat →
    Array (Array aspis_core.field.M31 5#usize) 4#usize → Usize →
      Result (Array (Array aspis_core.field.M31 5#usize) 4#usize)
  | 0, matrix, _ => ok matrix
  | fuel+1, matrix, j =>
    if j < 5#usize then
      if rank.val < 4 then
        if pivot.val < 4 then
          extraSwapModel rank pivot fuel (extraSwapCell matrix rank pivot j)
            (Usize.wrapping_add j 1#usize)
        else fail .arrayOutOfBounds
      else fail .arrayOutOfBounds
    else ok matrix

theorem extra_mask_swap_loop_step
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (rank pivot j : Usize) :
    prover.extra_mask_swap_rows_loop matrix rank pivot j = (do
      let flow ← prover.extra_mask_swap_rows_loop.body rank pivot matrix j
      match flow with
      | .cont next => prover.extra_mask_swap_rows_loop next.1 rank pivot next.2
      | .done out => ok out) := by
  unfold prover.extra_mask_swap_rows_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_swap_rows_loop.body rank pivot matrix j >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

/-- The fuel invariant includes all starts and both invalid row indices. -/
theorem extra_mask_swap_loop_fuel (platform : I1.PlatformWord64) (rank pivot : Usize)
    (fuel : Nat) (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (j : Usize) (budget : 5 ≤ j.val + fuel) :
    prover.extra_mask_swap_rows_loop matrix rank pivot j =
      extraSwapModel rank pivot fuel matrix j := by
  induction fuel generalizing matrix j with
  | zero =>
    have stop : ¬j < 5#usize := by change ¬j.val < 5; omega
    rw [extra_mask_swap_loop_step]
    simp only [extra_mask_swap_body_spec, extraSwapModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_swap_loop_step]
    by_cases hj : j < 5#usize
    · by_cases hr : rank.val < 4
      · by_cases hp : pivot.val < 4
        · have next : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
            simpa only [show (1#usize).val = 1 from rfl] using
              I2.wrap_add_small platform j 1#usize
                (by change j.val+1 < 65536; change j.val < 5 at hj; omega)
          have budget1 : 5 ≤ (Usize.wrapping_add j 1#usize).val + fuel := by rw [next]; omega
          simp only [extra_mask_swap_body_spec, extraSwapModel, hj, hr, hp, ite_true, bind_ok]
          exact ih _ _ budget1
        · simp only [extra_mask_swap_body_spec, extraSwapModel, hj, hr, hp, ite_true, ite_false, bind_fail]
      · simp only [extra_mask_swap_body_spec, extraSwapModel, hj, hr, ite_true, ite_false, bind_fail]
    · simp only [extra_mask_swap_body_spec, extraSwapModel, hj, ite_false, bind_ok]

/-- Complete swap-loop result for every index. -/
theorem extra_mask_swap_loop_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (rank pivot j : Usize) :
    prover.extra_mask_swap_rows_loop matrix rank pivot j =
      extraSwapModel rank pivot (5-j.val) matrix j := by
  exact extra_mask_swap_loop_fuel platform rank pivot (5-j.val) matrix j (by omega)

/-- The wrapper begins at coordinate zero and retains every invalid-row failure. -/
theorem extra_mask_swap_rows_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (rank pivot : Usize) :
    prover.extra_mask_swap_rows matrix rank pivot =
      extraSwapModel rank pivot 5 matrix 0#usize := by
  exact extra_mask_swap_loop_spec platform matrix rank pivot 0#usize

#print axioms extra_mask_swap_loop_step
#print axioms extra_mask_swap_loop_fuel
#print axioms extra_mask_swap_loop_spec
#print axioms extra_mask_swap_rows_spec
end PTOP.R2L
end

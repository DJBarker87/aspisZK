import R2LAttemptExtraRankStep

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def extraRankModel : Nat → Array (Array aspis_core.field.M31 5#usize) 4#usize → Usize → Usize → Result Usize
  | 0, _, _, rank => ok rank
  | fuel+1, matrix, col, rank => do
    let flow ← extraRankStepModel matrix col rank
    match flow with
    | .cont next => extraRankModel fuel next.1 next.2.1 next.2.2
    | .done out => ok out

theorem extra_mask_rank_loop_step
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col rank : Usize) :
    prover.extra_mask_full_rank_loop1 matrix col rank = (do
      let flow ← prover.extra_mask_full_rank_loop1.body matrix col rank
      match flow with
      | .cont next => prover.extra_mask_full_rank_loop1 next.1 next.2.1 next.2.2
      | .done out => ok out) := by
  unfold prover.extra_mask_full_rank_loop1
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_full_rank_loop1.body matrix col rank >>= g)
  funext flow
  cases flow with
  | cont next => rcases next with ⟨m, c, r⟩; rfl
  | done out => rfl

/-- The column counter bounds all execution paths, including inverse failure
and any retained inner-loop result. No canonicality assumption is needed. -/
theorem extra_mask_rank_loop_fuel (platform : I1.PlatformWord64) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col rank : Usize)
    (budget : 5 ≤ col.val+fuel) :
    prover.extra_mask_full_rank_loop1 matrix col rank = extraRankModel fuel matrix col rank := by
  induction fuel generalizing matrix col rank with
  | zero =>
    have stop : ¬col < 5#usize := by change ¬col.val < 5; omega
    rw [extra_mask_rank_loop_step, extra_mask_rank_body_spec platform]
    simp only [extraRankModel, extraRankStepModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_rank_loop_step, extra_mask_rank_body_spec platform, extraRankModel]
    by_cases hc : col < 5#usize
    · by_cases hr : rank < 4#usize
      · have next : (Usize.wrapping_add col 1#usize).val = col.val+1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform col 1#usize
              (by change col.val+1 < 65536; change col.val < 5 at hc; omega)
        have budget1 : 5 ≤ (Usize.wrapping_add col 1#usize).val+fuel := by rw [next]; omega
        simp only [extraRankStepModel, hc, hr, ite_true, Std.bind_assoc]
        apply congrArg (fun g => extraMaskPivotModel matrix col (4-rank.val) rank >>= g)
        funext pivot
        by_cases hp : pivot < 4#usize
        · simp only [hp, ite_true, Std.bind_assoc]
          apply congrArg (fun g => extraSwapModel rank pivot 5 matrix 0#usize >>= g)
          funext swapped
          apply congrArg (fun g => aspis_core.field.M31.inv (swapped[rank.val]!)[col.val]! >>= g)
          funext inverse
          apply congrArg (fun g => extraEliminateMatrixModel col
            (extraRowModel (fun _ x => guardProductWord x inverse) (5-col.val) swapped[rank.val]! col)
            (4-(Usize.wrapping_add rank 1#usize).val)
            (swapped.set rank (extraRowModel (fun _ x => guardProductWord x inverse)
              (5-col.val) swapped[rank.val]! col)) (Usize.wrapping_add rank 1#usize) >>= g)
          funext eliminated
          simp only [bind_ok]
          exact ih _ _ _ budget1
        · simp only [hp, ite_false, bind_ok]
          exact ih _ _ _ budget1
      · simp only [extraRankStepModel, hc, hr, ite_true, ite_false, bind_ok]
    · simp only [extraRankStepModel, hc, ite_false, bind_ok]

/-- Full result equation for the exact outer rank loop, on arbitrary raw
matrices and indices. Its inverse leaf retains its source failure behaviour. -/
theorem extra_mask_rank_loop_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col rank : Usize) :
    prover.extra_mask_full_rank_loop1 matrix col rank = extraRankModel (5-col.val) matrix col rank := by
  exact extra_mask_rank_loop_fuel platform _ matrix col rank (by omega)

#print axioms extra_mask_rank_loop_step
#print axioms extra_mask_rank_loop_fuel
#print axioms extra_mask_rank_loop_spec
end PTOP.R2L
end

import R2LAttemptGuardLoops

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev GuardRaw := Array (Array aspis_core.field.M31 112#usize) 1024#usize

/-- A reached lane computes private rank only when the lane rank is deficient
and the cached private rank has not been computed. Exact rank computations and
all their failures remain, without interpreting raw noncanonical cells as fields. -/
def coverageLane (raw : GuardRaw) (n full : Usize) (computed : Bool) (lane : Usize) :
    Result (Usize × Bool × Bool) := do
  let zero := Array.repeat 258#usize aspis_core.field.M31.ZERO
  let (count, matrix) ← prover.guard_lane_matrix raw lane n (Array.repeat 112#usize zero)
  let rank ← prover.guard_lane_rank matrix count n
  if rank < n then
    if computed then ok (full, computed, rank = full)
    else do
      let privateRank ← prover.guard_private_rank raw n
      ok (privateRank, true, rank = privateRank)
  else ok (full, computed, true)

/-- Complete one-step equation, including false acceptance and all starts. -/
theorem guard_covered_body_spec (raw : GuardRaw) (n full : Usize)
    (computed accepted : Bool) (lane : Usize) :
    prover.guard_covered_loop.body raw n full computed accepted lane =
      (if lane < 16#usize ∧ accepted = true then do
        let (full1, computed1, accepted1) ← coverageLane raw n full computed lane
        ok (ControlFlow.cont (full1, computed1, accepted1, Usize.wrapping_add lane 1#usize))
      else ok (ControlFlow.done accepted)) := by
  by_cases hl : lane < 16#usize
  · cases accepted <;> simp only [prover.guard_covered_loop.body, coverageLane, hl,
      ite_true, Bool.false_eq_true, and_false, and_true, ite_false,
      Bool.true_eq, lift, bind_ok, Std.bind_assoc]
    apply congrArg (fun f => prover.guard_lane_matrix raw lane n
      (Array.repeat 112#usize (Array.repeat 258#usize aspis_core.field.M31.ZERO)) >>= f)
    funext pair
    rcases pair with ⟨count, matrix⟩
    dsimp! only
    simp only [Std.bind_assoc]
    apply congrArg (fun f => prover.guard_lane_rank matrix count n >>= f)
    funext rank
    by_cases deficient : rank < n <;> cases computed <;>
      simp! only [deficient, Bool.false_eq_true, Bool.true_eq, ite_true, ite_false, bind_ok, Std.bind_assoc]
  · simp only [prover.guard_covered_loop.body, hl, ite_false, false_and]

def coverageModel (raw : GuardRaw) (n : Usize) :
    Nat → Usize → Bool → Bool → Usize → Result Bool
  | 0, _, _, accepted, _ => ok accepted
  | fuel+1, full, computed, accepted, lane =>
    if lane < 16#usize ∧ accepted = true then do
      let (full1, computed1, accepted1) ← coverageLane raw n full computed lane
      coverageModel raw n fuel full1 computed1 accepted1 (Usize.wrapping_add lane 1#usize)
    else ok accepted

theorem guard_covered_loop_step (raw : GuardRaw) (n full : Usize)
    (computed accepted : Bool) (lane : Usize) :
    prover.guard_covered_loop raw n full computed accepted lane = (do
      let flow ← prover.guard_covered_loop.body raw n full computed accepted lane
      match flow with
      | .done out => ok out
      | .cont (full1, computed1, accepted1, lane1) =>
        prover.guard_covered_loop raw n full1 computed1 accepted1 lane1) := by
  unfold prover.guard_covered_loop
  rw [loop.eq_1]
  apply congrArg (fun f => prover.guard_covered_loop.body raw n full computed accepted lane >>= f)
  funext flow
  cases flow with
  | done out => rfl
  | cont next => rcases next with ⟨_, _, _, _⟩; rfl

/-- Finite source-loop simulation. The budget invariant excludes truncation;
only the explicit platform-width row is required for the wrapping increment. -/
theorem guard_covered_loop_fuel (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n : Usize) (fuel : Nat) (full : Usize)
    (computed accepted : Bool) (lane : Usize) (budget : 16 ≤ lane.val + fuel) :
    prover.guard_covered_loop raw n full computed accepted lane =
      coverageModel raw n fuel full computed accepted lane := by
  induction fuel generalizing full computed accepted lane with
  | zero =>
    have stop : ¬lane < 16#usize := by change ¬lane.val < 16; omega
    rw [guard_covered_loop_step]
    simp only [guard_covered_body_spec, stop, false_and, ite_false, bind_ok, coverageModel]
  | succ fuel ih =>
    rw [guard_covered_loop_step]
    by_cases run : lane < 16#usize ∧ accepted = true
    · have next : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform lane 1#usize (by change lane.val + 1 < 65536; have := run.1; change lane.val < 16 at this; omega)
      have budget1 : 16 ≤ (Usize.wrapping_add lane 1#usize).val + fuel := by rw [next]; omega
      rw [guard_covered_body_spec, if_pos run, coverageModel, if_pos run]
      simp only [Std.bind_assoc, bind_ok]
      apply congrArg (fun f => coverageLane raw n full computed lane >>= f)
      funext out
      rcases out with ⟨full1, computed1, accepted1⟩
      dsimp! only
      simp only [bind_ok]
      exact ih full1 computed1 accepted1 _ budget1
    · simp only [guard_covered_body_spec, coverageModel, run, ite_false, bind_ok]

theorem guard_covered_loop_spec (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n full : Usize) (computed accepted : Bool) (lane : Usize) :
    prover.guard_covered_loop raw n full computed accepted lane =
      coverageModel raw n (16-lane.val) full computed accepted lane := by
  exact guard_covered_loop_fuel platform raw n _ full computed accepted lane (by omega)

theorem guard_covered_spec (platform : I1.PlatformWord64) (raw : GuardRaw) (n : Usize) :
    prover.guard_covered raw n = coverageModel raw n 16 n false true 0#usize := by
  exact guard_covered_loop_spec platform raw n n false true 0#usize

/-- Once rejected, the native loop returns false without another rank call. -/
theorem guard_covered_rejected (raw : GuardRaw) (n full lane : Usize) (computed : Bool) :
    prover.guard_covered_loop raw n full computed false lane = ok false := by
  rw [guard_covered_loop_step]
  simp only [guard_covered_body_spec, Bool.false_eq_true, and_false, ite_false, bind_ok]

#print axioms guard_covered_body_spec
#print axioms guard_covered_loop_step
#print axioms guard_covered_loop_fuel
#print axioms guard_covered_loop_spec
#print axioms guard_covered_spec
#print axioms guard_covered_rejected
end PTOP.R2L.C
end

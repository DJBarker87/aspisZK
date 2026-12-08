import R2LAttemptCStopped
import R2LAttemptCGuardMatrix
import R2LAttemptCGuardBalance

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev guardInitialBasis : prover.GuardBasis :=
  { columns := Array.repeat 112#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO),
    used := Array.repeat 112#usize false, rank := 0#usize }

def privateRankAction (raw : GuardRaw) (n : Usize) (basis : prover.GuardBasis) (row : Usize) :
    Result prover.GuardBasis := do
  let column ← prover.guard_balanced_column raw row n
  let (changed,_) ← prover.guard_insert_column basis column n
  ok changed

theorem guard_private_body_spec (raw : GuardRaw) (n : Usize) (basis : prover.GuardBasis) (row : Usize) :
    prover.guard_private_rank_loop.body raw n basis row =
      stoppedStep 1023#usize (fun b : prover.GuardBasis => decide (b.rank<n))
        (privateRankAction raw n) basis row := by
  by_cases hr : row<1023#usize
  · by_cases hb : basis.rank<n
    · simp only [prover.guard_private_rank_loop.body,stoppedStep,privateRankAction,
        hr,hb,decide_true,and_self,ite_true,Std.bind_assoc,bind_ok,lift]
      apply congrArg (fun f => prover.guard_balanced_column raw row n >>= f)
      funext column
      apply congrArg (fun f => prover.guard_insert_column basis column n >>= f)
      funext pair
      rcases pair with ⟨changed,remainder⟩
      dsimp! only
      simp only [bind_ok]
    · simp only [prover.guard_private_rank_loop.body,stoppedStep,
        hr,hb,decide_false,Bool.false_eq_true,and_false,ite_true,ite_false]
  · simp only [prover.guard_private_rank_loop.body,stoppedStep,hr,false_and,ite_false]

theorem guard_private_loop_spec (raw : GuardRaw) (n : Usize) (basis : prover.GuardBasis) (row : Usize) :
    prover.guard_private_rank_loop raw n basis row =
      stoppedModel 1023#usize (fun b : prover.GuardBasis => decide (b.rank<n))
        (privateRankAction raw n) (1023-row.val) basis row := by
  unfold prover.guard_private_rank_loop
  simp only [guard_private_body_spec]
  exact stopped_loop_spec 1023#usize (fun b : prover.GuardBasis => decide (b.rank<n))
    (privateRankAction raw n) basis row

theorem guard_private_rank_spec (raw : GuardRaw) (n : Usize) :
    prover.guard_private_rank raw n = (do
      let basis ← stoppedModel 1023#usize (fun b : prover.GuardBasis => decide (b.rank<n))
        (privateRankAction raw n) 1023 guardInitialBasis 0#usize
      ok basis.rank) := by
  simp only [prover.guard_private_rank,guard_private_loop_spec,guardInitialBasis,show (0#usize).val=0 from rfl,Nat.sub_zero]

def laneRankAction (matrix : GuardMatrix) (n : Usize) (basis : prover.GuardBasis) (j : Usize) :
    Result prover.GuardBasis := do
  let column ← indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
    (guardReadAction matrix j) n.val (Array.repeat 112#usize aspis_core.field.M31.ZERO) 0#usize
  let (changed,_) ← prover.guard_insert_column basis column n
  ok changed

theorem guard_lane_rank_body_spec (matrix : GuardMatrix) (count n : Usize)
    (basis : prover.GuardBasis) (j : Usize) :
    prover.guard_lane_rank_loop.body matrix count n basis j =
      stoppedStep count (fun b : prover.GuardBasis => decide (b.rank<n))
        (laneRankAction matrix n) basis j := by
  by_cases hr : j<count
  · by_cases hb : basis.rank<n
    · simp only [prover.guard_lane_rank_loop.body,stoppedStep,laneRankAction,
        guard_read_column_spec,hr,hb,decide_true,and_self,ite_true,Std.bind_assoc,bind_ok,lift]
      apply congrArg (fun f => indexedModel n.val (fun k : Usize => k.val)
        (fun k => Usize.wrapping_add k 1#usize) (guardReadAction matrix j) n.val
        (Array.repeat 112#usize aspis_core.field.M31.ZERO) 0#usize >>= f)
      funext column
      apply congrArg (fun f => prover.guard_insert_column basis column n >>= f)
      funext pair
      rcases pair with ⟨changed,remainder⟩
      dsimp! only
      simp only [bind_ok]
    · simp only [prover.guard_lane_rank_loop.body,stoppedStep,
        hr,hb,decide_false,Bool.false_eq_true,and_false,ite_true,ite_false]
  · simp only [prover.guard_lane_rank_loop.body,stoppedStep,hr,false_and,ite_false]

theorem guard_lane_rank_loop_spec (matrix : GuardMatrix) (count n : Usize)
    (basis : prover.GuardBasis) (j : Usize) :
    prover.guard_lane_rank_loop matrix count n basis j =
      stoppedModel count (fun b : prover.GuardBasis => decide (b.rank<n))
        (laneRankAction matrix n) (count.val-j.val) basis j := by
  unfold prover.guard_lane_rank_loop
  simp only [guard_lane_rank_body_spec]
  exact stopped_loop_spec count (fun b : prover.GuardBasis => decide (b.rank<n))
    (laneRankAction matrix n) basis j

theorem guard_lane_rank_spec (matrix : GuardMatrix) (count n : Usize) :
    prover.guard_lane_rank matrix count n = (do
      let basis ← stoppedModel count (fun b : prover.GuardBasis => decide (b.rank<n))
        (laneRankAction matrix n) count.val guardInitialBasis 0#usize
      ok basis.rank) := by
  simp only [prover.guard_lane_rank,guard_lane_rank_loop_spec,guardInitialBasis,show (0#usize).val=0 from rfl,Nat.sub_zero]

/-- Saturated input stops before reading any raw column or invoking inverse. -/
theorem guard_private_saturated (raw : GuardRaw) (n row : Usize) (basis : prover.GuardBasis)
    (full : ¬basis.rank<n) : prover.guard_private_rank_loop raw n basis row = ok basis := by
  unfold prover.guard_private_rank_loop
  rw [loop.eq_1]
  simp only [guard_private_body_spec,stoppedStep,full,decide_false,Bool.false_eq_true,and_false,
    ite_false,bind_ok]

#print axioms guard_private_body_spec
#print axioms guard_private_loop_spec
#print axioms guard_private_rank_spec
#print axioms guard_lane_rank_body_spec
#print axioms guard_lane_rank_loop_spec
#print axioms guard_lane_rank_spec
#print axioms guard_private_saturated
end PTOP.R2L.C
end

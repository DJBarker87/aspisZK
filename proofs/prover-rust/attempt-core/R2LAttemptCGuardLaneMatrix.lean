import R2LAttemptCGuardMatrix
import R2LAttemptCGuardBalance
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def guardLaneAction (raw : GuardRaw) (lane n : Usize) (state : GuardMatrix × Usize) (row : Usize) :
    Result (GuardMatrix × Usize) := do
  let eligible ← prover.guard_eligible row lane
  if eligible then
    let column ← prover.guard_balanced_column raw row n
    let matrix ← indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
      (fun m k => guardMatrixWrite m column state.2 k) n.val state.1 0#usize
    ok (matrix,Usize.wrapping_add state.2 1#usize)
  else ok state

theorem guard_lane_matrix_body_spec (raw : GuardRaw) (lane n : Usize)
    (matrix : GuardMatrix) (count row : Usize) :
    prover.guard_lane_matrix_loop.body raw lane n matrix count row =
      if row<1023#usize then do
        let (m,c) ← guardLaneAction raw lane n (matrix,count) row
        ok (ControlFlow.cont (m,c,Usize.wrapping_add row 1#usize))
      else ok (.done (count,matrix)) := by
  by_cases entered : row<1023#usize
  · simp only [prover.guard_lane_matrix_loop.body,guardLaneAction,entered,ite_true,
      guard_matrix_column_spec,lift,bind_ok,Std.bind_assoc]
  · simp only [prover.guard_lane_matrix_loop.body,entered,ite_false]

theorem guard_lane_matrix_loop_spec (platform : I1.PlatformWord64) (raw : GuardRaw) (lane n : Usize)
    (matrix : GuardMatrix) (count row : Usize) :
    prover.guard_lane_matrix_loop raw lane n matrix count row = (do
      let (m,c) ← indexedModel 1023 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardLaneAction raw lane n) (1023-row.val) (matrix,count) row
      ok (c,m)) := by
  have finite (fuel : Nat) (m : GuardMatrix) (c r : Usize) (budget : 1023≤r.val+fuel) :
      prover.guard_lane_matrix_loop raw lane n m c r = (do
        let (m1,c1) ← indexedModel 1023 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
          (guardLaneAction raw lane n) fuel (m,c) r
        ok (c1,m1)) := by
    induction fuel generalizing m c r with
    | zero =>
      unfold prover.guard_lane_matrix_loop
      rw [loop.eq_1]
      have stop : ¬r<1023#usize := by change ¬r.val<1023;omega
      simp only [guard_lane_matrix_body_spec,stop,ite_false,bind_ok,indexedModel]
      dsimp! only
    | succ fuel ih =>
      conv_lhs => unfold prover.guard_lane_matrix_loop;rw [loop.eq_1]
      dsimp! only
      by_cases entered : r<1023#usize
      · rw [guard_lane_matrix_body_spec,if_pos entered]
        simp only [indexedModel,show r.val<1023 from entered,ite_true,Std.bind_assoc,bind_ok]
        apply congrArg (fun f => guardLaneAction raw lane n (m,c) r >>= f)
        funext pair
        rcases pair with ⟨m1,c1⟩
        dsimp! only
        simp only [bind_ok]
        have next := indexed_usize_progress platform 1023 (by decide) r entered
        exact ih m1 c1 _ (by rw [next];omega)
      · simp only [guard_lane_matrix_body_spec,entered,show ¬r.val<1023 from entered,
          ite_false,bind_ok,indexedModel]
        dsimp! only
  exact finite _ matrix count row (by omega)

theorem guard_lane_matrix_spec (platform : I1.PlatformWord64) (raw : GuardRaw) (lane n : Usize)
    (matrix : GuardMatrix) :
    prover.guard_lane_matrix raw lane n matrix = (do
      let (m,c) ← indexedModel 1023 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardLaneAction raw lane n) 1023 (matrix,0#usize) 0#usize
      ok (c,m)) := by
  exact guard_lane_matrix_loop_spec platform raw lane n matrix 0#usize 0#usize

#print axioms guard_lane_matrix_body_spec
#print axioms guard_lane_matrix_loop_spec
#print axioms guard_lane_matrix_spec
end PTOP.R2L.C
end

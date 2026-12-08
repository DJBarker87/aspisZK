import R2LAttemptCQueryInit
import R2LAttemptGuardPivot

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev QueryBytes := Array U8 32#usize
abbrev QueryBlocks := Array QueryBytes 8#usize
abbrev QueryRange := core.ops.range.Range Usize

/-- The fallback state is fixed across the loop. Only a scan stop selects an
advance; exhaustion keeps the original fallback, exactly as in Rust. -/
def queryPairsStep (blocks advances : QueryBlocks) (state : QueryBytes)
    (iter : QueryRange) (scan : QueryScan) :
    Result (ControlFlow (QueryRange × QueryScan) (QueryScan × QueryBytes)) :=
  if iter.start.val < iter.end.val then
    if iter.start < 8#usize then do
      let (stop, next) ← aspis_core.r0_transcript.QueryScan.scan scan blocks[iter.start.val]!
      if stop then ok (.done (next, advances[iter.start.val]!))
      else ok (.cont ({ start := Usize.wrapping_add iter.start 1#usize, «end» := iter.end }, next))
    else .fail .arrayOutOfBounds
  else ok (.done (scan, state))

theorem query_pairs_body_spec (platform : I1.PlatformWord64) (blocks advances : QueryBlocks)
    (state : QueryBytes) (iter : QueryRange) (scan : QueryScan) :
    aspis_core.r0_transcript.queries_from_pairs_loop.body blocks advances state iter scan =
      queryPairsStep blocks advances state iter scan := by
  by_cases entered : iter.start.val < iter.end.val
  · by_cases small : iter.start < 8#usize
    · rw [aspis_core.r0_transcript.queries_from_pairs_loop.body,
        query_range_next_small platform iter entered small]
      simp! only [bind_ok, queryPairsStep, entered, small, ite_true]
      rw [I2.idx_ok29 blocks iter.start small, bind_ok]
      apply congrArg (fun f => aspis_core.r0_transcript.QueryScan.scan scan blocks[iter.start.val]! >>= f)
      funext out
      rcases out with ⟨stop, next⟩
      dsimp! only
      cases stop <;> simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
      rw [I2.idx_ok29 advances iter.start small, bind_ok]
    · obtain ⟨⟨opt, next⟩, run, value, _, _⟩ := query_spec_result
        (core.iter.range.IteratorRange.next_Usize_some_spec iter entered)
      rw [aspis_core.r0_transcript.queries_from_pairs_loop.body, run]
      simp! only [value, bind_ok, queryPairsStep, entered, small, ite_true, ite_false]
      rw [guard_index_invalid blocks iter.start (by change 8 ≤ iter.start.val; change ¬ iter.start.val < 8 at small; omega)]
      simp only [bind_fail]
  · rw [aspis_core.r0_transcript.queries_from_pairs_loop.body,
      query_range_next_stopped iter (by omega)]
    simp! only [bind_ok, queryPairsStep, entered, ite_false]

/-- Nine steps suffice from zero: eight blocks and a final exhaustion test.
The zero-fuel clause is unreachable under the explicit budget invariant. -/
def queryPairsModel (blocks advances : QueryBlocks) (state : QueryBytes) :
    Nat → QueryRange → QueryScan → Result (QueryScan × QueryBytes)
  | 0, _, scan => ok (scan, state)
  | fuel+1, iter, scan => do
    let flow ← queryPairsStep blocks advances state iter scan
    match flow with
    | .done out => ok out
    | .cont (nextIter, nextScan) => queryPairsModel blocks advances state fuel nextIter nextScan

theorem query_pairs_loop_step (blocks advances : QueryBlocks) (state : QueryBytes)
    (iter : QueryRange) (scan : QueryScan) :
    aspis_core.r0_transcript.queries_from_pairs_loop iter blocks advances scan state = (do
      let flow ← aspis_core.r0_transcript.queries_from_pairs_loop.body blocks advances state iter scan
      match flow with
      | .done out => ok out
      | .cont (nextIter, nextScan) =>
        aspis_core.r0_transcript.queries_from_pairs_loop nextIter blocks advances nextScan state) := by
  unfold aspis_core.r0_transcript.queries_from_pairs_loop
  rw [loop.eq_1]
  dsimp! only
  apply congrArg (fun f => aspis_core.r0_transcript.queries_from_pairs_loop.body blocks advances state iter scan >>= f)
  funext flow
  cases flow with
  | done out => rfl
  | cont next => rcases next with ⟨_, _⟩; rfl

theorem query_pairs_loop_fuel (platform : I1.PlatformWord64) (blocks advances : QueryBlocks)
    (state : QueryBytes) (fuel : Nat) (iter : QueryRange) (scan : QueryScan)
    (positive : 0 < fuel) (budget : 9 ≤ iter.start.val + fuel) :
    aspis_core.r0_transcript.queries_from_pairs_loop iter blocks advances scan state =
      queryPairsModel blocks advances state fuel iter scan := by
  induction fuel generalizing iter scan with
  | zero => omega
  | succ fuel ih =>
    rw [query_pairs_loop_step, query_pairs_body_spec platform, queryPairsModel]
    by_cases entered : iter.start.val < iter.end.val
    · by_cases small : iter.start < 8#usize
      · simp only [queryPairsStep, entered, small, ite_true, Std.bind_assoc, bind_ok]
        apply congrArg (fun f => aspis_core.r0_transcript.QueryScan.scan scan blocks[iter.start.val]! >>= f)
        funext out
        rcases out with ⟨stop, next⟩
        dsimp! only
        cases stop <;> simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true, bind_ok]
        have inc : (Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform iter.start 1#usize (by change iter.start.val + 1 < 65536; change iter.start.val < 8 at small; omega)
        apply ih
        · change iter.start.val < 8 at small; omega
        · dsimp only; rw [inc]; omega
      · simp only [queryPairsStep, entered, small, ite_true, ite_false, bind_fail]
    · simp only [queryPairsStep, entered, ite_false, bind_ok]

theorem query_pairs_loop_spec (platform : I1.PlatformWord64) (blocks advances : QueryBlocks)
    (state : QueryBytes) (iter : QueryRange) (scan : QueryScan) :
    aspis_core.r0_transcript.queries_from_pairs_loop iter blocks advances scan state =
      queryPairsModel blocks advances state (max 1 (9-iter.start.val)) iter scan := by
  exact query_pairs_loop_fuel platform blocks advances state _ iter scan
    (by omega) (by omega)

/-- Sampler refusal has no selected transcript state in its Rust error value. -/
def queryPairsFinish (scan : QueryScan) (state : QueryBytes) :
    Result (core.result.Result (Array U32 22#usize × QueryBytes) aspis_core.transcript.QuerySampleError) :=
  if scan.accepted_len = 22#usize then ok (.Ok (scan.accepted, state))
  else ok (.Err (.DrawLimitExhausted scan.accepted_len 64#usize))

theorem query_pairs_finish_spec (scan : QueryScan) (state : QueryBytes) :
    (do
      let r ← aspis_core.r0_transcript.QueryScan.finish scan
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, state))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Array U32 22#usize × QueryBytes)
          (core.convert.FromSame aspis_core.transcript.QuerySampleError) residual) =
      queryPairsFinish scan state := by
  rw [query_finish_spec]
  split <;> simp! only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, queryPairsFinish, *, ite_true, ite_false]

theorem query_pairs_spec (platform : I1.PlatformWord64) (blocks advances : QueryBlocks) :
    aspis_core.r0_transcript.queries_from_pairs blocks advances = (do
      let (scan, state) ← queryPairsModel blocks advances advances[7]! 9
        { start := 0#usize, «end» := 8#usize } queryInitial
      queryPairsFinish scan state) := by
  rw [aspis_core.r0_transcript.queries_from_pairs, query_scan_default_spec]
  simp only [bind_ok]
  rw [I2.idx_ok29 advances 7#usize (by decide), bind_ok,
    query_pairs_loop_spec platform]
  apply congrArg (fun f => queryPairsModel blocks advances advances[7]! 9
      { start := 0#usize, «end» := 8#usize } queryInitial >>= f)
  funext out
  rcases out with ⟨scan, state⟩
  dsimp! only
  exact query_pairs_finish_spec scan state

#print axioms query_pairs_finish_spec
#print axioms query_pairs_spec
#print axioms query_pairs_body_spec
#print axioms query_pairs_loop_step
#print axioms query_pairs_loop_fuel
#print axioms query_pairs_loop_spec
end PTOP.R2L.C
end

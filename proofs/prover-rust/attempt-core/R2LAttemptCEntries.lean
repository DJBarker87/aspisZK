import R2LAttemptCCovered

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev zeroGuardRaw : GuardRaw :=
  Array.repeat 1024#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)

/-- A weights refusal becomes false; Aeneas weight/column/rank failures remain
failures. Success uses the bounded coverage model at exactly sixteen columns. -/
theorem trace_guard_early16_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) :
    prover.trace_guard_early16 alpha = (do
      let weights ← weights.Weights.new .S2 alpha (Array.make 2#usize [
        { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO },
        { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }])
      match weights with
      | .Err _ => ok false
      | .Ok w => do
        let raw ← prover.guard_weight_columns zeroGuardRaw w 5#usize
        coverageModel raw 16#usize 16 16#usize false true 0#usize) := by
  simp only [prover.trace_guard_early16, guard_covered_spec platform]
  apply congrArg (fun f => weights.Weights.new .S2 alpha (Array.make 2#usize [
    { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO },
    { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }]) >>= f)
  funext r
  cases r <;> rfl

/-- Isolate the Rust try continuation before composing the trace-guard entry. -/
theorem trace_guard_continue (platform : I1.PlatformWord64) (raw : GuardRaw)
    (r : core.result.Result Unit verifier.Error) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => do
        let b ← prover.guard_covered raw 112#usize
        if b then ok (core.result.Result.Ok ()) else ok (.Err verifier.Error.Rejected)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame verifier.Error) residual) =
    (match r with
     | .Err e => ok (.Err e)
     | .Ok _ => do
       let b ← coverageModel raw 112#usize 16 112#usize false true 0#usize
       ok (if b then .Ok () else .Err verifier.Error.Rejected)) := by
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq, bind_ok, guard_covered_spec platform]
  apply congrArg (fun f => coverageModel raw 112#usize 16 112#usize false true 0#usize >>= f)
  funext b
  cases b <;> rfl

/-- Complete trace-guard entry: every query-construction Err is propagated;
only a completed false coverage check is mapped to verifier.Rejected. -/
theorem trace_guard_spec (platform : I1.PlatformWord64)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) :
    prover.trace_guard w alpha queries = (do
      let raw ← prover.guard_weight_columns zeroGuardRaw w 7#usize
      let (r, raw1) ← prover.guard_query_columns raw alpha queries
      match r with
      | .Err e => ok (.Err e)
      | .Ok _ => do
        let b ← coverageModel raw1 112#usize 16 112#usize false true 0#usize
        ok (if b then .Ok () else .Err verifier.Error.Rejected)) := by
  unfold prover.trace_guard
  apply congrArg (fun f => prover.guard_weight_columns zeroGuardRaw w 7#usize >>= f)
  funext raw
  apply congrArg (fun f => prover.guard_query_columns raw alpha queries >>= f)
  funext pair
  rcases pair with ⟨r, raw1⟩
  exact trace_guard_continue platform raw1 r

abbrev zeroCoverageMatrix := Array.repeat 1272#usize
  (Array.repeat 12#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO))

/-- Full coverage-check entry. Layout failure and an active constant row both
return false. Later minor-construction failures stay Aeneas failures. -/
theorem guard3_coverage_check_spec (alpha : Array aspis_core.field.QM31 10#usize) :
    prover.guard3.coverage_check alpha = (do
      let masks ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      match masks with
      | .Err _ => ok false
      | .Ok active =>
        if (active[0]! &&& 1#u16) != 0#u16 then ok false
        else do
          let (accepted, _) ← prover.guard3.coverage_minor zeroCoverageMatrix alpha active
          ok accepted) := by
  unfold prover.guard3.coverage_check
  apply congrArg (fun f =>
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 >>= f)
  funext masks
  cases masks with
  | Err e => rfl
  | Ok active =>
    dsimp! only
    rw [I2.idx_ok29 active 0#usize (by decide), bind_ok]
    simp only [lift, bind_ok, zeroCoverageMatrix, show (0#usize).val = 0 from rfl]

theorem guard3_round_guard3_spec (alpha : Array aspis_core.field.QM31 10#usize) :
    prover.guard3.round_guard3 alpha = (do
      let masks ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      match masks with
      | .Err _ => ok false
      | .Ok active =>
        if (active[0]! &&& 1#u16) != 0#u16 then ok false
        else do
          let (accepted, _) ← prover.guard3.coverage_minor zeroCoverageMatrix alpha active
          ok accepted) := by
  exact guard3_coverage_check_spec alpha

#print axioms trace_guard_early16_spec
#print axioms trace_guard_continue
#print axioms trace_guard_spec
#print axioms guard3_coverage_check_spec
#print axioms guard3_round_guard3_spec
end PTOP.R2L.C
end

import AspisSemanticTerminalRows
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual terminal_qm31 wrapper reaches terminal_parts with its emitted
84-cell selection, public adapter, and unchanged challenge arguments. -/
theorem terminal_qm31_source (pub : r0.Public)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (out : aspis_core.field.QM31)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    ∃ selected sp a m g,
      core.array.from_fn 84#usize
        r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok selected ∧
      r0.Public.semantic pub=.ok sp ∧
      terminal_parts sp selected point c.lambda c.chi c.theta c.zc c.mu=.ok (.Ok (out,a,m,g)) := by
  unfold r0.Public.terminal_qm31 at h
  obtain ⟨selected,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨sp,hp,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨result,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases result with
  | Err e =>
    simp [core.result.Result.map,core.result.Result.map_err,
      r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
      r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once] at h
  | Ok result =>
    rcases result with ⟨value,a,m,g⟩
    simp [core.result.Result.map,core.result.Result.map_err,
      r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
      r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once] at h
    subst value
    exact ⟨selected,sp,a,m,g,hs,hp,hr⟩

#print axioms terminal_qm31_source
end AspisRefine.Semantic

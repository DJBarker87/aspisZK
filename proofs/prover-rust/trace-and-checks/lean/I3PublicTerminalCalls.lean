import I3TerminalCompositionCalls
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem public_terminal_calls
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (out : aspis_core.field.QM31)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31 self claims point c=ok (.Ok out)) :
    ∃ selected c1 mask g,
      core.array.from_fn 84#usize
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok selected ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts sp selected point c.lambda c.chi c.theta c.zc c.mu=
        ok (.Ok (out,c1,mask,g)) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31 at success
  obtain ⟨selected,hselected,success⟩ := I1.bind_returns _ _ _ success
  simp only [hsp,bind_ok] at success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e =>
    simp only [core.result.Result.map,core.result.Result.map_err,bind_tc_eq,bind_ok,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once,
      Result.ok.injEq,reduceCtorEq] at success
  | Ok value =>
    rcases value with ⟨v,c1,mask,g⟩
    simp only [core.result.Result.map,core.result.Result.map_err,bind_tc_eq,bind_ok,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once,
      Aeneas.Std.uncurry,Result.ok.injEq,core.result.Result.Ok.injEq] at success
    exact ⟨selected,c1,mask,g,hselected,by simpa only [success] using hr⟩

#print axioms public_terminal_calls
end I3

import I3TerminalAttachment
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem terminal_composition_calls
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (claims : Array aspis_core.field.QM31 84#usize) (point zc : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta mu out g : aspis_core.field.QM31)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts sp claims point lambda chi theta zc mu=
      ok (.Ok (out,c1,mask,g))) :
    ∃ comp helper active, aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts sp claims point lambda chi theta=
      ok (.Ok (comp,c1,mask,g,helper,active)) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts at success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at success
  | Ok value =>
    rcases value with ⟨comp,a,m,gg,helper,active⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry_apply_pair] at success
    obtain ⟨eqv,heq,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q6,hq6,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q7,hq7,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨original,ho,success⟩ := I1.bind_returns _ _ _ success
    have e := core.result.Result.Ok.inj (Result.ok_injective success)
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨eorig,ea,em,eg⟩
    exact ⟨comp,helper,active,by simpa only [ea,em,eg] using hr⟩

#print axioms terminal_composition_calls
end I3

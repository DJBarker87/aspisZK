import AspisCampaignSemanticFinishCode

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def semanticVerify
  («public» :
  aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  (bytes : Slice Std.U8) (hash : Unit) :
  DigCode (core.result.Result (aspis_r1_cost_probe.r1_semantic.Verified Unit)
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let r ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.parse bytes)
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let r1 ← publicTranscript «public» hash p.c1_root
    let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r2, val1) ← beginSemantic p val
      let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r2)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        semanticFinish «public» p val1 val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (aspis_r1_cost_probe.r1_semantic.Verified Unit) (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual)
    | core.ops.control_flow.ControlFlow.Break residual =>
      .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (aspis_r1_cost_probe.r1_semantic.Verified Unit) (core.convert.FromSame
        aspis_r1_cost_probe.r1_wire.Error) residual)
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_semantic.Verified Unit) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem semanticVerify_source (D : aspis_core.digest.Digest32 Unit)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (bytes : Slice U8) (hash : Unit) :
    (semanticVerify «public» bytes hash).run D = aspis_r1_cost_probe.r1_semantic.verify_unobserved D «public» bytes hash := by
  unfold semanticVerify aspis_r1_cost_probe.r1_semantic.verify_unobserved
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source, semanticRounds_source, semanticFinish_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source, semanticRounds_source, semanticFinish_source])

#check @semanticVerify_source
#print axioms semanticVerify_source
end AspisCampaign.SemanticCode
end

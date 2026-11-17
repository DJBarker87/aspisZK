import AspisCampaignSemanticInit

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def publicTranscript
  («public» :
  aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : Unit)
  (c1_root : Array Std.U8 32#usize) :
  DigCode (core.result.Result (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let r ← .ofResult (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      «public»)
  let r1 ← .ofResult (core.result.Result.map_err
      (aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
      dummy) r ())
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    semanticInit hash s c1_root
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem publicTranscript_source (D : aspis_core.digest.Digest32 Unit)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : Unit) (root : DigestBytes) :
    (publicTranscript «public» hash root).run D = aspis_r1_cost_probe.r1_semantic.public_transcript D «public» hash root := by
  unfold publicTranscript aspis_r1_cost_probe.r1_semantic.public_transcript
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source])

#check @publicTranscript_source
#print axioms publicTranscript_source
end AspisCampaign.SemanticCode
end

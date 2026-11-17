import AspisCampaignSemanticBeginCode

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def semanticRound
  («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
  (transcript : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
  (alpha : Array aspis_core.field.QM31 10#usize)
  (running : aspis_core.field.QM31) (round : Std.Usize) :
  DigCode (core.result.Result (aspis_core.field.QM31 × (Array
    aspis_core.field.QM31 10#usize) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let i ← .ofResult (lift (UScalar.cast .U8 round))
  let row ← .ofResult (lift (Std.U8.wrapping_add 15#u8 i))
  let r ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» row)
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue vr =>
    let r1 ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize)
    let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let boundary ← .ofResult (aspis_r1_cost_probe.r1_semantic.semantic_boundary val)
      let b ← .ofResult (core.cmp.PartialEq.ne.trait_default
          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 boundary running)
      if b
      then
        .done (core.result.Result.Err (aspis_r1_cost_probe.r1_wire.Error.Boundary
          round))
      else
        let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue vr1 =>
          let (r2, transcript1) ← semanticValidated transcript vr1
          let cf3 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r2)
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let alpha1 ← .ofResult (Array.update alpha round val1)
            let value ← .ofResult (aspis_r1_cost_probe.r1_semantic.semantic_value val alpha1 round)
            .done (core.result.Result.Ok (value, alpha1, transcript1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (aspis_core.field.QM31 × (Array aspis_core.field.QM31 10#usize)
              × (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
              (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
              residual)
        | core.ops.control_flow.ControlFlow.Break residual =>
          .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (aspis_core.field.QM31 × (Array aspis_core.field.QM31 10#usize) ×
            (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
            (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    | core.ops.control_flow.ControlFlow.Break residual =>
      .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (aspis_core.field.QM31 × (Array aspis_core.field.QM31 10#usize) ×
        (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
        (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_core.field.QM31 × (Array aspis_core.field.QM31 10#usize) ×
      (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
      (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem semanticRound_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix) (transcript : SemanticTranscript.T) (alpha : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31) (round : Usize) :
    (semanticRound «prefix» transcript alpha running round).run D = aspis_r1_cost_probe.r1_semantic.semantic_round D «prefix» transcript alpha running round := by
  unfold semanticRound aspis_r1_cost_probe.r1_semantic.semantic_round
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source])

#check @semanticRound_source
#print axioms semanticRound_source
end AspisCampaign.SemanticCode
end

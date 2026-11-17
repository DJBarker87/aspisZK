import AspisCampaignSemanticPublicCode

/-! A small literal continuation cut of the emitted begin helper. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open Aeneas.Std.Result
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def beginTail12Source (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc9 := index_mut_back8 val11
  let (_, index_mut_back9) ← Array.index_mut_usize zc9 9#usize
  let r26 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 13#u8
  let cf26 ← core.result.Result.Insts.CoreOpsTry.branch r26
  match cf26 with
  | core.ops.control_flow.ControlFlow.Continue vr13 =>
    let (r27, transcript14) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript13 vr13
    let cf27 ← core.result.Result.Insts.CoreOpsTry.branch r27
    match cf27 with
    | core.ops.control_flow.ControlFlow.Continue val13 =>
      let r28 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 14#u8
      let cf28 ← core.result.Result.Insts.CoreOpsTry.branch r28
      match cf28 with
      | core.ops.control_flow.ControlFlow.Continue vr14 =>
        let (r29, transcript15) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript14 vr14
        let cf29 ← core.result.Result.Insts.CoreOpsTry.branch r29
        match cf29 with
        | core.ops.control_flow.ControlFlow.Continue val14 =>
          let zc10 := index_mut_back9 val12
          ok (core.result.Result.Ok { lambda := val, chi := val1, theta := val2, zc := zc10, mu := val13, eta := val14 }, transcript15)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r30 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
          ok (r30, transcript15)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r29 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r29, transcript14)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r28 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r28, transcript14)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r27 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
    ok (r27, transcript13)

def beginTail12
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : DigCode (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc9 := index_mut_back8 val11
  let (_, index_mut_back9) ← .ofResult (Array.index_mut_usize zc9 9#usize)
  let r26 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 13#u8)
  let cf26 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r26)
  match cf26 with
  | core.ops.control_flow.ControlFlow.Continue vr13 =>
    let (r27, transcript14) ← semanticValidated transcript13 vr13
    let cf27 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r27)
    match cf27 with
    | core.ops.control_flow.ControlFlow.Continue val13 =>
      let r28 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 14#u8)
      let cf28 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r28)
      match cf28 with
      | core.ops.control_flow.ControlFlow.Continue vr14 =>
        let (r29, transcript15) ← semanticValidated transcript14 vr14
        let cf29 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r29)
        match cf29 with
        | core.ops.control_flow.ControlFlow.Continue val14 =>
          let zc10 := index_mut_back9 val12
          .done (core.result.Result.Ok { lambda := val, chi := val1, theta := val2, zc := zc10, mu := val13, eta := val14 }, transcript15)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r30 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r30, transcript15)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r29 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r29, transcript14)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r28 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r28, transcript14)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r27 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r27, transcript13)

theorem beginTail12_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) :
    (beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8).run D = beginTail12Source D «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8 := by
  unfold beginTail12 beginTail12Source
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    semanticValidated_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, semanticValidated_source])

#check @beginTail12_source
#print axioms beginTail12_source
end AspisCampaign.SemanticCode
end

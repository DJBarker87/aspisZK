import AspisCampaignBeginTail3

/-! Whole begin helper, split into bounded elaboration cuts. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open Aeneas.Std.Result
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def beginHeadSource (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T) : Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let r ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 0#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue vr =>
    let (r1, transcript1) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript vr
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 1#u8
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue vr1 =>
        let (r3, transcript2) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript1 vr1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r4 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 2#u8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue vr2 =>
            let (r5, transcript3) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript2 vr2
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              beginTail3Source aspis_coredigestDigest32Inst «prefix» transcript3 val val1 val2
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
              ok (r6, transcript3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
            ok (r5, transcript2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
          ok (r4, transcript2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r3, transcript1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r2, transcript1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
    ok (r1, transcript)

def beginSemantic
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T) : DigCode (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let r ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 0#u8)
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue vr =>
    let (r1, transcript1) ← semanticValidated transcript vr
    let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 1#u8)
      let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r2)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue vr1 =>
        let (r3, transcript2) ← semanticValidated transcript1 vr1
        let cf3 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r3)
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r4 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 2#u8)
          let cf4 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r4)
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue vr2 =>
            let (r5, transcript3) ← semanticValidated transcript2 vr2
            let cf5 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r5)
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              beginTail3 «prefix» transcript3 val val1 val2
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
              .done (r6, transcript3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
            .done (r5, transcript2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r4, transcript2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r3, transcript1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r2, transcript1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r1, transcript)

theorem begin_head_exact (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T) :
    beginHeadSource D «prefix» transcript = aspis_r1_cost_probe.r1_wire.begin D «prefix» transcript := by
  rfl

theorem beginSemantic_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T) :
    (beginSemantic «prefix» transcript).run D = aspis_r1_cost_probe.r1_wire.begin D «prefix» transcript := by
  rw [← begin_head_exact]
  unfold beginSemantic beginHeadSource
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    semanticValidated_source, beginTail12_source, beginTail9_source, beginTail6_source, beginTail3_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, semanticValidated_source, beginTail12_source, beginTail9_source, beginTail6_source, beginTail3_source])

#check @begin_head_exact
#print axioms begin_head_exact
#check @beginSemantic_source
#print axioms beginSemantic_source
end AspisCampaign.SemanticCode
end

import AspisCampaignBeginTail12

/-! A small literal continuation cut of the emitted begin helper. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open Aeneas.Std.Result
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def beginTail9Source (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc6 := index_mut_back5 val8
  let (_, index_mut_back6) ← Array.index_mut_usize zc6 6#usize
  let r20 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 10#u8
  let cf20 ← core.result.Result.Insts.CoreOpsTry.branch r20
  match cf20 with
  | core.ops.control_flow.ControlFlow.Continue vr10 =>
    let (r21, transcript11) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript10 vr10
    let cf21 ← core.result.Result.Insts.CoreOpsTry.branch r21
    match cf21 with
    | core.ops.control_flow.ControlFlow.Continue val10 =>
      let zc7 := index_mut_back6 val9
      let (_, index_mut_back7) ← Array.index_mut_usize zc7 7#usize
      let r22 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 11#u8
      let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r22
      match cf22 with
      | core.ops.control_flow.ControlFlow.Continue vr11 =>
        let (r23, transcript12) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript11 vr11
        let cf23 ← core.result.Result.Insts.CoreOpsTry.branch r23
        match cf23 with
        | core.ops.control_flow.ControlFlow.Continue val11 =>
          let zc8 := index_mut_back7 val10
          let (_, index_mut_back8) ← Array.index_mut_usize zc8 8#usize
          let r24 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 12#u8
          let cf24 ← core.result.Result.Insts.CoreOpsTry.branch r24
          match cf24 with
          | core.ops.control_flow.ControlFlow.Continue vr12 =>
            let (r25, transcript13) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript12 vr12
            let cf25 ← core.result.Result.Insts.CoreOpsTry.branch r25
            match cf25 with
            | core.ops.control_flow.ControlFlow.Continue val12 =>
              beginTail12Source aspis_coredigestDigest32Inst «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
              ok (r26, transcript13)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r25 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
            ok (r25, transcript12)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r24 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
          ok (r24, transcript12)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r23 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r23, transcript11)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r22 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r22, transcript11)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r21 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
    ok (r21, transcript10)

def beginTail9
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : DigCode (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc6 := index_mut_back5 val8
  let (_, index_mut_back6) ← .ofResult (Array.index_mut_usize zc6 6#usize)
  let r20 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 10#u8)
  let cf20 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r20)
  match cf20 with
  | core.ops.control_flow.ControlFlow.Continue vr10 =>
    let (r21, transcript11) ← semanticValidated transcript10 vr10
    let cf21 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r21)
    match cf21 with
    | core.ops.control_flow.ControlFlow.Continue val10 =>
      let zc7 := index_mut_back6 val9
      let (_, index_mut_back7) ← .ofResult (Array.index_mut_usize zc7 7#usize)
      let r22 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 11#u8)
      let cf22 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r22)
      match cf22 with
      | core.ops.control_flow.ControlFlow.Continue vr11 =>
        let (r23, transcript12) ← semanticValidated transcript11 vr11
        let cf23 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r23)
        match cf23 with
        | core.ops.control_flow.ControlFlow.Continue val11 =>
          let zc8 := index_mut_back7 val10
          let (_, index_mut_back8) ← .ofResult (Array.index_mut_usize zc8 8#usize)
          let r24 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 12#u8)
          let cf24 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r24)
          match cf24 with
          | core.ops.control_flow.ControlFlow.Continue vr12 =>
            let (r25, transcript13) ← semanticValidated transcript12 vr12
            let cf25 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r25)
            match cf25 with
            | core.ops.control_flow.ControlFlow.Continue val12 =>
              beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r26 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
              .done (r26, transcript13)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r25 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
            .done (r25, transcript12)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r24 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r24, transcript12)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r23 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r23, transcript11)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r22 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r22, transcript11)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r21 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r21, transcript10)

theorem beginTail9_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) :
    (beginTail9 «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5).run D = beginTail9Source D «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5 := by
  unfold beginTail9 beginTail9Source
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    semanticValidated_source, beginTail12_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, semanticValidated_source, beginTail12_source])

#check @beginTail9_source
#print axioms beginTail9_source
end AspisCampaign.SemanticCode
end

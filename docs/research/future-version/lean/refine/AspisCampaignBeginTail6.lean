import AspisCampaignBeginTail9

/-! A small literal continuation cut of the emitted begin helper. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open Aeneas.Std.Result
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def beginTail6Source (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc3 := index_mut_back2 val5
  let (_, index_mut_back3) ← Array.index_mut_usize zc3 3#usize
  let r14 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 7#u8
  let cf14 ← core.result.Result.Insts.CoreOpsTry.branch r14
  match cf14 with
  | core.ops.control_flow.ControlFlow.Continue vr7 =>
    let (r15, transcript8) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript7 vr7
    let cf15 ← core.result.Result.Insts.CoreOpsTry.branch r15
    match cf15 with
    | core.ops.control_flow.ControlFlow.Continue val7 =>
      let zc4 := index_mut_back3 val6
      let (_, index_mut_back4) ← Array.index_mut_usize zc4 4#usize
      let r16 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 8#u8
      let cf16 ← core.result.Result.Insts.CoreOpsTry.branch r16
      match cf16 with
      | core.ops.control_flow.ControlFlow.Continue vr8 =>
        let (r17, transcript9) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript8 vr8
        let cf17 ← core.result.Result.Insts.CoreOpsTry.branch r17
        match cf17 with
        | core.ops.control_flow.ControlFlow.Continue val8 =>
          let zc5 := index_mut_back4 val7
          let (_, index_mut_back5) ← Array.index_mut_usize zc5 5#usize
          let r18 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 9#u8
          let cf18 ← core.result.Result.Insts.CoreOpsTry.branch r18
          match cf18 with
          | core.ops.control_flow.ControlFlow.Continue vr9 =>
            let (r19, transcript10) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript9 vr9
            let cf19 ← core.result.Result.Insts.CoreOpsTry.branch r19
            match cf19 with
            | core.ops.control_flow.ControlFlow.Continue val9 =>
              beginTail9Source aspis_coredigestDigest32Inst «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r20 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
              ok (r20, transcript10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r19 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
            ok (r19, transcript9)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r18 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
          ok (r18, transcript9)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r17 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r17, transcript8)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r16 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r16, transcript8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r15 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
    ok (r15, transcript7)

def beginTail6
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) : DigCode (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc3 := index_mut_back2 val5
  let (_, index_mut_back3) ← .ofResult (Array.index_mut_usize zc3 3#usize)
  let r14 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 7#u8)
  let cf14 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r14)
  match cf14 with
  | core.ops.control_flow.ControlFlow.Continue vr7 =>
    let (r15, transcript8) ← semanticValidated transcript7 vr7
    let cf15 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r15)
    match cf15 with
    | core.ops.control_flow.ControlFlow.Continue val7 =>
      let zc4 := index_mut_back3 val6
      let (_, index_mut_back4) ← .ofResult (Array.index_mut_usize zc4 4#usize)
      let r16 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 8#u8)
      let cf16 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r16)
      match cf16 with
      | core.ops.control_flow.ControlFlow.Continue vr8 =>
        let (r17, transcript9) ← semanticValidated transcript8 vr8
        let cf17 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r17)
        match cf17 with
        | core.ops.control_flow.ControlFlow.Continue val8 =>
          let zc5 := index_mut_back4 val7
          let (_, index_mut_back5) ← .ofResult (Array.index_mut_usize zc5 5#usize)
          let r18 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 9#u8)
          let cf18 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r18)
          match cf18 with
          | core.ops.control_flow.ControlFlow.Continue vr9 =>
            let (r19, transcript10) ← semanticValidated transcript9 vr9
            let cf19 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r19)
            match cf19 with
            | core.ops.control_flow.ControlFlow.Continue val9 =>
              beginTail9 «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r20 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
              .done (r20, transcript10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r19 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
            .done (r19, transcript9)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r18 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r18, transcript9)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r17 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r17, transcript8)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r16 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r16, transcript8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r15 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r15, transcript7)

theorem beginTail6_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize) :
    (beginTail6 «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2).run D = beginTail6Source D «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2 := by
  unfold beginTail6 beginTail6Source
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    semanticValidated_source, beginTail12_source, beginTail9_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, semanticValidated_source, beginTail12_source, beginTail9_source])

#check @beginTail6_source
#print axioms beginTail6_source
end AspisCampaign.SemanticCode
end

import AspisCampaignBeginTail6

/-! A small literal continuation cut of the emitted begin helper. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open Aeneas.Std.Result
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def beginTail3Source (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31) : Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  let r6 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 3#u8
  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf6 with
  | core.ops.control_flow.ControlFlow.Continue vr3 =>
    let (r7, transcript4) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript3 vr3
    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
    match cf7 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (_, index_mut_back) ← Array.index_mut_usize zc 0#usize
      let r8 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 4#u8
      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
      match cf8 with
      | core.ops.control_flow.ControlFlow.Continue vr4 =>
        let (r9, transcript5) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript4 vr4
        let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
        match cf9 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let zc1 := index_mut_back val3
          let (_, index_mut_back1) ← Array.index_mut_usize zc1 1#usize
          let r10 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 5#u8
          let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r10
          match cf10 with
          | core.ops.control_flow.ControlFlow.Continue vr5 =>
            let (r11, transcript6) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript5 vr5
            let cf11 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf11 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let zc2 := index_mut_back1 val4
              let (_, index_mut_back2) ← Array.index_mut_usize zc2 2#usize
              let r12 ← aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 6#u8
              let cf12 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf12 with
              | core.ops.control_flow.ControlFlow.Continue vr6 =>
                let (r13, transcript7) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated aspis_coredigestDigest32Inst transcript6 vr6
                let cf13 ← core.result.Result.Insts.CoreOpsTry.branch r13
                match cf13 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  beginTail6Source aspis_coredigestDigest32Inst «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r14 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
                  ok (r14, transcript7)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r13 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
                ok (r13, transcript6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r12 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
              ok (r12, transcript6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r11 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
            ok (r11, transcript5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r10 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
          ok (r10, transcript5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r9 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r9, transcript4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r8 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r8, transcript4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r7 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual
    ok (r7, transcript3)

def beginTail3
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31) : DigCode (core.result.Result aspis_core.state_only_prefix.r0.Challenges aspis_r1_cost_probe.r1_wire.Error × SemanticTranscript.T) := do
  let zc := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  let r6 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 3#u8)
  let cf6 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r6)
  match cf6 with
  | core.ops.control_flow.ControlFlow.Continue vr3 =>
    let (r7, transcript4) ← semanticValidated transcript3 vr3
    let cf7 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r7)
    match cf7 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (_, index_mut_back) ← .ofResult (Array.index_mut_usize zc 0#usize)
      let r8 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 4#u8)
      let cf8 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r8)
      match cf8 with
      | core.ops.control_flow.ControlFlow.Continue vr4 =>
        let (r9, transcript5) ← semanticValidated transcript4 vr4
        let cf9 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r9)
        match cf9 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let zc1 := index_mut_back val3
          let (_, index_mut_back1) ← .ofResult (Array.index_mut_usize zc1 1#usize)
          let r10 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 5#u8)
          let cf10 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r10)
          match cf10 with
          | core.ops.control_flow.ControlFlow.Continue vr5 =>
            let (r11, transcript6) ← semanticValidated transcript5 vr5
            let cf11 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r11)
            match cf11 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let zc2 := index_mut_back1 val4
              let (_, index_mut_back2) ← .ofResult (Array.index_mut_usize zc2 2#usize)
              let r12 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 6#u8)
              let cf12 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r12)
              match cf12 with
              | core.ops.control_flow.ControlFlow.Continue vr6 =>
                let (r13, transcript7) ← semanticValidated transcript6 vr6
                let cf13 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r13)
                match cf13 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  beginTail6 «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r14 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
                  .done (r14, transcript7)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r13 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
                .done (r13, transcript6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r12 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
              .done (r12, transcript6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r11 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
            .done (r11, transcript5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r10 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r10, transcript5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r9 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r9, transcript4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r8 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r8, transcript4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r7 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r7, transcript3)

theorem beginTail3_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31) :
    (beginTail3 «prefix» transcript3 val val1 val2).run D = beginTail3Source D «prefix» transcript3 val val1 val2 := by
  unfold beginTail3 beginTail3Source
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    semanticValidated_source, beginTail12_source, beginTail9_source, beginTail6_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, semanticValidated_source, beginTail12_source, beginTail9_source, beginTail6_source])

#check @beginTail3_source
#print axioms beginTail3_source
end AspisCampaign.SemanticCode
end

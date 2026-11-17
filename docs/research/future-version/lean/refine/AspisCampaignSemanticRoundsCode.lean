import AspisCampaignSemanticRoundCode

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def semanticRounds
  («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
  (transcript : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit) :
  DigCode (core.result.Result (aspis_core.field.QM31 × (Array
    aspis_core.field.QM31 10#usize) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let r ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 14#u8)
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue vr =>
    let r1 ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize)
    let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let running ← .ofResult (Array.index_usize val 0#usize)
      let alpha := Array.repeat 10#usize aspis_core.field.QM31.ZERO
      let r2 ← semanticRound «prefix» transcript alpha running
          0#usize
      let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r2)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (running1, alpha1, transcript1) := val1
        let r3 ← semanticRound «prefix» transcript1 alpha1 running1
            1#usize
        let cf3 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r3)
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (running2, alpha2, transcript2) := val2
          let r4 ← semanticRound «prefix» transcript2 alpha2
              running2 2#usize
          let cf4 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r4)
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (running3, alpha3, transcript3) := val3
            let r5 ← semanticRound «prefix» transcript3 alpha3
                running3 3#usize
            let cf5 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r5)
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let (running4, alpha4, transcript4) := val4
              let r6 ← semanticRound «prefix» transcript4 alpha4
                  running4 4#usize
              let cf6 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r6)
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let (running5, alpha5, transcript5) := val5
                let r7 ← semanticRound «prefix» transcript5 alpha5
                    running5 5#usize
                let cf7 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r7)
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  let (running6, alpha6, transcript6) := val6
                  let r8 ← semanticRound «prefix» transcript6
                      alpha6 running6 6#usize
                  let cf8 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r8)
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val7 =>
                    let (running7, alpha7, transcript7) := val7
                    let r9 ← semanticRound «prefix» transcript7
                        alpha7 running7 7#usize
                    let cf9 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r9)
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val8 =>
                      let (running8, alpha8, transcript8) := val8
                      let r10 ← semanticRound «prefix» transcript8
                          alpha8 running8 8#usize
                      let cf10 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r10)
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue val9 =>
                        let (running9, alpha9, transcript9) := val9
                        let r11 ← semanticRound «prefix» transcript9
                            alpha9 running9 9#usize
                        let cf11 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r11)
                        match cf11 with
                        | core.ops.control_flow.ControlFlow.Continue val10 =>
                          .done (core.result.Result.Ok val10)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            (aspis_core.field.QM31 × (Array
                            aspis_core.field.QM31 10#usize) ×
                            (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
                            (core.convert.FromSame
                            aspis_r1_cost_probe.r1_wire.Error) residual)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          (aspis_core.field.QM31 × (Array
                          aspis_core.field.QM31 10#usize) ×
                          (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
                          (core.convert.FromSame
                          aspis_r1_cost_probe.r1_wire.Error) residual)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        (aspis_core.field.QM31 × (Array aspis_core.field.QM31
                        10#usize) ×
                        (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
                        (core.convert.FromSame
                        aspis_r1_cost_probe.r1_wire.Error) residual)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      (aspis_core.field.QM31 × (Array aspis_core.field.QM31
                      10#usize) ×
                      (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
                      (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                      residual)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (aspis_core.field.QM31 × (Array aspis_core.field.QM31
                    10#usize) ×
                    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
                    (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                    residual)
              | core.ops.control_flow.ControlFlow.Break residual =>
                .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (aspis_core.field.QM31 × (Array aspis_core.field.QM31
                  10#usize) × (aspis_r1_cost_probe.r1_wire.SemanticTranscript
                  Unit)) (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                  residual)
            | core.ops.control_flow.ControlFlow.Break residual =>
              .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (aspis_core.field.QM31 × (Array aspis_core.field.QM31
                10#usize) × (aspis_r1_cost_probe.r1_wire.SemanticTranscript
                Unit)) (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                residual)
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
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_core.field.QM31 × (Array aspis_core.field.QM31 10#usize) ×
      (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
      (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem semanticRounds_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix) (transcript : SemanticTranscript.T) :
    (semanticRounds «prefix» transcript).run D = aspis_r1_cost_probe.r1_semantic.semantic_rounds D «prefix» transcript := by
  unfold semanticRounds aspis_r1_cost_probe.r1_semantic.semantic_rounds
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source])

#check @semanticRounds_source
#print axioms semanticRounds_source
end AspisCampaign.SemanticCode
end

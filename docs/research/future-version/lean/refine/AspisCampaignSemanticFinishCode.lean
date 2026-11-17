import AspisCampaignSemanticRoundsCode

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def semanticFinish
  («public» :
  aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
  («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
  (transcript : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
  (challenges : aspis_core.state_only_prefix.r0.Challenges) :
  DigCode (core.result.Result (aspis_r1_cost_probe.r1_semantic.Verified Unit)
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let r ← semanticRounds «prefix» transcript
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (running, alpha, transcript1) := val
    let r1 ← .ofResult (aspis_r1_cost_probe.r1_semantic.claims «prefix»)
    let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← .ofResult (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
          «public» val1 alpha challenges)
      let r3 ← .ofResult (core.result.Result.map_err
          (aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
          dummy) r2 ())
      let cf2 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r3)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a ← .ofResult (core.array.from_fn 16#usize
            (aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
            dummy) val1)
        let a1 ← .ofResult (core.array.from_fn 10#usize
            (aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
            dummy) val1)
        let a2 ← .ofResult (Array.index_usize val1 0#usize)
        let q ← .ofResult (Array.index_usize a2 27#usize)
        let mask ← .ofResult (aspis_core.state_only_hiding.state_only_selected_mask_value a a1 q
            alpha)
        let r4 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix» 25#u8)
        let cf3 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r4)
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue vr =>
          let r5 ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k 29#usize vr
              87#usize)
          let cf4 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r5)
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let q1 ← .ofResult (aspis_core.field.QM31.mul challenges.eta val2)
            let q2 ← .ofResult (aspis_core.field.QM31.add mask q1)
            let q3 ← .ofResult (Array.index_usize val3 28#usize)
            let masked_terminal ← .ofResult (aspis_core.field.QM31.add q2 q3)
            let b ← .ofResult (core.cmp.PartialEq.ne.trait_default
                aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 running
                masked_terminal)
            if b
            then
              .done (core.result.Result.Err
                aspis_r1_cost_probe.r1_wire.Error.Terminal)
            else
              let state_before_z0 ← .ofResult (aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state
                  dummy transcript1)
              let cf5 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r4)
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue vr1 =>
                let (r6, transcript2) ← circleValidated transcript1 vr1
                let cf6 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r6)
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let r7 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                      «prefix» 26#u8)
                  let cf7 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r7)
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue vr2 =>
                    let r8 ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k
                        29#usize vr2 0#usize)
                    let cf8 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r8)
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let cf9 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r7)
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Continue vr3 =>
                        let (r9, transcript3) ← circleValidated transcript2 vr3
                        let cf10 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r9)
                        match cf10 with
                        | core.ops.control_flow.ControlFlow.Continue val6 =>
                          let b1 ← .ofResult (aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
                              val4 val6)
                          if b1
                          then
                            .done (core.result.Result.Err
                              aspis_r1_cost_probe.r1_wire.Error.EqualCirclePoints)
                          else
                            let r10 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.payload
                                «prefix» 2#u8)
                            let cf11 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r10)
                            match cf11 with
                            | core.ops.control_flow.ControlFlow.Continue val7
                              .ofResult (=>)
                              let r11 ← .ofResult (core.array.TryFromArrayCopySlice.try_from
                                  32#usize core.marker.CopyU8 val7)
                              let a3 ← .ofResult (core.result.Result.unwrap
                                  core.fmt.DebugTryFromSliceError r11)
                              .done (core.result.Result.Ok
                                {
                                  roots :=
                                    (Array.make 2#usize [
                                      «prefix».c1_root, a3
                                      ]),
                                  challenges,
                                  alpha,
                                  claims := val1,
                                  extra := val3,
                                  before_z1 := val5,
                                  state_before_z0,
                                  z := (Array.make 2#usize [ val4, val6 ]),
                                  transcript := transcript3
                                })
                            | core.ops.control_flow.ControlFlow.Break residual
                              .ofResult (=>)
                              .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                                (core.convert.FromSame
                                aspis_r1_cost_probe.r1_wire.Error) residual)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                            (core.convert.FromSame
                            aspis_r1_cost_probe.r1_wire.Error) residual)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                          (core.convert.FromSame
                          aspis_r1_cost_probe.r1_wire.Error) residual)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                        (core.convert.FromSame
                        aspis_r1_cost_probe.r1_wire.Error) residual)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                      (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                      residual)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                    (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                    residual)
              | core.ops.control_flow.ControlFlow.Break residual =>
                .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (aspis_r1_cost_probe.r1_semantic.Verified Unit)
                  (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                  residual)
          | core.ops.control_flow.ControlFlow.Break residual =>
            .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (aspis_r1_cost_probe.r1_semantic.Verified Unit)
              (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
              residual)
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
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_semantic.Verified Unit) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem semanticFinish_source (D : aspis_core.digest.Digest32 Unit)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) («prefix» : aspis_r1_cost_probe.r1_wire.Prefix) (transcript : SemanticTranscript.T) (challenges : aspis_core.state_only_prefix.r0.Challenges) :
    (semanticFinish «public» «prefix» transcript challenges).run D = aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved D «public» «prefix» transcript challenges := by
  unfold semanticFinish aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source, semanticRounds_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source, beginSemantic_source, semanticRound_source, semanticRounds_source])

#check @semanticFinish_source
#print axioms semanticFinish_source
end AspisCampaign.SemanticCode
end

import AspisCampaignSemanticPublicCode

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def beginSemantic
  («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
  (transcript : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit) :
  DigCode ((core.result.Result aspis_core.state_only_prefix.r0.Challenges
    aspis_r1_cost_probe.r1_wire.Error) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
  := do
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
              let zc := Array.repeat 10#usize aspis_core.field.QM31.ZERO
              let r6 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record «prefix»
                  3#u8)
              let cf6 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r6)
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue vr3 =>
                let (r7, transcript4) ← semanticValidated transcript3 vr3
                let cf7 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r7)
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let (_, index_mut_back) ← .ofResult (Array.index_mut_usize zc 0#usize)
                  let r8 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                      «prefix» 4#u8)
                  let cf8 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r8)
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue vr4 =>
                    let (r9, transcript5) ← semanticValidated transcript4 vr4
                    let cf9 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r9)
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val4 =>
                      let zc1 := index_mut_back val3
                      let (_, index_mut_back1) ← .ofResult (Array.index_mut_usize zc1 1#usize)
                      let r10 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                          «prefix» 5#u8)
                      let cf10 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r10)
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue vr5 =>
                        let (r11, transcript6) ← semanticValidated transcript5 vr5
                        let cf11 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r11)
                        match cf11 with
                        | core.ops.control_flow.ControlFlow.Continue val5 =>
                          let zc2 := index_mut_back1 val4
                          let (_, index_mut_back2) ← .ofResult (Array.index_mut_usize zc2 2#usize)
                          let r12 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                              «prefix» 6#u8)
                          let cf12 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r12)
                          match cf12 with
                          | core.ops.control_flow.ControlFlow.Continue vr6 =>
                            let (r13, transcript7) ← semanticValidated transcript6 vr6
                            let cf13 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r13)
                            match cf13 with
                            | core.ops.control_flow.ControlFlow.Continue val6
                              .ofResult (=>)
                              let zc3 := index_mut_back2 val5
                              let (_, index_mut_back3) ← .ofResult (Array.index_mut_usize zc3 3#usize)
                              let r14 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                  «prefix» 7#u8)
                              let cf14 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r14)
                              match cf14 with
                              | core.ops.control_flow.ControlFlow.Continue vr7
                                .ofResult (=>)
                                let (r15, transcript8) ← semanticValidated transcript7
                                    vr7
                                let cf15 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch
                                    r15)
                                match cf15 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  .ofResult (val7 =>)
                                  let zc4 := index_mut_back3 val6
                                  let (_, index_mut_back4) ← .ofResult (Array.index_mut_usize zc4 4#usize)
                                  let r16 ← .ofResult (aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                      «prefix» 8#u8)
                                  let cf16 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch
                                      r16)
                                  match cf16 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    .ofResult (vr8 =>)
                                    let (r17, transcript9) ← semanticValidated
                                        transcript8 vr8
                                    let cf17 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch
                                        r17)
                                    match cf17 with
                                    .ofResult (|
                                      core.ops.control_flow.ControlFlow.Continue
                                      val8 =>
                                      let zc5 := index_mut_back4 val7
                                      let (_, index_mut_back5) ←
                                        Array.index_mut_usize zc5 5#usize
                                      let r18 ←
                                        aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                          «prefix» 9#u8
                                      let cf18 ←
                                        core.result.Result.Insts.CoreOpsTry.branch
                                          r18
                                      match cf18 with
                                      |
                                        core.ops.control_flow.ControlFlow.Continue
                                        vr9 =>
                                        let (r19, transcript10) ←
                                          aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                            dummy
                                            transcript9 vr9
                                        let cf19 ←
                                          core.result.Result.Insts.CoreOpsTry.branch
                                            r19
                                        match cf19 with
                                        |
                                          core.ops.control_flow.ControlFlow.Continue
                                          val9 =>
                                          let zc6 := index_mut_back5 val8
                                          let (_, index_mut_back6) ←
                                            Array.index_mut_usize zc6 6#usize
                                          let r20 ←
                                            aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                              «prefix» 10#u8
                                          let cf20 ←
                                            core.result.Result.Insts.CoreOpsTry.branch
                                              r20
                                          match cf20 with
                                          |
                                            core.ops.control_flow.ControlFlow.Continue
                                            vr10 =>
                                            let (r21, transcript11) ←
                                              aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                                dummy
                                                transcript10 vr10
                                            let cf21 ←
                                              core.result.Result.Insts.CoreOpsTry.branch
                                                r21
                                            match cf21 with
                                            |
                                              core.ops.control_flow.ControlFlow.Continue
                                              val10 =>
                                              let zc7 := index_mut_back6 val9
                                              let (_, index_mut_back7) ←
                                                Array.index_mut_usize zc7
                                                  7#usize
                                              let r22 ←
                                                aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                                  «prefix» 11#u8
                                              let cf22 ←
                                                core.result.Result.Insts.CoreOpsTry.branch
                                                  r22
                                              match cf22 with
                                              |
                                                core.ops.control_flow.ControlFlow.Continue
                                                vr11 =>
                                                let (r23, transcript12) ←
                                                  aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                                    dummy
                                                    transcript11 vr11
                                                let cf23 ←
                                                  core.result.Result.Insts.CoreOpsTry.branch
                                                    r23
                                                match cf23 with
                                                |
                                                  core.ops.control_flow.ControlFlow.Continue
                                                  val11 =>
                                                  let zc8 :=
                                                    index_mut_back7 val10
                                                  let (_, index_mut_back8) ←
                                                    Array.index_mut_usize zc8
                                                      8#usize
                                                  let r24 ←
                                                    aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                                      «prefix» 12#u8
                                                  let cf24 ←
                                                    core.result.Result.Insts.CoreOpsTry.branch
                                                      r24
                                                  match cf24 with
                                                  |
                                                    core.ops.control_flow.ControlFlow.Continue
                                                    vr12 =>
                                                    let (r25, transcript13) ←
                                                      aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                                        dummy
                                                        transcript12 vr12
                                                    let cf25 ←
                                                      core.result.Result.Insts.CoreOpsTry.branch
                                                        r25
                                                    match cf25 with
                                                    |
                                                      core.ops.control_flow.ControlFlow.Continue
                                                      val12 =>
                                                      let zc9 :=
                                                        index_mut_back8 val11
                                                      let (_, index_mut_back9)
                                                        ←
                                                        Array.index_mut_usize
                                                          zc9 9#usize
                                                      let r26 ←
                                                        aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                                          «prefix» 13#u8
                                                      let cf26 ←
                                                        core.result.Result.Insts.CoreOpsTry.branch
                                                          r26
                                                      match cf26 with
                                                      |
                                                        core.ops.control_flow.ControlFlow.Continue
                                                        vr13 =>
                                                        let (r27, transcript14)
                                                          ←
                                                          aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                                            dummy
                                                            transcript13 vr13
                                                        let cf27 ←
                                                          core.result.Result.Insts.CoreOpsTry.branch
                                                            r27
                                                        match cf27 with
                                                        |
                                                          core.ops.control_flow.ControlFlow.Continue
                                                          val13 =>
                                                          let r28 ←
                                                            aspis_r1_cost_probe.r1_wire.Prefix.validated_record
                                                              «prefix» 14#u8
                                                          let cf28 ←
                                                            core.result.Result.Insts.CoreOpsTry.branch
                                                              r28
                                                          match cf28 with
                                                          |
                                                            core.ops.control_flow.ControlFlow.Continue
                                                            vr14 =>
                                                            let (r29,
                                                              transcript15) ←
                                                              aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
                                                                dummy
                                                                transcript14
                                                                vr14
                                                            let cf29 ←
                                                              core.result.Result.Insts.CoreOpsTry.branch
                                                                r29
                                                            match cf29 with
                                                            |
                                                              core.ops.control_flow.ControlFlow.Continue
                                                              val14 =>
                                                              let zc10 :=
                                                                index_mut_back9
                                                                  val12
                                                              ok
                                                                (core.result.Result.Ok
                                                                {
                                                                  lambda := val,
                                                                  chi := val1,
                                                                  theta := val2,
                                                                  zc := zc10,
                                                                  mu := val13,
                                                                  eta := val14
                                                                },
                                                                transcript15)
                                                            |
                                                              core.ops.control_flow.ControlFlow.Break
                                                              residual =>
                                                              let r30 ←
                                                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                                  aspis_core.state_only_prefix.r0.Challenges
                                                                  (core.convert.FromSame
                                                                  aspis_r1_cost_probe.r1_wire.Error)
                                                                  residual
                                                              ok (r30,
                                                                transcript15)
                                                          |
                                                            core.ops.control_flow.ControlFlow.Break
                                                            residual =>
                                                            let r29 ←
                                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                                aspis_core.state_only_prefix.r0.Challenges
                                                                (core.convert.FromSame
                                                                aspis_r1_cost_probe.r1_wire.Error)
                                                                residual
                                                            ok (r29,
                                                              transcript14)
                                                        |
                                                          core.ops.control_flow.ControlFlow.Break
                                                          residual =>
                                                          let r28 ←
                                                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                              aspis_core.state_only_prefix.r0.Challenges
                                                              (core.convert.FromSame
                                                              aspis_r1_cost_probe.r1_wire.Error)
                                                              residual
                                                          ok (r28,
                                                            transcript14)
                                                      |
                                                        core.ops.control_flow.ControlFlow.Break
                                                        residual =>
                                                        let r27 ←
                                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                            aspis_core.state_only_prefix.r0.Challenges
                                                            (core.convert.FromSame
                                                            aspis_r1_cost_probe.r1_wire.Error)
                                                            residual
                                                        ok (r27, transcript13)
                                                    |
                                                      core.ops.control_flow.ControlFlow.Break
                                                      residual =>
                                                      let r26 ←
                                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                          aspis_core.state_only_prefix.r0.Challenges
                                                          (core.convert.FromSame
                                                          aspis_r1_cost_probe.r1_wire.Error)
                                                          residual
                                                      ok (r26, transcript13)
                                                  |
                                                    core.ops.control_flow.ControlFlow.Break
                                                    residual =>
                                                    let r25 ←
                                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                        aspis_core.state_only_prefix.r0.Challenges
                                                        (core.convert.FromSame
                                                        aspis_r1_cost_probe.r1_wire.Error)
                                                        residual
                                                    ok (r25, transcript12)
                                                |
                                                  core.ops.control_flow.ControlFlow.Break
                                                  residual =>
                                                  let r24 ←
                                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                      aspis_core.state_only_prefix.r0.Challenges
                                                      (core.convert.FromSame
                                                      aspis_r1_cost_probe.r1_wire.Error)
                                                      residual
                                                  ok (r24, transcript12)
                                              |
                                                core.ops.control_flow.ControlFlow.Break
                                                residual =>
                                                let r23 ←
                                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                    aspis_core.state_only_prefix.r0.Challenges
                                                    (core.convert.FromSame
                                                    aspis_r1_cost_probe.r1_wire.Error)
                                                    residual
                                                ok (r23, transcript11)
                                            |
                                              core.ops.control_flow.ControlFlow.Break
                                              residual =>
                                              let r22 ←
                                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                  aspis_core.state_only_prefix.r0.Challenges
                                                  (core.convert.FromSame
                                                  aspis_r1_cost_probe.r1_wire.Error)
                                                  residual
                                              ok (r22, transcript11)
                                          |
                                            core.ops.control_flow.ControlFlow.Break
                                            residual =>
                                            let r21 ←
                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                                aspis_core.state_only_prefix.r0.Challenges
                                                (core.convert.FromSame
                                                aspis_r1_cost_probe.r1_wire.Error)
                                                residual
                                            ok (r21, transcript10)
                                        |
                                          core.ops.control_flow.ControlFlow.Break
                                          residual =>
                                          let r20 ←
                                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                              aspis_core.state_only_prefix.r0.Challenges
                                              (core.convert.FromSame
                                              aspis_r1_cost_probe.r1_wire.Error)
                                              residual
                                          ok (r20, transcript10)
                                      | core.ops.control_flow.ControlFlow.Break
                                        residual =>
                                        let r19 ←
                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                            aspis_core.state_only_prefix.r0.Challenges
                                            (core.convert.FromSame
                                            aspis_r1_cost_probe.r1_wire.Error)
                                            residual
                                        ok (r19, transcript9))
                                    | core.ops.control_flow.ControlFlow.Break
                                      .ofResult (residual =>)
                                      let r18 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                          aspis_core.state_only_prefix.r0.Challenges
                                          (core.convert.FromSame
                                          aspis_r1_cost_probe.r1_wire.Error)
                                          residual)
                                      .done (r18, transcript9)
                                  | core.ops.control_flow.ControlFlow.Break
                                    .ofResult (residual =>)
                                    let r17 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                        aspis_core.state_only_prefix.r0.Challenges
                                        (core.convert.FromSame
                                        aspis_r1_cost_probe.r1_wire.Error)
                                        residual)
                                    .done (r17, transcript8)
                                | core.ops.control_flow.ControlFlow.Break
                                  .ofResult (residual =>)
                                  let r16 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      aspis_core.state_only_prefix.r0.Challenges
                                      (core.convert.FromSame
                                      aspis_r1_cost_probe.r1_wire.Error)
                                      residual)
                                  .done (r16, transcript8)
                              | core.ops.control_flow.ControlFlow.Break
                                .ofResult (residual =>)
                                let r15 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                    aspis_core.state_only_prefix.r0.Challenges
                                    (core.convert.FromSame
                                    aspis_r1_cost_probe.r1_wire.Error) residual)
                                .done (r15, transcript7)
                            | core.ops.control_flow.ControlFlow.Break residual
                              .ofResult (=>)
                              let r14 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                  aspis_core.state_only_prefix.r0.Challenges
                                  (core.convert.FromSame
                                  aspis_r1_cost_probe.r1_wire.Error) residual)
                              .done (r14, transcript7)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r13 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                aspis_core.state_only_prefix.r0.Challenges
                                (core.convert.FromSame
                                aspis_r1_cost_probe.r1_wire.Error) residual)
                            .done (r13, transcript6)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r12 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              aspis_core.state_only_prefix.r0.Challenges
                              (core.convert.FromSame
                              aspis_r1_cost_probe.r1_wire.Error) residual)
                          .done (r12, transcript6)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r11 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            aspis_core.state_only_prefix.r0.Challenges
                            (core.convert.FromSame
                            aspis_r1_cost_probe.r1_wire.Error) residual)
                        .done (r11, transcript5)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r10 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          aspis_core.state_only_prefix.r0.Challenges
                          (core.convert.FromSame
                          aspis_r1_cost_probe.r1_wire.Error) residual)
                      .done (r10, transcript5)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        aspis_core.state_only_prefix.r0.Challenges
                        (core.convert.FromSame
                        aspis_r1_cost_probe.r1_wire.Error) residual)
                    .done (r9, transcript4)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      aspis_core.state_only_prefix.r0.Challenges
                      (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                      residual)
                  .done (r8, transcript4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.state_only_prefix.r0.Challenges
                    (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                    residual)
                .done (r7, transcript3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.state_only_prefix.r0.Challenges
                  (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                  residual)
              .done (r6, transcript3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.state_only_prefix.r0.Challenges
                (core.convert.FromSame aspis_r1_cost_probe.r1_wire.Error)
                residual)
            .done (r5, transcript2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame
              aspis_r1_cost_probe.r1_wire.Error) residual)
          .done (r4, transcript2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame
            aspis_r1_cost_probe.r1_wire.Error) residual)
        .done (r3, transcript1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r2, transcript1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame
        aspis_r1_cost_probe.r1_wire.Error) residual)
    .done (r1, transcript)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem beginSemantic_source (D : aspis_core.digest.Digest32 Unit)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix) (transcript : SemanticTranscript.T) :
    (beginSemantic «prefix» transcript).run D = aspis_r1_cost_probe.r1_wire.begin D «prefix» transcript := by
  unfold beginSemantic aspis_r1_cost_probe.r1_wire.begin
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source, semanticInit_source, publicTranscript_source])

#check @beginSemantic_source
#print axioms beginSemantic_source
end AspisCampaign.SemanticCode
end

# Round 18 full statements and axioms

Final successful compiler stdout, verbatim. Local helper hypotheses are discharged in the accepted-run composition.

## AspisCampaignAcceptedMerkle.lean

```text
AspisCampaign.SemanticCode.accepted_merkle_context : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
        (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
        AspisRefine.Stage2.InputImage pub proof input →
          ∀ (H : AspisRefine.Oracle),
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof ()
                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
              ∃ mpub parsed p g q i,
                AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ∧
                  AspisR1.OraclePortAdmission.Guard
                      (AspisOneTx.take33
                        (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
                          (AspisRefine.codecModelBytes proof) parsed H 40)) ∧
                    (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = Bool.true
'AspisCampaign.SemanticCode.accepted_merkle_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.accepted_shared_parent_collision : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
        (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
        AspisRefine.Stage2.InputImage pub proof input →
          ∀ (H : AspisRefine.Oracle),
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof ()
                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
              ∃ mpub parsed p g q i,
                AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ∧
                  AspisR1.OraclePortAdmission.Guard
                      (AspisOneTx.take33
                        (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
                          (AspisRefine.codecModelBytes proof) parsed H 40)) ∧
                    (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = Bool.true ∧
                      ∀ (a b : Fin 22),
                        ↑(q a) / 4 = ↑(q b) / 4 →
                          AspisR1.OraclePortCompactDraft.slice (AspisR1.OraclePortSelectedDraft.opening parsed ↑a) 672
                                128 ≠
                              AspisR1.OraclePortCompactDraft.slice (AspisR1.OraclePortSelectedDraft.opening parsed ↑b)
                                672 128 →
                            AspisRefine.Collision.LeafDupColl H parsed q
'AspisCampaign.SemanticCode.accepted_shared_parent_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```

## AspisCampaignAcceptedGlobalCollision.lean

```text
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignAcceptedGlobalCollision.lean:54:6: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
AspisCampaign.SemanticCode.context_merkle_reads_model : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
      (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
      (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
      AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i →
        AspisR1.OraclePortAdmission.Guard
            (AspisOneTx.take33
              (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
                (AspisRefine.codecModelBytes proof) parsed H 40)) →
          ∀ (a : AspisV8R19.DuplexFrames.Bytes),
            FS2.Duplex.Read (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).1 a →
              FS2.Duplex.Read (AspisCampaign.SourceObservations.modelRun D input H).1 a
'AspisCampaign.SemanticCode.context_merkle_reads_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.accepted_collision_global : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
        AspisCampaign.Observed.Budget D s Q k →
          ∀ (H : AspisRefine.Oracle),
            ∀ item ∈ (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s [])).2.2,
              ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8),
                AspisRefine.Stage2.InputImage pub proof item.input →
                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof ()
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                    ∃ mpub parsed p g q i,
                      AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q
                          i ∧
                        (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = Bool.true ∧
                          (AspisRefine.Collision.LeafDupColl H parsed q →
                              AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                                (Q + 1111 * k)
                                (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s []))) ∧
                            ∀ (a b : Fin 22),
                              ↑(q a) / 4 = ↑(q b) / 4 →
                                AspisR1.OraclePortCompactDraft.slice (AspisR1.OraclePortSelectedDraft.opening parsed ↑a)
                                      672 128 ≠
                                    AspisR1.OraclePortCompactDraft.slice
                                      (AspisR1.OraclePortSelectedDraft.opening parsed ↑b) 672 128 →
                                  AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                                    (Q + 1111 * k)
                                    (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s []))
'AspisCampaign.SemanticCode.accepted_collision_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```

## AspisCampaignFinalRowReplay.lean

```text
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignFinalRowReplay.lean:83:44: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignFinalRowReplay.lean:84:8: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
AspisCampaign.SemanticCode.image_chain_message : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (mpub : AspisRefine.Semantic.ModelPublic)
  (parsed : AspisR1.OraclePortCompactDraft.Parsed),
  input.stored = AspisRefine.codecModelBytes proof →
    input.statement = mpub →
      (∀ (j : ℕ),
          j ≠ 33 →
            AspisR1.LiteralTranscript.erase (input.proof j) =
              AspisR1.LiteralTranscript.erase
                (AspisRefine.Messages.baseMsgs (AspisRefine.codecModelBytes proof) parsed j)) →
        ∀ (H : AspisRefine.Oracle) (n : ℕ),
          AspisR1.LiteralTranscript.erase
              ((AspisR33.pr D).msg input.stored input.proof n
                (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)) =
            AspisR1.LiteralTranscript.erase
              ((AspisR33.protocolR33 D (AspisRows40.Protocol.protocol D).extract).msg
                (AspisRefine.codecModelBytes proof)
                (AspisRefine.Messages.msgsOf D (AspisRows40.Protocol.protocol D).extract mpub
                  (AspisRefine.codecModelBytes proof) parsed H)
                n
                (AspisRefine.FinalRows.causalPrefix D (AspisRows40.Protocol.protocol D).extract mpub
                  (AspisRefine.codecModelBytes proof) parsed H n))
'AspisCampaign.SemanticCode.image_chain_message' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.SemanticCode.final_scalar_model_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
      (parsed : AspisR1.OraclePortCompactDraft.Parsed),
      AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (Option.some mpub) →
        AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = Option.some parsed →
          ∀ (n : ℕ),
            33 ≤ n →
              n < 40 →
                ∀ (row : Aeneas.Std.U8),
                  ↑row = n →
                    ∀ (payload : Aeneas.Std.Slice Aeneas.Std.U8) (m : AspisR1.SelectedTranscriptParams.Message),
                      (AspisR33.protocolR33 D (AspisRows40.Protocol.protocol D).extract).msg
                            (AspisRefine.codecModelBytes proof)
                            (AspisRefine.Messages.msgsOf D (AspisRows40.Protocol.protocol D).extract mpub
                              (AspisRefine.codecModelBytes proof) parsed H)
                            n
                            (AspisRefine.FinalRows.causalPrefix D (AspisRows40.Protocol.protocol D).extract mpub
                              (AspisRefine.codecModelBytes proof) parsed H n) =
                          AspisR1.LiteralTranscript.Message.payload m →
                        ↑m = AspisRefine.FinalRows.framed payload →
                          have J :=
                            AspisCampaign.SemanticCode.replayOracle
                              (AspisCampaign.SourceObservations.modelRun D input H).1;
                          have s :=
                            AspisRefine.FinalRows.causalState D (AspisRows40.Protocol.protocol D).extract mpub
                              (AspisRefine.codecModelBytes proof) parsed H n;
                          AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k (AspisRefine.dig J)
                              { state := AspisRefine.bytesOf s, hash := () } row payload =
                            AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k (AspisRefine.dig H)
                              { state := AspisRefine.bytesOf s, hash := () } row payload
'AspisCampaign.SemanticCode.final_scalar_model_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisCampaignCertificateReplay.lean

```text
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignCertificateReplay.lean:57:4: warning: Unused tactic linter: `change finalRoundSchedule J certificate (n + 1) b (st (34 + b)) = _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisCampaign.SemanticCode.scalar_preserves_schedule : ∀ (H J : AspisRefine.Oracle)
  (s : AspisV8R19.SourceDuplexStep.State) (row : Aeneas.Std.U8),
  ↑row < 96 →
    ∀ (payload : Aeneas.Std.Slice Aeneas.Std.U8),
      AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k (AspisRefine.dig J)
            { state := AspisRefine.bytesOf s, hash := () } row payload =
          AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k (AspisRefine.dig H)
            { state := AspisRefine.bytesOf s, hash := () } row payload →
        (R0P.SemSource.qm31Sample (AspisRefine.finalRoundDuplex J s row payload).1,
            (AspisRefine.finalRoundDuplex J s row payload).2) =
          (R0P.SemSource.qm31Sample (AspisRefine.finalRoundDuplex H s row payload).1,
            (AspisRefine.finalRoundDuplex H s row payload).2)
'AspisCampaign.SemanticCode.scalar_preserves_schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.SemanticCode.certificate_schedule_model_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
      (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
      (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
      AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i →
        ∀ (certificate : Aeneas.Std.Slice Aeneas.Std.U8),
          AspisRefine.Join.CertificateSlice proof certificate →
            ∀ (n b : ℕ),
              b + n ≤ 6 →
                have J :=
                  AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
                have st :=
                  AspisRefine.FinalRows.causalState D (AspisRows40.Protocol.protocol D).extract mpub
                    (AspisRefine.codecModelBytes proof) parsed H (34 + b);
                AspisRefine.finalRoundSchedule J certificate n b st =
                  AspisRefine.finalRoundSchedule H certificate n b st
'AspisCampaign.SemanticCode.certificate_schedule_model_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.final_rounds_of_schedule_eq : ∀ (H J : AspisRefine.Oracle)
  (s : AspisV8R19.SourceDuplexStep.State) (certificate : Aeneas.Std.Slice Aeneas.Std.U8)
  (current : AspisX1.aspis_core.field.wide_exact.WideExact),
  AspisRefine.CanonE current →
    AspisRefine.finalRoundSchedule J certificate 6 0 s = AspisRefine.finalRoundSchedule H certificate 6 0 s →
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds (AspisRefine.dig J)
          { state := AspisRefine.bytesOf s, hash := () } certificate current =
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds (AspisRefine.dig H)
          { state := AspisRefine.bytesOf s, hash := () } certificate current
'AspisCampaign.SemanticCode.final_rounds_of_schedule_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisCampaignFinalCheckReplay.lean

```text
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignFinalCheckReplay.lean:87:49: warning: This simp argument is unused:
  bind_tc_eq

Hint: Omit it from the simp argument list.
  [apply] simp only [transcript.Transcript.resume, pstate, bind_ok]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisCampaign.SemanticCode.context_final_check_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
      (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
      AspisRefine.Stage2.InputImage pub proof input →
        ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
          (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
          (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i →
            ∀ (message certificate : Aeneas.Std.Slice Aeneas.Std.U8),
              AspisRefine.Join.CertificateSlice proof certificate →
                ∀ (claim rhs : AspisX1.aspis_core.field.wide_exact.WideExact),
                  AspisRefine.CanonE claim →
                    AspisRefine.CanonE rhs →
                      AspisRefine.absE claim = Polynomial.eval i.data.alpha1 i.data.p1 →
                        AspisRefine.absE rhs =
                            AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK
                              (AspisR1.SelectedChallengeMap.rhoOf i.rho) (AspisR1.QueryResidualBridge.values i.data q) →
                          ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry),
                            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
                                  (AspisRefine.dig H) p message claim rhs geometry certificate ()
                                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                              have J :=
                                AspisCampaign.SemanticCode.replayOracle
                                  (AspisCampaign.SourceObservations.modelRun D input H).1;
                              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
                                  (AspisRefine.dig J) p message claim rhs geometry certificate ()
                                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
                                  (AspisRefine.dig H) p message claim rhs geometry certificate ()
                                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
'AspisCampaign.SemanticCode.context_final_check_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```

## AspisCampaignAcceptedTailReplay.lean

```text
/home/dombarker/project-offloads/future-version-20261111/p0/campaign/src/AspisCampaignAcceptedTailReplay.lean:89:13: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisCampaign.SemanticCode.context_merkle_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
        (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
        AspisRefine.Stage2.InputImage pub proof input →
          ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
            (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
            (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
            AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i →
              AspisR1.OraclePortAdmission.Guard
                  (AspisOneTx.take33
                    (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
                      (AspisRefine.codecModelBytes proof) parsed H 40)) →
                (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = Bool.true →
                  AspisRefine.Parser.joinMerkle
                      (AspisRefine.dig
                        (AspisCampaign.SemanticCode.replayOracle
                          (AspisCampaign.SourceObservations.modelRun D input H).1))
                      pub proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE p =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisCampaign.SemanticCode.context_merkle_model_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.context_accepted_tail_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
          (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
          AspisRefine.Stage2.InputImage pub proof input →
            ∀ (H : AspisRefine.Oracle) (mpub : AspisRefine.Semantic.ModelPublic)
              (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
              (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
              AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i →
                AspisR1.OraclePortAdmission.Guard
                    (AspisOneTx.take33
                      (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
                        (AspisRefine.codecModelBytes proof) parsed H 40)) →
                  (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = Bool.true →
                    ¬AspisRefine.Collision.LeafDupColl H parsed q →
                      AspisRefine.Parser.joinGeometry (AspisRefine.dig H) pub proof ()
                            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE g p =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                        AspisRefine.Parser.joinGeometry
                            (AspisRefine.dig
                              (AspisCampaign.SemanticCode.replayOracle
                                (AspisCampaign.SourceObservations.modelRun D input H).1))
                            pub proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE g p =
                          AspisRefine.Parser.joinGeometry (AspisRefine.dig H) pub proof ()
                            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE g p
'AspisCampaign.SemanticCode.context_accepted_tail_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```

## AspisCampaignAcceptedReplay.lean

```text
AspisCampaign.SemanticCode.after_caller_query_digest_independent : ∀ (H J : AspisRefine.Oracle) (g : AspisRefine.Join.G)
  (r : AspisCampaign.SemanticCode.CallerQueryOut),
  AspisCampaign.SemanticCode.afterCallerQuery (AspisRefine.dig J) g r =
    AspisCampaign.SemanticCode.afterCallerQuery (AspisRefine.dig H) g r
'AspisCampaign.SemanticCode.after_caller_query_digest_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
AspisCampaign.SemanticCode.prepare_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
      (proof : Aeneas.Std.Slice Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input),
      AspisRefine.Parser.PackedCallerAdmitted proof →
        AspisRefine.Stage2.InputImage pub proof input →
          ∀ (H : AspisRefine.Oracle),
            have J := AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed (AspisRefine.dig J) pub proof ()
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
                (Aeneas.Std.Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) =
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed (AspisRefine.dig H) pub proof ()
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
                (Aeneas.Std.Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO)
'AspisCampaign.SemanticCode.prepare_model_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
          AspisCampaign.Observed.Budget D s Q k →
            ∀ (H : AspisRefine.Oracle),
              ∀ item ∈ (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s [])).2.2,
                ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8),
                  AspisRefine.Parser.PackedCallerAdmitted proof →
                    AspisRefine.Stage2.InputImage pub proof item.input →
                      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof
                            () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                        ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                              (Q + 1111 * k)
                              (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s [])) →
                          have J :=
                            AspisCampaign.SemanticCode.replayOracle
                              (AspisCampaign.SourceObservations.modelRun D item.input H).1;
                          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig J) pub
                              proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub
                              proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
'AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
          AspisCampaign.Observed.Budget D s Q k →
            ∀ (H : AspisRefine.Oracle),
              ∀ item ∈ (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s [])).2.2,
                ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8),
                  AspisRefine.Parser.PackedCallerAdmitted proof →
                    AspisRefine.Stage2.InputImage pub proof item.input →
                      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof
                            () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                        ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                              (Q + 1111 * k)
                              (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s [])) →
                          have J :=
                            AspisCampaign.SemanticCode.replayOracle
                              (AspisCampaign.SourceObservations.modelRun D item.input H).1;
                          AspisCampaign.SemanticCode.callerQueryPrefix (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE >>=
                              AspisCampaign.SemanticCode.afterQueryDecision (AspisRefine.dig J) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                            AspisCampaign.SemanticCode.callerQueryPrefix (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE >>=
                              AspisCampaign.SemanticCode.afterQueryDecision (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
'AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```

## AspisCampaignRound18Audit.lean

```text
AspisCampaign.SemanticCode.accepted_collision_global : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
        AspisCampaign.Observed.Budget D s Q k →
          ∀ (H : AspisRefine.Oracle) (item : AspisCampaign.Submission),
            Membership.mem.{0, 0}
                (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0})).2.2 item →
              ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
                AspisRefine.Stage2.InputImage pub proof item.input →
                  Eq.{1}
                      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof
                        () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
                    ∃ mpub parsed p g q i,
                      AspisRefine.Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q
                          i ∧
                        Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2
                            Bool.true ∧
                          (AspisRefine.Collision.LeafDupColl H parsed q →
                              AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                                (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k))
                                (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0}))) ∧
                            ∀ (a b : Fin 22),
                              Eq.{1} (HDiv.hDiv.{0, 0, 0} (↑(q a)) 4) (HDiv.hDiv.{0, 0, 0} (↑(q b)) 4) →
                                Ne.{1}
                                    (AspisR1.OraclePortCompactDraft.slice
                                      (AspisR1.OraclePortSelectedDraft.opening parsed ↑a) 672 128)
                                    (AspisR1.OraclePortCompactDraft.slice
                                      (AspisR1.OraclePortSelectedDraft.opening parsed ↑b) 672 128) →
                                  AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                                    (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k))
                                    (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0}))
'AspisCampaign.SemanticCode.accepted_collision_global' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
          AspisCampaign.Observed.Budget D s Q k →
            ∀ (H : AspisRefine.Oracle) (item : AspisCampaign.Submission),
              Membership.mem.{0, 0}
                  (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0})).2.2 item →
                ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
                  AspisRefine.Parser.PackedCallerAdmitted proof →
                    AspisRefine.Stage2.InputImage pub proof item.input →
                      Eq.{1}
                          (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub
                            proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
                        ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                              (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k))
                              (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0})) →
                          have J :=
                            AspisCampaign.SemanticCode.replayOracle
                              (AspisCampaign.SourceObservations.modelRun D item.input H).1;
                          Eq.{1}
                            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig J) pub
                              proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub
                              proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
'AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
      AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
          AspisCampaign.Observed.Budget D s Q k →
            ∀ (H : AspisRefine.Oracle) (item : AspisCampaign.Submission),
              Membership.mem.{0, 0}
                  (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0})).2.2 item →
                ∀ (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
                  AspisRefine.Parser.PackedCallerAdmitted proof →
                    AspisRefine.Stage2.InputImage pub proof item.input →
                      Eq.{1}
                          (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub
                            proof () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
                        ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
                              (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k))
                              (AspisV8R19.MemoizedProgramLaw.eval H (AspisCampaign.Observed.run D s List.nil.{0})) →
                          have J :=
                            AspisCampaign.SemanticCode.replayOracle
                              (AspisCampaign.SourceObservations.modelRun D item.input H).1;
                          Eq.{1}
                            (Bind.bind.{0, 0}
                              (AspisCampaign.SemanticCode.callerQueryPrefix (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                              (AspisCampaign.SemanticCode.afterQueryDecision (AspisRefine.dig J) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE))
                            (Bind.bind.{0, 0}
                              (AspisCampaign.SemanticCode.callerQueryPrefix (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE)
                              (AspisCampaign.SemanticCode.afterQueryDecision (AspisRefine.dig H) pub proof
                                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE))
'AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
def AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
∀ {n : Aeneas.Std.Usize} (s : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (a : Aeneas.Std.Array.{0} Aeneas.Std.U8 n),
  Eq.{1} (AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{0, 0} Aeneas.Std.core.cmp.PartialEqU8 s a)
    (Aeneas.Std.Result.ok.{0} (Decidable.decide (Ne.{1} ↑s ↑a)))
def AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
∀ {T F U : Type} {N : Aeneas.Std.Usize} (inst : Aeneas.Std.core.ops.function.FnMut.{0, 0, 0} F T U)
  (a : Aeneas.Std.Array.{0} T N) (f : F),
  Eq.{1}
    (do
      let b ← AspisX1.core.array.Array.map.{0, 0, 0} inst a f
      Aeneas.Std.Result.ok.{0} ↑b)
    do
    let (ys, _) ← AspisContracts.CoreArraySliceOps.mapList inst (↑a) f
    Aeneas.Std.Result.ok.{0} ys
def AspisContracts.CoreIteratorAny.chunksExactU8 : Prop :=
∀ (ops : Aeneas.Std.core.ops.function.FnMut.{0, 0, 0} Unit (Aeneas.Std.Slice.{0} Aeneas.Std.U8) Bool)
  (source : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (iter : Aeneas.Std.core.slice.iter.ChunksExact.{0} Aeneas.Std.U8)
  (predicate : Aeneas.Std.Slice.{0} Aeneas.Std.U8 → Bool),
  Eq.{1} (Aeneas.Std.core.slice.Slice.chunks_exact.{0} source 8#usize) (Aeneas.Std.Result.ok.{0} iter) →
    (∀ (chunk : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
        Membership.mem.{0, 0} (Aeneas.Std.core.slice.iter.ChunksExact.chunks.{0} iter) chunk →
          Eq.{1} (Aeneas.Std.core.ops.function.FnMut.call_mut.{0, 0, 0} ops () chunk)
            (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (predicate chunk) ()))) →
      ∃ next,
        Eq.{1}
          (AspisX1.core.iter.traits.iterator.Iterator.any.default.{0, 0, 0}
            (Aeneas.Std.core.iter.traits.iterator.IteratorChunksExact.{0} Aeneas.Std.U8) ops iter ())
          (Aeneas.Std.Result.ok.{0}
            (Prod.mk.{0, 0} (List.any.{0} (Aeneas.Std.core.slice.iter.ChunksExact.chunks.{0} iter) predicate) next))
def AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
∀ {T E F : Type} (inst : Aeneas.Std.core.ops.function.FnOnce.{0, 0, 0} F E T)
  (r : Aeneas.Std.core.result.Result.{0, 0} T E) (f : F),
  Eq.{1} (AspisX1.core.result.Result.unwrap_or_else.{0, 0, 0} inst r f)
    (match r with
    | Aeneas.Std.core.result.Result.Ok.{0, 0} x => Aeneas.Std.Result.ok.{0} x
    | Aeneas.Std.core.result.Result.Err.{0, 0} e => Aeneas.Std.core.ops.function.FnOnce.call_once.{0, 0, 0} inst f e)
def AspisRefine.Stage2.InputImage : AspisRefine.Join.Public →
  Aeneas.Std.Slice.{0} Aeneas.Std.U8 → AspisR1.OraclePortStoredExperimentC4.Input → Prop :=
fun pub proof input =>
  ∃ mpub parsed,
    Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
      Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
        Eq.{1} input.stored (AspisRefine.codecModelBytes proof) ∧
          Eq.{1} input.statement mpub ∧
            ∀ (j : ℕ),
              Ne.{1} j 33 →
                Eq.{1} (AspisR1.LiteralTranscript.erase (input.proof j))
                  (AspisR1.LiteralTranscript.erase
                    (AspisRefine.Messages.baseMsgs (AspisRefine.codecModelBytes proof) parsed j))
def AspisRefine.Join.Context : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.LiteralByteProtocol.Extractor →
    AspisRefine.Join.Public →
      Aeneas.Std.Slice.{0} Aeneas.Std.U8 →
        (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
          AspisRefine.Semantic.ModelPublic →
            AspisR1.OraclePortCompactDraft.Parsed →
              AspisX1.aspis_r1_cost_probe.verifier.Prepared →
                AspisRefine.Join.G → (Fin 22 → Fin 262144) → AspisR1.RecordedBinaryExperimentBin.SourceInputs → Prop :=
fun D X pub proof H mpub parsed p g q i =>
  Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
    Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
      Eq.{1}
          (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed (AspisRefine.dig H) pub proof ()
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
            (Aeneas.Std.Array.repeat.{0} 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO))
          (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} p) g)) ∧
        Eq.{1}
            (AspisR1.OraclePortSelectedDraft.queries
              (AspisOneTx.take33
                (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40)))
            (Option.some.{0} q) ∧
          Eq.{1}
            (AspisR1.OraclePortStoredDecisionDraftC4.input parsed q
              (AspisOneTx.take33
                (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40)))
            (Option.some.{0} i)
def AspisRefine.Collision.LeafDupColl : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
  AspisR1.OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Prop :=
fun H p q =>
  ∃ kind i j,
    Eq.{1} (AspisR1.OraclePortSelectedDraft.index q ↑kind ↑i) (AspisR1.OraclePortSelectedDraft.index q ↑kind ↑j) ∧
      Ne.{1} (AspisR1.OraclePortSelectedDraft.leaf p ↑kind ↑i) (AspisR1.OraclePortSelectedDraft.leaf p ↑kind ↑j) ∧
        Eq.{1} (H (AspisR1.OraclePortSelectedDraft.leaf p ↑kind ↑i))
          (H (AspisR1.OraclePortSelectedDraft.leaf p ↑kind ↑j))
@[reducible] def AspisR1.BinCombinedMerkleCollision.Coll : {O : Type} →
  AspisV8R19.SourceDuplexStep.State →
    ℕ → AspisV8R19.MemoizedProgramLaw.View AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State O → Prop :=
fun {O} iv Q v => AspisR1.BinRawByteCollisionTargets.event iv Q v
AspisCampaign.Observed.collision_mass : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (s : AspisCampaign.Observed.Strategy) (Q k : ℕ),
  AspisCampaign.Observed.Budget D s Q k →
    LE.le.{0}
      (AspisV8R19.MemoizedProgramLaw.lazyMean (AspisCampaign.Observed.run D s List.nil.{0}) FS.emptyTable fun v =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv
            (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k)) v))
      (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q (HMul.hMul.{0, 0, 0} 1111 k)))
'AspisCampaign.Observed.collision_mass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

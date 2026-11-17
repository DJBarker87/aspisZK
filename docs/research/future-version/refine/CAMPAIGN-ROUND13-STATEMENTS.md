# Round 13 full statements and axioms audit

Exact stdout of `CAMPAIGN-r13-audit-2`, exit 0, joint X20.
The campaign statement printed at the end is MODEL ONLY; no pinned join is claimed.

```lean
AspisCampaign.SemanticCode.model_semantic_row_log : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (n : ℕ),
      LE.le.{0} 1 n →
        LE.le.{0} n 26 →
          ∃ mpub parsed,
            Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
              Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
                Eq.{1}
                  (AspisV8R19.MemoizedProgramLaw.eval H
                      (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram).1
                  (have q :=
                    AspisR1.RawTranscriptFrameBytes.absorb
                      (AspisRefine.Messages.causalState H mpub (AspisRefine.codecModelBytes proof) parsed n) n
                      (AspisR1.OraclePortCompactDraft.rowBytes
                        (AspisRefine.Messages.storedView (AspisRefine.codecModelBytes proof) parsed) n);
                  have a := H q;
                  HAppend.hAppend.{0, 0, 0}
                    (List.cons.{0} (Prod.mk.{0, 0} q a)
                      (List.cons.{0}
                        (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))
                          (H (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))))
                        (List.cons.{0}
                          (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))
                            (H (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))))
                          List.nil.{0})))
                    (ite.{1} (Eq.{1} n 26)
                      (List.cons.{0}
                        (Prod.mk.{0, 0}
                          (AspisR1.RawTranscriptFrameBytes.reseed mpub.tag (AspisV8R19.SourceDuplexStep.step H a).2)
                          (H
                            (AspisR1.RawTranscriptFrameBytes.reseed mpub.tag (AspisV8R19.SourceDuplexStep.step H a).2)))
                        List.nil.{0})
                      List.nil.{0}))
'AspisCampaign.SemanticCode.model_semantic_row_log' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.native_block_log : ∀ (H : AspisRefine.Oracle) (s : AspisV8R19.SourceDuplexStep.State)
  (next row : Aeneas.Std.U8) (frame : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisRefine.SemanticTranscript.sample_block_validated
            (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.mk.{0} (AspisRefine.bytesOf s) () next) row
            frame).program).1
    (ite.{1} (Eq.{1} row next)
      (have q := AspisR1.RawTranscriptFrameBytes.absorb s (↑row) (AspisRefine.codecModelBytes frame);
      have a := H q;
      List.cons.{0} (Prod.mk.{0, 0} q a)
        (List.cons.{0}
          (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))
            (H (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))))
          (List.cons.{0}
            (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))
              (H (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))))
            List.nil.{0})))
      List.nil.{0})
'AspisCampaign.SemanticCode.native_block_log' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.native_semantic_row_covered : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∀ (H : AspisRefine.Oracle) (n : ℕ),
          LE.le.{0} 1 n →
            LE.le.{0} n 26 →
              ∃ mpub,
                Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
                  ∀ (pair : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
                    Membership.mem.{0, 0}
                        (AspisV8R19.MemoizedProgramLaw.eval H
                            (AspisRefine.SemanticTranscript.sample_block_validated
                                (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.mk.{0}
                                  (AspisRefine.bytesOf
                                    (AspisRefine.SemanticTranscript.recordState H source.2 n
                                      (H
                                        (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                                          (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof))))))
                                  () (AspisRefine.SemanticTranscript.byteRow n))
                                (AspisRefine.SemanticTranscript.byteRow n)
                                (AspisRefine.SemanticTranscript.recordAt source.2
                                  (AspisRefine.SemanticTranscript.byteRow n))).program).1
                        pair →
                      Membership.mem.{0, 0} (AspisCampaign.SourceObservations.modelRun D input H).1 pair
'AspisCampaign.SemanticCode.native_semantic_row_covered' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.native_record_state_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (n : ℕ),
              LE.le.{0} 1 n →
                LE.le.{0} n 26 →
                  have J :=
                    AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
                  Eq.{1}
                    (AspisRefine.SemanticTranscript.recordState J source.2 n
                      (J
                        (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                          (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof)))))
                    (AspisRefine.SemanticTranscript.recordState H source.2 n
                      (H
                        (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                          (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof)))))
'AspisCampaign.SemanticCode.native_record_state_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.native_semantic_row_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (n : ℕ),
              LE.le.{0} 1 n →
                LE.le.{0} n 26 →
                  have code := fun K =>
                    AspisRefine.SemanticTranscript.sample_block_validated
                      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.mk.{0}
                        (AspisRefine.bytesOf
                          (AspisRefine.SemanticTranscript.recordState K source.2 n
                            (K
                              (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                                (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof))))))
                        () (AspisRefine.SemanticTranscript.byteRow n))
                      (AspisRefine.SemanticTranscript.byteRow n)
                      (AspisRefine.SemanticTranscript.recordAt source.2 (AspisRefine.SemanticTranscript.byteRow n));
                  Eq.{1}
                    (AspisV8R19.MemoizedProgramLaw.eval
                      (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
                      (code
                          (AspisCampaign.SemanticCode.replayOracle
                            (AspisCampaign.SourceObservations.modelRun D input H).1)).program)
                    (AspisV8R19.MemoizedProgramLaw.eval H (code H).program)
'AspisCampaign.SemanticCode.native_semantic_row_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.native_samplers_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (n : ℕ),
              LE.le.{0} 1 n →
                LE.le.{0} n 26 →
                  have J :=
                    AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
                  have record :=
                    { row := AspisRefine.SemanticTranscript.byteRow n,
                      framed :=
                        AspisRefine.SemanticTranscript.recordAt source.2 (AspisRefine.SemanticTranscript.byteRow n) };
                  Eq.{1}
                      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated.{0} (AspisRefine.dig J)
                        (AspisCampaign.SemanticCode.nativeRecordTranscript J mpub proof source.2 n) record)
                      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated.{0} (AspisRefine.dig H)
                        (AspisCampaign.SemanticCode.nativeRecordTranscript H mpub proof source.2 n) record) ∧
                    Eq.{1}
                      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated.{0} (AspisRefine.dig J)
                        (AspisCampaign.SemanticCode.nativeRecordTranscript J mpub proof source.2 n) record)
                      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated.{0} (AspisRefine.dig H)
                        (AspisCampaign.SemanticCode.nativeRecordTranscript H mpub proof source.2 n) record)
'AspisCampaign.SemanticCode.native_samplers_model_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3}]
AspisCampaign.SemanticCode.model_initial_row_log : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle),
      ∃ mpub,
        Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
          Eq.{1}
            (AspisV8R19.MemoizedProgramLaw.eval H
                (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof 0).toProgram).1
            (have q :=
              AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof));
            have z := H q;
            have a := H (AspisR1.RawTranscriptFrameBytes.rowZero z);
            List.cons.{0} (Prod.mk.{0, 0} q z)
              (List.cons.{0} (Prod.mk.{0, 0} (AspisR1.RawTranscriptFrameBytes.rowZero z) a)
                (List.cons.{0}
                  (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))
                    (H (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))))
                  (List.cons.{0}
                    (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))
                      (H (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))))
                    List.nil.{0}))))
'AspisCampaign.SemanticCode.model_initial_row_log' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.native_initial_row_covered : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∀ (H : AspisRefine.Oracle),
          ∃ mpub,
            Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
              ∀ (pair : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
                Membership.mem.{0, 0}
                    (AspisV8R19.MemoizedProgramLaw.eval H
                        (AspisRefine.SemanticTranscript.sample_block_validated
                            (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.mk.{0}
                              (AspisRefine.bytesOf
                                (H
                                  (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
                                    (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof)))))
                              () 0#u8)
                            0#u8 (AspisRefine.SemanticTranscript.recordAt source.2 0#u8)).program).1
                    pair →
                  Membership.mem.{0, 0} (AspisCampaign.SourceObservations.modelRun D input H).1 pair
'AspisCampaign.SemanticCode.native_initial_row_covered' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.model_opening_row_log : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (n : ℕ),
      LE.le.{0} 27 n →
        LE.le.{0} n 30 →
          ∃ mpub parsed,
            Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
              Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
                Eq.{1}
                  (AspisV8R19.MemoizedProgramLaw.eval H
                      (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram).1
                  (have q :=
                    AspisR1.RawTranscriptFrameBytes.absorb
                      (AspisRefine.Messages.causalState H mpub (AspisRefine.codecModelBytes proof) parsed n) n
                      (AspisR1.OraclePortCompactDraft.rowBytes
                        (AspisRefine.Messages.storedView (AspisRefine.codecModelBytes proof) parsed) n);
                  have a := H q;
                  HAppend.hAppend.{0, 0, 0}
                    (List.cons.{0} (Prod.mk.{0, 0} q a)
                      (List.cons.{0}
                        (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))
                          (H (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))))
                        (List.cons.{0}
                          (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))
                            (H (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))))
                          List.nil.{0})))
                    (ite.{1} (Eq.{1} n 26)
                      (List.cons.{0}
                        (Prod.mk.{0, 0}
                          (AspisR1.RawTranscriptFrameBytes.reseed mpub.tag (AspisV8R19.SourceDuplexStep.step H a).2)
                          (H
                            (AspisR1.RawTranscriptFrameBytes.reseed mpub.tag (AspisV8R19.SourceDuplexStep.step H a).2)))
                        List.nil.{0})
                      List.nil.{0}))
'AspisCampaign.SemanticCode.model_opening_row_log' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.opening_block_log : ∀ (H : AspisRefine.Oracle) (s : AspisV8R19.SourceDuplexStep.State)
  (row : Aeneas.Std.U8) (payload : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisRefine.Transcript.block
            (AspisX1.aspis_r1_cost_probe.transcript.Transcript.mk.{0} (AspisRefine.bytesOf s) ()) row
            payload).program).1
    (have q := AspisR1.RawTranscriptFrameBytes.absorb s (↑row) (AspisRefine.FinalRows.framed payload);
    have a := H q;
    List.cons.{0} (Prod.mk.{0, 0} q a)
      (List.cons.{0}
        (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))
          (H (AspisV8R19.DuplexFrames.squeeze (AspisV8R19.SourceDuplexStep.bytes a))))
        (List.cons.{0}
          (Prod.mk.{0, 0} (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))
            (H (AspisV8R19.DuplexFrames.advance (AspisV8R19.SourceDuplexStep.bytes a))))
          List.nil.{0})))
'AspisCampaign.SemanticCode.opening_block_log' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.opening_block_covered : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∀ (H : AspisRefine.Oracle) (row : Aeneas.Std.U8),
          LE.le.{0} 27 ↑row →
            LE.le.{0} (↑row) 30 →
              ∃ mpub,
                Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
                  ∀ (payload : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
                    Eq.{1} (AspisRefine.FinalRows.framed payload) (AspisRefine.Messages.viewSupplier source.1 ↑row) →
                      ∀ (pair : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
                        Membership.mem.{0, 0}
                            (AspisV8R19.MemoizedProgramLaw.eval H
                                (AspisRefine.Transcript.block
                                    (AspisX1.aspis_r1_cost_probe.transcript.Transcript.mk.{0}
                                      (AspisRefine.bytesOf
                                        (AspisRefine.Messages.causalState H mpub (AspisRefine.codecModelBytes proof)
                                          (AspisRefine.Parser.abstractPackedParsed proof source) ↑row))
                                      ())
                                    row payload).program).1
                            pair →
                          Membership.mem.{0, 0} (AspisCampaign.SourceObservations.modelRun D input H).1 pair
'AspisCampaign.SemanticCode.opening_block_covered' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.opening_block_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (row : Aeneas.Std.U8),
              LE.le.{0} 27 ↑row →
                LE.le.{0} (↑row) 30 →
                  ∀ (payload : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
                    Eq.{1} (AspisRefine.FinalRows.framed payload) (AspisRefine.Messages.viewSupplier source.1 ↑row) →
                      have code := fun K =>
                        AspisRefine.Transcript.block
                          (AspisX1.aspis_r1_cost_probe.transcript.Transcript.mk.{0}
                            (AspisRefine.bytesOf
                              (AspisRefine.Messages.causalState K mpub (AspisRefine.codecModelBytes proof)
                                (AspisRefine.Parser.abstractPackedParsed proof source) ↑row))
                            ())
                          row payload;
                      Eq.{1}
                        (AspisV8R19.MemoizedProgramLaw.eval
                          (AspisCampaign.SemanticCode.replayOracle
                            (AspisCampaign.SourceObservations.modelRun D input H).1)
                          (code
                              (AspisCampaign.SemanticCode.replayOracle
                                (AspisCampaign.SourceObservations.modelRun D input H).1)).program)
                        (AspisV8R19.MemoizedProgramLaw.eval H (code H).program)
'AspisCampaign.SemanticCode.opening_block_model_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.opening_scalar_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (row : Aeneas.Std.U8),
              LE.le.{0} 27 ↑row →
                LE.le.{0} (↑row) 30 →
                  ∀ (payload : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (nonzero : Bool),
                    Eq.{1} (AspisRefine.FinalRows.framed payload) (AspisRefine.Messages.viewSupplier source.1 ↑row) →
                      have state := fun K =>
                        AspisX1.aspis_r1_cost_probe.transcript.Transcript.mk.{0}
                          (AspisRefine.bytesOf
                            (AspisRefine.Messages.causalState K mpub (AspisRefine.codecModelBytes proof)
                              (AspisRefine.Parser.abstractPackedParsed proof source) ↑row))
                          ();
                      have J :=
                        AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
                      Eq.{1}
                        (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar.{0} (AspisRefine.dig J) (state J) row
                          payload nonzero)
                        (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar.{0} (AspisRefine.dig H) (state H) row
                          payload nonzero)
'AspisCampaign.SemanticCode.opening_scalar_model_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
AspisCampaign.SemanticCode.actual_opening_payload_frame : ∀ (v : AspisX1.aspis_r1_cost_probe.verifier.View) (j : Fin 3),
  Eq.{1} (AspisRefine.FinalRows.framed (AspisCampaign.SemanticCode.actualOpeningPayload v j))
    (AspisRefine.Messages.viewSupplier v (HAdd.hAdd.{0, 0, 0} 27 ↑j))
'AspisCampaign.SemanticCode.actual_opening_payload_frame' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisCampaign.SemanticCode.actual_opening_scalars_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∃ mpub,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            ∀ (H : AspisRefine.Oracle) (j : Fin 3),
              have state := fun K =>
                AspisX1.aspis_r1_cost_probe.transcript.Transcript.mk.{0}
                  (AspisRefine.bytesOf
                    (AspisRefine.Messages.causalState K mpub (AspisRefine.codecModelBytes proof)
                      (AspisRefine.Parser.abstractPackedParsed proof source) (HAdd.hAdd.{0, 0, 0} 27 ↑j)))
                  ();
              have J := AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1;
              Eq.{1}
                (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar.{0} (AspisRefine.dig J) (state J)
                  (AspisRefine.SemanticTranscript.byteRow (HAdd.hAdd.{0, 0, 0} 27 ↑j))
                  (AspisCampaign.SemanticCode.actualOpeningPayload source.1 j) (Decidable.decide (Eq.{1} (↑j) 0)))
                (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar.{0} (AspisRefine.dig H) (state H)
                  (AspisRefine.SemanticTranscript.byteRow (HAdd.hAdd.{0, 0, 0} 27 ↑j))
                  (AspisCampaign.SemanticCode.actualOpeningPayload source.1 j) (Decidable.decide (Eq.{1} (↑j) 0)))
'AspisCampaign.SemanticCode.actual_opening_scalars_model_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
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
def AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
∀ {T : Type} (A : Type) (v : Aeneas.Std.alloc.vec.Vec.{0} T) (n : Aeneas.Std.Usize)
  (r : Aeneas.Std.core.result.Result.{0, 0} Unit AspisX1.alloc.collections.TryReserveError)
  (out : Aeneas.Std.alloc.vec.Vec.{0} T),
  Eq.{1} (AspisX1.alloc.vec.Vec.try_reserve_exact.{0, 0} A v n) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} r out)) →
    Eq.{1} out v
def AspisContracts.TrustedStd.rangeClone : Prop :=
∀ (r : Aeneas.Std.core.ops.range.Range.{0} Aeneas.Std.Usize),
  Eq.{1} (AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{0} Aeneas.Std.core.clone.CloneUsize r)
    (Aeneas.Std.Result.ok.{0} r)
def AspisCampaign.SourceObservations.VerifierResultFactorisation : AspisR1.LiteralByteProtocol.Decoder → Prop :=
fun D =>
  ∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input),
    AspisRefine.Stage2.InputImage pub proof input →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
def AspisCampaign.SourceObservations.EntryResultFactorisation : AspisR1.LiteralByteProtocol.Decoder →
  AspisRefine.Stage2.EntryContext → AspisR1.OraclePortStoredExperimentC4.Input → Prop :=
fun D c input =>
  ∃ observe,
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      Eq.{1}
        (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data
          c.current_slot)
        (observe (AspisCampaign.SourceObservations.modelRun D input H))
AspisCampaign.Observed.campaign : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy)
  (Q_tot k : ℕ),
  AspisCampaign.Observed.Budget D s Q_tot k →
    LE.le.{0} (AspisCampaign.Observed.failureProbability D s k)
        (Min.min.{0} 1
          (HAdd.hAdd.{0, 0, 0}
            (HAdd.hAdd.{0, 0, 0}
              (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
              (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
            (HMul.hMul.{0, 0, 0} (↑k)
              (HAdd.hAdd.{0, 0, 0}
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                    (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))))) ∧
      LE.le.{0}
          (Min.min.{0} 1
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0}
                (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
                (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
              (HMul.hMul.{0, 0, 0} (↑k)
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0}
                    (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                      (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                    (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454))))))
          (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} ↑Q_tot ↑k) (HPow.hPow.{0, 0, 0} 2 100)) ∧
        LE.le.{0} (AspisCampaign.Observed.failureProbability D s k) 1
'AspisCampaign.Observed.campaign' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.indexed_rows_no_wrap : ∀ (n : ℕ),
  LE.le.{0} n 30 →
    Eq.{1} (↑(Aeneas.Std.U8.wrapping_add 160#u8 (AspisRefine.SemanticTranscript.byteRow n)))
        (HAdd.hAdd.{0, 0, 0} 160 n) ∧
      Eq.{1} (↑((AspisRefine.SemanticTranscript.byteRow n).wrapping_add 1#u8)) (HAdd.hAdd.{0, 0, 0} n 1)
'AspisCampaign.SemanticCode.indexed_rows_no_wrap' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

# Round 15 full elaborated statements

From P1-PARSE-r15-audit-2, exit 0. Definitions retain their source bodies; all theorem types below include every section parameter.

```lean
AspisRefine.Join.SecondFoldEndpointOC : AspisR1.OraclePortCompactDraft.Parsed →
  Aeneas.Std.Slice Aeneas.Std.U8 →
    Aeneas.Std.Array Aeneas.Std.U32 22#usize →
      AspisX1.aspis_core.field.QM31 →
        Aeneas.Std.Array AspisRefine.Join.E 2#usize →
          AspisRefine.Join.G →
            AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry →
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook →
                AspisRefine.Relation.ModelData → (Fin 22 → Fin 262144) → AspisAcceptance.KQ → Prop
AspisRefine.Stage2.Bad : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.LiteralByteProtocol.Extractor →
    AspisRefine.Stage2.EntryContext →
      (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
        AspisR1.OraclePortStoredExperimentC4.Input → Prop
AspisRefine.Join.second_payload_consistent : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (stored : AspisV8R19.DuplexFrames.Bytes) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
  AspisOneTx.parseSummed stored = some parsed →
    ∀ (q : Fin 22 → Fin 262144),
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
        ¬AspisRefine.Collision.LeafDupColl H parsed q →
          ∀ (i j : Fin 22),
            ↑(q i) / 4 = ↑(q j) / 4 →
              AspisR1.OraclePortPackedChoiceC4.payload parsed 2 ↑i =
                AspisR1.OraclePortPackedChoiceC4.payload parsed 2 ↑j
AspisRefine.Join.authentication_join : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisRefine.Join.PublicEndpoint pub →
    (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
        AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
          AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
            AspisRefine.Join.SemEndpoint pub proof H
              (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40) parsed) →
      (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
          (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
          (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
            AspisRefine.Join.MerkleEndpoint pub proof H p parsed q) →
        AspisContracts.CoreArraySliceOps.sliceArrayNe →
          AspisRefine.Join.PublicPre pub →
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof ()
                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
              ∃ mpub parsed p g q i,
                AspisRefine.Join.Context D X pub proof H mpub parsed p g q i ∧
                  have tr := AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40;
                  AspisR1.OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
                    tr.rounds.length = 40 ∧
                      AspisOneTx.parseReachedS (AspisRefine.codecModelBytes proof) tr = some parsed ∧
                        (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true
AspisRefine.Join.acceptance_join_oc : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisRefine.Join.PublicEndpoint pub →
    (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
        AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
          AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
            AspisRefine.Join.SemEndpoint pub proof H
              (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40) parsed) →
      (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
          (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
          (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
            ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
              (openings : Aeneas.Std.Slice Aeneas.Std.U8),
              AspisRefine.Join.FoldContext proof p geometry openings →
                AspisRefine.Join.FirstFoldEndpoint openings p g geometry i.data q
                  (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
        (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
            (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
            (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
            AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
              ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                AspisRefine.Join.FoldContext proof p geometry openings →
                  AspisRefine.Join.SecondFoldEndpointOC parsed openings p.queries p.rho p.alpha g geometry
                    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE i.data q
                    (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
          (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
              (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
              (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
              AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                AspisRefine.Join.WeightsEndpoint p i.data) →
            (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                  ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                    (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                    AspisRefine.Join.FoldContext proof p geometry openings →
                      ∀ (v : AspisX1.aspis_r1_cost_probe.verifier.View),
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view proof =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v) →
                          ∀ (certificate : Aeneas.Std.Slice Aeneas.Std.U8),
                            AspisRefine.Join.CertificateSlice proof certificate →
                              ∀ (claim rhs : AspisRefine.Join.E),
                                AspisRefine.Join.FinalSumcheckEndpoint H p v.final_message certificate claim rhs
                                  geometry
                                  (AspisR1.OraclePortStoredDecisionDraftC4.typedRows parsed q
                                    (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed
                                      H 40))
                                  i.data q (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
              (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                  (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                  (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                  AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                    AspisRefine.Join.MerkleEndpoint pub proof H p parsed q) →
                AspisContracts.CoreArraySliceOps.sliceArrayNe →
                  (∀ (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                      (q : Fin 22 → Fin 262144),
                      AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
                        AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
                          AspisR1.OraclePortSelectedDraft.queries
                                (AspisOneTx.take33
                                  (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H
                                    40)) =
                              some q →
                            ¬AspisRefine.Collision.LeafDupColl H parsed q) →
                    AspisRefine.Join.PublicPre pub →
                      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (AspisRefine.dig H) pub proof
                            () AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
                        ∃ mpub parsed,
                          AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) ∧
                            AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed ∧
                              have tr :=
                                AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H
                                  40;
                              AspisR1.OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
                                tr.rounds.length = 40 ∧
                                  ∃ p q i,
                                    AspisOneTx.parseReachedS (AspisRefine.codecModelBytes proof) tr = some p ∧
                                      AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 tr) = some q ∧
                                        (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).2 =
                                            true ∧
                                          AspisR1.OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33 tr) =
                                              some i ∧
                                            AspisOneTx.verifyS
                                                (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q tr) i =
                                              true
AspisRefine.Stage2.transcript_off33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (a b : AspisR1.LiteralByteProtocol.Proof),
  (∀ (j : ℕ), j ≠ 33 → AspisR1.LiteralTranscript.erase (a j) = AspisR1.LiteralTranscript.erase (b j)) →
    ∀ (n : ℕ),
      AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n) =
        AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n)
AspisRefine.Stage2.image_reached : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisRefine.Join.Public)
  (proof : Aeneas.Std.Slice Aeneas.Std.U8) (mpub : AspisRefine.Semantic.ModelPublic)
  (parsed : AspisR1.OraclePortCompactDraft.Parsed),
  AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
    AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
      AspisRefine.Stage2.InputImage pub proof (AspisV8R19.MemoizedProgramLaw.eval H P).2 →
        AspisR33.Run.reached40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H =
          AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40
AspisRefine.Stage2.covered : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public), AspisRefine.Join.PublicEndpoint pub) →
    (∀ (pub : AspisRefine.Semantic.EmittedPublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
        (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
        (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
        AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
          AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
            AspisRefine.Join.SemEndpoint pub proof H
              (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40) parsed) →
      (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
          (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
          (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
          (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
          (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
            AspisRefine.Join.MerkleEndpoint pub proof H p parsed q) →
        AspisContracts.CoreArraySliceOps.sliceArrayNe →
          ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
            (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
              ∀ (c : AspisRefine.Stage2.EntryContext)
                (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                AspisRefine.Stage2.RustAccepts c H (AspisV8R19.MemoizedProgramLaw.eval H P).2 →
                  AspisRefine.Stage2.Bad D X c H (AspisV8R19.MemoizedProgramLaw.eval H P).2 →
                    AspisR1.RecordedBinaryExperimentBin.binaryCollision (Q + 1111)
                      (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P))
AspisRefine.Stage2.rust_refines_offCollision : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public), AspisRefine.Join.PublicEndpoint pub) →
    (∀ (pub : AspisRefine.Semantic.EmittedPublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
        (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
        (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
        AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
          AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
            AspisRefine.Join.SemEndpoint pub proof H
              (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40) parsed) →
      (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
          (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
          (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
          (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
          (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
            ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
              (openings : Aeneas.Std.Slice Aeneas.Std.U8),
              AspisRefine.Join.FoldContext proof p geometry openings →
                AspisRefine.Join.FirstFoldEndpoint openings p g geometry i.data q
                  (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
        (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
            (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
            (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
            (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
            (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
            AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
              ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                AspisRefine.Join.FoldContext proof p geometry openings →
                  AspisRefine.Join.SecondFoldEndpointOC parsed openings p.queries p.rho p.alpha g geometry
                    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE i.data q
                    (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
          (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
              (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
              (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
              (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
              (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
              AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                AspisRefine.Join.WeightsEndpoint p i.data) →
            (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
                (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
                (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                  ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                    (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                    AspisRefine.Join.FoldContext proof p geometry openings →
                      ∀ (v : AspisX1.aspis_r1_cost_probe.verifier.View),
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view proof =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v) →
                          ∀ (certificate : Aeneas.Std.Slice Aeneas.Std.U8),
                            AspisRefine.Join.CertificateSlice proof certificate →
                              ∀ (claim rhs : AspisRefine.Join.E),
                                AspisRefine.Join.FinalSumcheckEndpoint H p v.final_message certificate claim rhs
                                  geometry
                                  (AspisR1.OraclePortStoredDecisionDraftC4.typedRows parsed q
                                    (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed
                                      H 40))
                                  i.data q (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
              (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
                  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
                  (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                  (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                  (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                  AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                    AspisRefine.Join.MerkleEndpoint pub proof H p parsed q) →
                AspisContracts.CoreArraySliceOps.sliceArrayNe →
                  ∀ (c : AspisRefine.Stage2.EntryContext)
                    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
                    (input : AspisR1.OraclePortStoredExperimentC4.Input),
                    AspisRefine.Stage2.RustAccepts c H input →
                      ¬AspisRefine.Stage2.Bad D X c H input → AspisRefine.Transport.ModelAccepts D H input
AspisRefine.Stage2.rust_failure_bound_oc : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public), AspisRefine.Join.PublicEndpoint pub) →
    (∀ (pub : AspisRefine.Semantic.EmittedPublic) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
        (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
        (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed),
        AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (some mpub) →
          AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof) = some parsed →
            AspisRefine.Join.SemEndpoint pub proof H
              (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed H 40) parsed) →
      (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
          (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
          (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
          (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
          (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
          AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
            ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
              (openings : Aeneas.Std.Slice Aeneas.Std.U8),
              AspisRefine.Join.FoldContext proof p geometry openings →
                AspisRefine.Join.FirstFoldEndpoint openings p g geometry i.data q
                  (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
        (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
            (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
            (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
            (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
            (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
            AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
              ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                AspisRefine.Join.FoldContext proof p geometry openings →
                  AspisRefine.Join.SecondFoldEndpointOC parsed openings p.queries p.rho p.alpha g geometry
                    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE i.data q
                    (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
          (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
              (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
              (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
              (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
              (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
              AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                AspisRefine.Join.WeightsEndpoint p i.data) →
            (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
                (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
                (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                  ∀ (geometry : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry)
                    (openings : Aeneas.Std.Slice Aeneas.Std.U8),
                    AspisRefine.Join.FoldContext proof p geometry openings →
                      ∀ (v : AspisX1.aspis_r1_cost_probe.verifier.View),
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view proof =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v) →
                          ∀ (certificate : Aeneas.Std.Slice Aeneas.Std.U8),
                            AspisRefine.Join.CertificateSlice proof certificate →
                              ∀ (claim rhs : AspisRefine.Join.E),
                                AspisRefine.Join.FinalSumcheckEndpoint H p v.final_message certificate claim rhs
                                  geometry
                                  (AspisR1.OraclePortStoredDecisionDraftC4.typedRows parsed q
                                    (AspisRefine.Messages.transcript D X mpub (AspisRefine.codecModelBytes proof) parsed
                                      H 40))
                                  i.data q (AspisR1.SelectedChallengeMap.rhoOf i.rho)) →
              (∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
                  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
                  (mpub : AspisRefine.Semantic.ModelPublic) (parsed : AspisR1.OraclePortCompactDraft.Parsed)
                  (p : AspisX1.aspis_r1_cost_probe.verifier.Prepared) (g : AspisRefine.Join.G) (q : Fin 22 → Fin 262144)
                  (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
                  AspisRefine.Join.Context D X pub proof H mpub parsed p g q i →
                    AspisRefine.Join.MerkleEndpoint pub proof H p parsed q) →
                AspisContracts.CoreArraySliceOps.sliceArrayNe →
                  ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
                    (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                        (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
                      ∀
                        (ctx :
                          (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
                            AspisRefine.Stage2.EntryContext)
                        (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                        (AspisV8R19.OracleResampling.mean fun H =>
                              AspisRefine.Transport.rustFailureMass AspisRefine.Stage2.RustAccepts
                                (ctx
                                  (AspisRefine.Extension.extendWith
                                    (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                                D P
                                (AspisRefine.Extension.extendWith
                                  (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g)) +
                            AspisR1.QueryScanModelFailure.failureProbability (2 ^ 18) ≤
                          AspisR1.BinCombinedMerkleCollision.kappa (Q + 1111) +
                                (↑Q * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
                              1 / 2 ^ 126 +
                            1 / 2 ^ 454
```

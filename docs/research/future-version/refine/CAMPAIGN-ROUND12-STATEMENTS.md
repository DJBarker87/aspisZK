# Round 12 full statements and axioms audit

Exact stdout from `CAMPAIGN-r12-audit-1`, exit 0 in X20.
The model prefix/row results and local emitted public-initializer result are
partial. The campaign statement at the end is MODEL ONLY.

```lean
AspisCampaign.SemanticCode.model_run_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle),
  Eq.{1}
    (AspisCampaign.SourceObservations.modelRun D input
      (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1))
    (AspisCampaign.SourceObservations.modelRun D input H)
'AspisCampaign.SemanticCode.model_run_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_recorded_answer : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle) (q : AspisV8R19.DuplexFrames.Bytes),
  (∃ answer, Membership.mem.{0, 0} (AspisCampaign.SourceObservations.modelRun D input H).1 (Prod.mk.{0, 0} q answer)) →
    Eq.{1} (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1 q) (H q)
'AspisCampaign.SemanticCode.model_recorded_answer' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_public_head : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisCampaign.SemanticCode.SourcePublic) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle),
      ∃ tail,
        Eq.{1} (AspisCampaign.SourceObservations.modelRun D input H).1
          (List.cons.{0}
            (Prod.mk.{0, 0}
              (AspisR1.RawTranscriptFrameBytes.publicInit input.statement.pubBytes
                (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof)))
              (H
                (AspisR1.RawTranscriptFrameBytes.publicInit input.statement.pubBytes
                  (AspisRefine.Messages.rootState (AspisRefine.codecModelBytes proof)))))
            tail)
'AspisCampaign.SemanticCode.model_public_head' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.public_transcript_model_replay : AspisContracts.CoreArraySliceOps.sliceArrayNe →
  ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (pub : AspisCampaign.SemanticCode.SourcePublic)
    (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (scratch : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
    (source : Prod.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.View AspisX1.aspis_r1_cost_probe.r1_wire.Prefix),
    AspisRefine.Stage2.InputImage pub proof input →
      AspisRefine.Parser.packedAllocatedParsePath proof scratch source →
        ∀ (H : AspisRefine.Oracle),
          Eq.{1} (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript (AspisRefine.dig H) pub () source.2.c1_root)
            (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript
              (AspisRefine.dig
                (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1))
              pub () source.2.c1_root)
'AspisCampaign.SemanticCode.public_transcript_model_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
@AspisCampaign.SemanticCode.bind_prefix_replay : ∀ {α β : Type}
  (p : AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State α)
  (next : α → AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State β)
  (H : AspisRefine.Oracle),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval
      (AspisCampaign.SemanticCode.replayOracle
        (AspisV8R19.MemoizedProgramLaw.eval H (AspisV8R19.OracleProgramOps.bind p next)).1)
      p)
    (AspisV8R19.MemoizedProgramLaw.eval H p)
'AspisCampaign.SemanticCode.bind_prefix_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_rows_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval
      (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
      (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
        { statement := input.statement, rounds := List.nil.{0} }))
    (AspisV8R19.MemoizedProgramLaw.eval H
      (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
        { statement := input.statement, rounds := List.nil.{0} }))
'AspisCampaign.SemanticCode.model_rows_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_transcript_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle) (n : ℕ),
  LE.le.{0} n 40 →
    Eq.{1}
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored
        (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
        input.statement input.proof n)
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n)
'AspisCampaign.SemanticCode.model_transcript_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_row_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle) (n : ℕ),
  LT.lt.{0} n 40 →
    Eq.{1}
      (AspisV8R19.MemoizedProgramLaw.eval
          (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
          (AspisR33.chainR33 (AspisR33.pr D) input.stored
              (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
              input.statement input.proof n).toProgram).2
      (AspisV8R19.MemoizedProgramLaw.eval H
          (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram).2
'AspisCampaign.SemanticCode.model_row_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.transcript_erasure_off33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (pf pf' : AspisR1.LiteralByteProtocol.Proof),
  (∀ (j : ℕ), Ne.{1} j 33 → Eq.{1} (AspisR1.LiteralTranscript.erase (pf j)) (AspisR1.LiteralTranscript.erase (pf' j))) →
    ∀ (H : AspisRefine.Oracle) (n : ℕ),
      Eq.{1}
        (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf n))
        (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf' n))
'AspisCampaign.SemanticCode.transcript_erasure_off33' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.input_image_transcript : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (mpub : AspisRefine.Semantic.ModelPublic)
  (parsed : AspisR1.OraclePortCompactDraft.Parsed),
  Eq.{1} input.stored (AspisRefine.codecModelBytes proof) →
    Eq.{1} input.statement mpub →
      (∀ (j : ℕ),
          Ne.{1} j 33 →
            Eq.{1} (AspisR1.LiteralTranscript.erase (input.proof j))
              (AspisR1.LiteralTranscript.erase
                (AspisRefine.Messages.baseMsgs (AspisRefine.codecModelBytes proof) parsed j))) →
        ∀ (H : AspisRefine.Oracle) (n : ℕ),
          Eq.{1}
            (AspisR1.LiteralTranscript.erasePrefix
              (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof n))
            (AspisRefine.Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub
              (AspisRefine.codecModelBytes proof) parsed H n)
'AspisCampaign.SemanticCode.input_image_transcript' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_causal_state_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (input : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisRefine.Stage2.InputImage pub proof input →
    ∀ (H : AspisRefine.Oracle) (n : ℕ),
      LE.le.{0} n 31 →
        ∃ mpub parsed,
          Eq.{1} (AspisRefine.Semantic.absPublic pub) (Aeneas.Std.Result.ok.{0} (Option.some.{0} mpub)) ∧
            Eq.{1} (AspisOneTx.parseSummed (AspisRefine.codecModelBytes proof)) (Option.some.{0} parsed) ∧
              Eq.{1}
                (AspisRefine.Messages.causalState
                  (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1) mpub
                  (AspisRefine.codecModelBytes proof) parsed n)
                (AspisRefine.Messages.causalState H mpub (AspisRefine.codecModelBytes proof) parsed n)
'AspisCampaign.SemanticCode.model_causal_state_replay' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisCampaign.SemanticCode.model_chain_log_covered : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle) (n : ℕ),
  LT.lt.{0} n 40 →
    ∀ (pair : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
      Membership.mem.{0, 0}
          (AspisV8R19.MemoizedProgramLaw.eval H
              (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram).1
          pair →
        Membership.mem.{0, 0} (AspisCampaign.SourceObservations.modelRun D input H).1 pair
'AspisCampaign.SemanticCode.model_chain_log_covered' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SemanticCode.model_chain_log_replay : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : AspisRefine.Oracle) (n : ℕ),
  LT.lt.{0} n 40 →
    Eq.{1}
      (AspisV8R19.MemoizedProgramLaw.eval
        (AspisCampaign.SemanticCode.replayOracle (AspisCampaign.SourceObservations.modelRun D input H).1)
        (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram)
      (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR33.chainR33 (AspisR33.pr D) input.stored H input.statement input.proof n).toProgram)
'AspisCampaign.SemanticCode.model_chain_log_replay' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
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
```

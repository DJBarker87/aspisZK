import AspisCampaignModelPrefixes

/-! The fixed InputImage carrier supplies the causal semantic states on every
oracle outcome. No native semantic/Prepared success is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open AspisRefine AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Erased prefix congruence, including the internally computed row 33. -/
theorem transcript_erasure_off33 (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public)
    (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (pf j) = LiteralTranscript.erase (pf' j))
    (H : Oracle) (n : Nat) :
    LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf n) =
    LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf' n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored pf n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf n)) =
        LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored pf' n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub pf' n)) := by
      by_cases h : n = 33
      · change LiteralTranscript.erase (if n = 33 then AspisR33.derived33 stored _ else pf n) =
          LiteralTranscript.erase (if n = 33 then AspisR33.derived33 stored _ else pf' n)
        rw [if_pos h,if_pos h]
        change LiteralTranscript.erase (AspisR33.derived33 stored _) =
          LiteralTranscript.erase (AspisR33.derived33 stored _)
        simp only [AspisR33.derived33, AspisR33.read33, ih]
      · rw [AspisR33.message_off33 D X stored pf n _ h,
          AspisR33.message_off33 D X stored pf' n _ h]
        exact same n h
    simp only [AspisR33.transcriptR33, LiteralTranscript.erasePrefix_ext]
    rw [ih, hm]
    congr 1
    change (eval H (LiteralByteSampler.samp n _ _).toProgram).2 =
      (eval H (LiteralByteSampler.samp n _ _).toProgram).2
    unfold LiteralByteSampler.samp LiteralTranscript.samp
    rw [ih,hm]

/-- The actual model carrier's erased causal prefix is the byte parser's
prefix, on both accepted and rejected model runs. -/
theorem input_image_transcript (D : LiteralByteProtocol.Decoder)
    (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
    (input : OraclePortStoredExperimentC4.Input)
    (mpub : Semantic.ModelPublic) (parsed : OraclePortCompactDraft.Parsed)
    (stored : input.stored = codecModelBytes proof)
    (statement : input.statement = mpub)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (input.proof j) =
      LiteralTranscript.erase (Messages.baseMsgs (codecModelBytes proof) parsed j))
    (H : Oracle) (n : Nat) :
    LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D)
      input.stored H input.statement input.proof n) =
      Messages.transcript D (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H n := by
  rw [stored,statement]
  apply transcript_erasure_off33
  intro j hj
  rw [Messages.msgsOf_off33 D (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H j hj]
  exact same j hj

/-- Same-model-log replay preserves all causal states through row 30,
including the state produced by the mandatory row-26 reseed. -/
theorem model_causal_state_replay (D : LiteralByteProtocol.Decoder)
    (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle)
    (n : Nat) (hn : n ≤ 31) :
    ∃ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      Messages.causalState (replayOracle (SourceObservations.modelRun D input H).1)
        mpub (codecModelBytes proof) parsed n =
      Messages.causalState H mpub (codecModelBytes proof) parsed n := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  refine ⟨mpub,parsed,hpub,hparse,?_⟩
  have hprefix := congrArg LiteralTranscript.erasePrefix
    (model_transcript_replay D input H n (by omega))
  rw [input_image_transcript D pub proof input mpub parsed stored statement same,
    input_image_transcript D pub proof input mpub parsed stored statement same] at hprefix
  have hs := congrArg (UnifiedSampler.stateOf SelectedTranscriptParams.params) hprefix
  rw [Messages.transcript_causal_state D (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed _
      (Messages.parsed_row_bounds _ _ hparse) n hn,
    Messages.transcript_causal_state D (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed _
      (Messages.parsed_row_bounds _ _ hparse) n hn] at hs
  exact hs

set_option pp.fullNames true
set_option pp.universes true
#check @transcript_erasure_off33
#print axioms transcript_erasure_off33
#check @input_image_transcript
#print axioms input_image_transcript
#check @model_causal_state_replay
#print axioms model_causal_state_replay
end AspisCampaign.SemanticCode
end

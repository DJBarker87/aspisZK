import AspisRR98PrefixChain

/-! The parser is connected to the same accepted compact proof using the
existing targets40 receipts; no parser-agreement source clause is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77
attribute [local irreducible] buildState
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft

/-- Exact phase-to-source-frame equation: row 0/public initialization, row 2,
and row 30, respectively. -/
theorem canonical_root_frame (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (c : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message)
    (initial : (AspisR33.Run.input P H).proof 0 = .initial c word)
    (payload : ∀ r, 0 < r → r ≤ 31 →
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r))
    (kind : Fin 3) :
    buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (rootPhase kind.val) =
      AspisR33.Run.frames40 D P H kind := by
  fin_cases kind
  · rw [AspisR33.Run.frames40]
    change _ = RawCutWordsFromView.frameFromView D (OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H)) 0
    rw [AspisR33.Run.frame_eq40 D P H 0 (by omega),
      OraclePortFrameShapesC6.initial D H _ _ c (by rw [initial]; rfl)]
    rfl
  · change buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 5 = _
    rw [buildAddress]
    rw [(semantic_input _ c _ _ 2 (by omega) (by omega)).1]
    rw [AspisR33.Run.frames40]
    change _ = RawCutWordsFromView.frameFromView D (OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H)) 2
    rw [AspisR33.Run.frame_eq40 D P H 2 (by omega),
      OraclePortFrameShapesC6.ordinary D H _ _ 2 (by omega) (by omega) (by omega)
        (b 2) (payload 2 (by omega) (by omega)),OraclePortFrameShapesC6.absorb_bytes]
    have state := actual_before D H (AspisR33.Run.input P H).statement (AspisR33.Run.input P H).proof c word b initial payload 2 (by omega) (by omega)
    change RawTranscriptFrameBytes.absorb _ 2 (b 2).val = RawTranscriptFrameBytes.absorb _ 2 (b 2).val
    exact congrArg (fun s => RawTranscriptFrameBytes.absorb s 2 (b 2).val) state.symm
  · change buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 62 = _
    rw [buildAddress]
    rw [(opening_input _ c _ _ 30 (by omega) (by omega)).1]
    rw [AspisR33.Run.frames40]
    change _ = RawCutWordsFromView.frameFromView D (OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H)) 30
    rw [AspisR33.Run.frame_eq40 D P H 30 (by omega),
      OraclePortFrameShapesC6.ordinary D H _ _ 30 (by omega) (by omega) (by omega)
        (b 30) (payload 30 (by omega) (by omega)),OraclePortFrameShapesC6.absorb_bytes]
    have state := actual_before D H (AspisR33.Run.input P H).statement (AspisR33.Run.input P H).proof c word b initial payload 30 (by omega) (by omega)
    change RawTranscriptFrameBytes.absorb _ 30 (b 30).val = RawTranscriptFrameBytes.absorb _ 30 (b 30).val
    exact congrArg (fun s => RawTranscriptFrameBytes.absorb s 30 (b 30).val) state.symm

theorem accepted_root_parser (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (c : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message)
    (initial : (AspisR33.Run.input P H).proof 0 = .initial c word)
    (payload : ∀ r, 0 < r → r ≤ 31 →
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r))
    (kind : Fin 3) :
    inputRoot (buildAddress H (AspisR33.Run.input P H).statement c
      (fun r => (b r).val) (rootPhase kind.val)) = some (committedRoot p kind.val,kind.val) := by
  have target := AspisR33.Run.targets40 D P H accepted p q parsed query kind
  rw [← canonical_root_frame D P H c word b initial payload kind] at target
  fin_cases kind
  · change BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress _ c) = some (committedRoot p 0) at target
    have actual : BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress (AspisR33.Run.input P H).statement c) = some c := by
      simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
        BinRawByteCollisionTargets.pred_tail,BinRawByteCollisionTargets.trailing_frame]
    have same := Option.some.inj (actual.symm.trans target)
    simpa only [rootPhase,ite_true,buildAddress,same] using initial_root (AspisR33.Run.input P H).statement c
  · change BinRawByteCollisionTargets.pred 2
      (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 5) = _ at target
    rw [buildAddress] at target
    rw [(semantic_input _ c _ _ 2 (by omega) (by omega)).1] at target
    change inputRoot (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 5) = _
    rw [buildAddress]
    rw [(semantic_input _ c _ _ 2 (by omega) (by omega)).1]
    exact row_target _ _ _ 0 target
  · change BinRawByteCollisionTargets.pred 3
      (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 62) = _ at target
    rw [buildAddress] at target
    rw [(opening_input _ c _ _ 30 (by omega) (by omega)).1] at target
    change inputRoot (buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) 62) = _
    rw [buildAddress]
    rw [(opening_input _ c _ _ 30 (by omega) (by omega)).1]
    exact row_target _ _ _ 1 target

#print axioms canonical_root_frame
#print axioms accepted_root_parser
end AspisRR.Round98
end

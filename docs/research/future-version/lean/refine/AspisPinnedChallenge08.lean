import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState07
import AspisPinnedTranscriptFrame08
import AspisPinnedRecordedAnswers
import AspisHonestCausalTranscript
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft
open PinnedCertificates
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem challenge08_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 8 (pinnedTranscript D E H 8) (pinnedInput.proof 8)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 8 reply0026),reply0027) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 8))) 8 row08Carrier.val) = reply0025 := by
    rw [transcript_state08_of_recorded D E H h,frame08Address]
    exact recorded_answer0025 H h
  apply payload_value H 8 _ _ row08Carrier (by omega) (by omega) (by omega)
    row08Erased reply0025 reply0026 reply0027 ha
  · change H request0026 = reply0026
    exact recorded_answer0026 H h
  · change H request0027 = reply0027
    exact recorded_answer0027 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary08_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 8 =
      some (SelectedChallengeMap.sigma 8 reply0026) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 8 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 8 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 8 (pinnedTranscript D E H 8) (pinnedInput.proof 8)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge08_of_recorded D E H h]
#print axioms challenge08_of_recorded
#print axioms ordinary08_of_recorded
end AspisRefine.Pinned

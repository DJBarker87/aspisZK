import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState27
import AspisPinnedTranscriptFrame28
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
theorem challenge28_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 28 (pinnedTranscript D E H 28) (pinnedInput.proof 28)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 28 reply0087),reply0088) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 28))) 28 row28Carrier.val) = reply0086 := by
    rw [transcript_state28_of_recorded D E H h,frame28Address]
    exact recorded_answer0086 H h
  apply payload_value H 28 _ _ row28Carrier (by omega) (by omega) (by omega)
    row28Erased reply0086 reply0087 reply0088 ha
  · change H request0087 = reply0087
    exact recorded_answer0087 H h
  · change H request0088 = reply0088
    exact recorded_answer0088 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary28_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 28 =
      some (SelectedChallengeMap.sigma 28 reply0087) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 28 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 28 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 28 (pinnedTranscript D E H 28) (pinnedInput.proof 28)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge28_of_recorded D E H h]
#print axioms challenge28_of_recorded
#print axioms ordinary28_of_recorded
end AspisRefine.Pinned

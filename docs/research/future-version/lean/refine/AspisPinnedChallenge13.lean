import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState12
import AspisPinnedTranscriptFrame13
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
theorem challenge13_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 13 (pinnedTranscript D E H 13) (pinnedInput.proof 13)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 13 reply0041),reply0042) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 13))) 13 row13Carrier.val) = reply0040 := by
    rw [transcript_state13_of_recorded D E H h,frame13Address]
    exact recorded_answer0040 H h
  apply payload_value H 13 _ _ row13Carrier (by omega) (by omega) (by omega)
    row13Erased reply0040 reply0041 reply0042 ha
  · change H request0041 = reply0041
    exact recorded_answer0041 H h
  · change H request0042 = reply0042
    exact recorded_answer0042 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary13_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 13 =
      some (SelectedChallengeMap.sigma 13 reply0041) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 13 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 13 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 13 (pinnedTranscript D E H 13) (pinnedInput.proof 13)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge13_of_recorded D E H h]
#print axioms challenge13_of_recorded
#print axioms ordinary13_of_recorded
end AspisRefine.Pinned

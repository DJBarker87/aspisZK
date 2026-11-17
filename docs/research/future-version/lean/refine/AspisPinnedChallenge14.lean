import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState13
import AspisPinnedTranscriptFrame14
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
theorem challenge14_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 14 (pinnedTranscript D E H 14) (pinnedInput.proof 14)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 14 reply0044),reply0045) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 14))) 14 row14Carrier.val) = reply0043 := by
    rw [transcript_state14_of_recorded D E H h,frame14Address]
    exact recorded_answer0043 H h
  apply payload_value H 14 _ _ row14Carrier (by omega) (by omega) (by omega)
    row14Erased reply0043 reply0044 reply0045 ha
  · change H request0044 = reply0044
    exact recorded_answer0044 H h
  · change H request0045 = reply0045
    exact recorded_answer0045 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary14_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 14 =
      some (SelectedChallengeMap.sigma 14 reply0044) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 14 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 14 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 14 (pinnedTranscript D E H 14) (pinnedInput.proof 14)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge14_of_recorded D E H h]
#print axioms challenge14_of_recorded
#print axioms ordinary14_of_recorded
end AspisRefine.Pinned

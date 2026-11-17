import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState08
import AspisPinnedTranscriptFrame09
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
theorem challenge09_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 9 (pinnedTranscript D E H 9) (pinnedInput.proof 9)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 9 reply0029),reply0030) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 9))) 9 row09Carrier.val) = reply0028 := by
    rw [transcript_state09_of_recorded D E H h,frame09Address]
    exact recorded_answer0028 H h
  apply payload_value H 9 _ _ row09Carrier (by omega) (by omega) (by omega)
    row09Erased reply0028 reply0029 reply0030 ha
  · change H request0029 = reply0029
    exact recorded_answer0029 H h
  · change H request0030 = reply0030
    exact recorded_answer0030 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary09_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 9 =
      some (SelectedChallengeMap.sigma 9 reply0029) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 9 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 9 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 9 (pinnedTranscript D E H 9) (pinnedInput.proof 9)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge09_of_recorded D E H h]
#print axioms challenge09_of_recorded
#print axioms ordinary09_of_recorded
end AspisRefine.Pinned

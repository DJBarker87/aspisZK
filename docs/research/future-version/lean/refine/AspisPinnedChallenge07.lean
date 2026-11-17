import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState06
import AspisPinnedTranscriptFrame07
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
theorem challenge07_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 7 (pinnedTranscript D E H 7) (pinnedInput.proof 7)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 7 reply0023),reply0024) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 7))) 7 row07Carrier.val) = reply0022 := by
    rw [transcript_state07_of_recorded D E H h,frame07Address]
    exact recorded_answer0022 H h
  apply payload_value H 7 _ _ row07Carrier (by omega) (by omega) (by omega)
    row07Erased reply0022 reply0023 reply0024 ha
  · change H request0023 = reply0023
    exact recorded_answer0023 H h
  · change H request0024 = reply0024
    exact recorded_answer0024 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary07_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 7 =
      some (SelectedChallengeMap.sigma 7 reply0023) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 7 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 7 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 7 (pinnedTranscript D E H 7) (pinnedInput.proof 7)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge07_of_recorded D E H h]
#print axioms challenge07_of_recorded
#print axioms ordinary07_of_recorded
end AspisRefine.Pinned

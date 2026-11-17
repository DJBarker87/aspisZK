import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState22
import AspisPinnedTranscriptFrame23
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
theorem challenge23_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 23 (pinnedTranscript D E H 23) (pinnedInput.proof 23)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 23 reply0071),reply0072) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 23))) 23 row23Carrier.val) = reply0070 := by
    rw [transcript_state23_of_recorded D E H h,frame23Address]
    exact recorded_answer0070 H h
  apply payload_value H 23 _ _ row23Carrier (by omega) (by omega) (by omega)
    row23Erased reply0070 reply0071 reply0072 ha
  · change H request0071 = reply0071
    exact recorded_answer0071 H h
  · change H request0072 = reply0072
    exact recorded_answer0072 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary23_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 23 =
      some (SelectedChallengeMap.sigma 23 reply0071) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 23 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 23 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 23 (pinnedTranscript D E H 23) (pinnedInput.proof 23)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge23_of_recorded D E H h]
#print axioms challenge23_of_recorded
#print axioms ordinary23_of_recorded
end AspisRefine.Pinned

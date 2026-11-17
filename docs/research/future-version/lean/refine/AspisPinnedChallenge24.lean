import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState23
import AspisPinnedTranscriptFrame24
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
theorem challenge24_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 24 (pinnedTranscript D E H 24) (pinnedInput.proof 24)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 24 reply0074),reply0075) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 24))) 24 row24Carrier.val) = reply0073 := by
    rw [transcript_state24_of_recorded D E H h,frame24Address]
    exact recorded_answer0073 H h
  apply payload_value H 24 _ _ row24Carrier (by omega) (by omega) (by omega)
    row24Erased reply0073 reply0074 reply0075 ha
  · change H request0074 = reply0074
    exact recorded_answer0074 H h
  · change H request0075 = reply0075
    exact recorded_answer0075 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary24_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 24 =
      some (SelectedChallengeMap.sigma 24 reply0074) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 24 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 24 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 24 (pinnedTranscript D E H 24) (pinnedInput.proof 24)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge24_of_recorded D E H h]
#print axioms challenge24_of_recorded
#print axioms ordinary24_of_recorded
end AspisRefine.Pinned

import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState19
import AspisPinnedTranscriptFrame20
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
theorem challenge20_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 20 (pinnedTranscript D E H 20) (pinnedInput.proof 20)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 20 reply0062),reply0063) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 20))) 20 row20Carrier.val) = reply0061 := by
    rw [transcript_state20_of_recorded D E H h,frame20Address]
    exact recorded_answer0061 H h
  apply payload_value H 20 _ _ row20Carrier (by omega) (by omega) (by omega)
    row20Erased reply0061 reply0062 reply0063 ha
  · change H request0062 = reply0062
    exact recorded_answer0062 H h
  · change H request0063 = reply0063
    exact recorded_answer0063 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary20_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 20 =
      some (SelectedChallengeMap.sigma 20 reply0062) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 20 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 20 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 20 (pinnedTranscript D E H 20) (pinnedInput.proof 20)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge20_of_recorded D E H h]
#print axioms challenge20_of_recorded
#print axioms ordinary20_of_recorded
end AspisRefine.Pinned

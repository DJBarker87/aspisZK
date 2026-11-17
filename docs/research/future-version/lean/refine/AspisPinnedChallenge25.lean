import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState24
import AspisPinnedTranscriptFrame25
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
theorem challenge25_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 25 (pinnedTranscript D E H 25) (pinnedInput.proof 25)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 25 reply0077),reply0078) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 25))) 25 row25Carrier.val) = reply0076 := by
    rw [transcript_state25_of_recorded D E H h,frame25Address]
    exact recorded_answer0076 H h
  apply payload_value H 25 _ _ row25Carrier (by omega) (by omega) (by omega)
    row25Erased reply0076 reply0077 reply0078 ha
  · change H request0077 = reply0077
    exact recorded_answer0077 H h
  · change H request0078 = reply0078
    exact recorded_answer0078 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary25_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 25 =
      some (SelectedChallengeMap.sigma 25 reply0077) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 25 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 25 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 25 (pinnedTranscript D E H 25) (pinnedInput.proof 25)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge25_of_recorded D E H h]
#print axioms challenge25_of_recorded
#print axioms ordinary25_of_recorded
end AspisRefine.Pinned

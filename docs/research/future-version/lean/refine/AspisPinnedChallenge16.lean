import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState15
import AspisPinnedTranscriptFrame16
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
theorem challenge16_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 16 (pinnedTranscript D E H 16) (pinnedInput.proof 16)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 16 reply0050),reply0051) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 16))) 16 row16Carrier.val) = reply0049 := by
    rw [transcript_state16_of_recorded D E H h,frame16Address]
    exact recorded_answer0049 H h
  apply payload_value H 16 _ _ row16Carrier (by omega) (by omega) (by omega)
    row16Erased reply0049 reply0050 reply0051 ha
  · change H request0050 = reply0050
    exact recorded_answer0050 H h
  · change H request0051 = reply0051
    exact recorded_answer0051 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary16_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 16 =
      some (SelectedChallengeMap.sigma 16 reply0050) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 16 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 16 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 16 (pinnedTranscript D E H 16) (pinnedInput.proof 16)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge16_of_recorded D E H h]
#print axioms challenge16_of_recorded
#print axioms ordinary16_of_recorded
end AspisRefine.Pinned

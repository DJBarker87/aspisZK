import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState09
import AspisPinnedTranscriptFrame10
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
theorem challenge10_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 10 (pinnedTranscript D E H 10) (pinnedInput.proof 10)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 10 reply0032),reply0033) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 10))) 10 row10Carrier.val) = reply0031 := by
    rw [transcript_state10_of_recorded D E H h,frame10Address]
    exact recorded_answer0031 H h
  apply payload_value H 10 _ _ row10Carrier (by omega) (by omega) (by omega)
    row10Erased reply0031 reply0032 reply0033 ha
  · change H request0032 = reply0032
    exact recorded_answer0032 H h
  · change H request0033 = reply0033
    exact recorded_answer0033 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary10_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 10 =
      some (SelectedChallengeMap.sigma 10 reply0032) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 10 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 10 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 10 (pinnedTranscript D E H 10) (pinnedInput.proof 10)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge10_of_recorded D E H h]
#print axioms challenge10_of_recorded
#print axioms ordinary10_of_recorded
end AspisRefine.Pinned

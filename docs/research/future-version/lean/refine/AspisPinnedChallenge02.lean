import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState01
import AspisPinnedTranscriptFrame02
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
theorem challenge02_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 2 (pinnedTranscript D E H 2) (pinnedInput.proof 2)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 2 reply0008),reply0009) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 2))) 2 row02Carrier.val) = reply0007 := by
    rw [transcript_state02_of_recorded D E H h,frame02Address]
    exact recorded_answer0007 H h
  apply payload_value H 2 _ _ row02Carrier (by omega) (by omega) (by omega)
    row02Erased reply0007 reply0008 reply0009 ha
  · change H request0008 = reply0008
    exact recorded_answer0008 H h
  · change H request0009 = reply0009
    exact recorded_answer0009 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary02_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 2 =
      some (SelectedChallengeMap.sigma 2 reply0008) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 2 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 2 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 2 (pinnedTranscript D E H 2) (pinnedInput.proof 2)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge02_of_recorded D E H h]
#print axioms challenge02_of_recorded
#print axioms ordinary02_of_recorded
end AspisRefine.Pinned

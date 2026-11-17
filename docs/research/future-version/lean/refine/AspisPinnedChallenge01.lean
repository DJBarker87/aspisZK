import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState00
import AspisPinnedTranscriptFrame01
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
theorem challenge01_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 1 (pinnedTranscript D E H 1) (pinnedInput.proof 1)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 1 reply0005),reply0006) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 1))) 1 row01Carrier.val) = reply0004 := by
    rw [transcript_state01_of_recorded D E H h,frame01Address]
    exact recorded_answer0004 H h
  apply payload_value H 1 _ _ row01Carrier (by omega) (by omega) (by omega)
    row01Erased reply0004 reply0005 reply0006 ha
  · change H request0005 = reply0005
    exact recorded_answer0005 H h
  · change H request0006 = reply0006
    exact recorded_answer0006 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary01_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 1 =
      some (SelectedChallengeMap.sigma 1 reply0005) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 1 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 1 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 1 (pinnedTranscript D E H 1) (pinnedInput.proof 1)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge01_of_recorded D E H h]
#print axioms challenge01_of_recorded
#print axioms ordinary01_of_recorded
end AspisRefine.Pinned

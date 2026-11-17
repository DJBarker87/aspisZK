import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState14
import AspisPinnedTranscriptFrame15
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
theorem challenge15_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 15 (pinnedTranscript D E H 15) (pinnedInput.proof 15)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 15 reply0047),reply0048) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 15))) 15 row15Carrier.val) = reply0046 := by
    rw [transcript_state15_of_recorded D E H h,frame15Address]
    exact recorded_answer0046 H h
  apply payload_value H 15 _ _ row15Carrier (by omega) (by omega) (by omega)
    row15Erased reply0046 reply0047 reply0048 ha
  · change H request0047 = reply0047
    exact recorded_answer0047 H h
  · change H request0048 = reply0048
    exact recorded_answer0048 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary15_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 15 =
      some (SelectedChallengeMap.sigma 15 reply0047) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 15 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 15 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 15 (pinnedTranscript D E H 15) (pinnedInput.proof 15)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge15_of_recorded D E H h]
#print axioms challenge15_of_recorded
#print axioms ordinary15_of_recorded
end AspisRefine.Pinned

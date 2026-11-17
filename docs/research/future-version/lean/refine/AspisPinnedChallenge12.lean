import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState11
import AspisPinnedTranscriptFrame12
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
theorem challenge12_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 12 (pinnedTranscript D E H 12) (pinnedInput.proof 12)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 12 reply0038),reply0039) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 12))) 12 row12Carrier.val) = reply0037 := by
    rw [transcript_state12_of_recorded D E H h,frame12Address]
    exact recorded_answer0037 H h
  apply payload_value H 12 _ _ row12Carrier (by omega) (by omega) (by omega)
    row12Erased reply0037 reply0038 reply0039 ha
  · change H request0038 = reply0038
    exact recorded_answer0038 H h
  · change H request0039 = reply0039
    exact recorded_answer0039 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary12_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 12 =
      some (SelectedChallengeMap.sigma 12 reply0038) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 12 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 12 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 12 (pinnedTranscript D E H 12) (pinnedInput.proof 12)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge12_of_recorded D E H h]
#print axioms challenge12_of_recorded
#print axioms ordinary12_of_recorded
end AspisRefine.Pinned

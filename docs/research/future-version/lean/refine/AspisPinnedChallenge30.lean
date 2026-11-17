import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState29
import AspisPinnedTranscriptFrame30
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
theorem challenge30_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 30 (pinnedTranscript D E H 30) (pinnedInput.proof 30)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 30 reply0093),reply0094) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 30))) 30 row30Carrier.val) = reply0092 := by
    rw [transcript_state30_of_recorded D E H h,frame30Address]
    exact recorded_answer0092 H h
  apply payload_value H 30 _ _ row30Carrier (by omega) (by omega) (by omega)
    row30Erased reply0092 reply0093 reply0094 ha
  · change H request0093 = reply0093
    exact recorded_answer0093 H h
  · change H request0094 = reply0094
    exact recorded_answer0094 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary30_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 30 =
      some (SelectedChallengeMap.sigma 30 reply0093) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 30 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 30 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 30 (pinnedTranscript D E H 30) (pinnedInput.proof 30)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge30_of_recorded D E H h]
#print axioms challenge30_of_recorded
#print axioms ordinary30_of_recorded
end AspisRefine.Pinned

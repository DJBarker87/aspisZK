import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState05
import AspisPinnedTranscriptFrame06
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
theorem challenge06_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 6 (pinnedTranscript D E H 6) (pinnedInput.proof 6)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 6 reply0020),reply0021) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 6))) 6 row06Carrier.val) = reply0019 := by
    rw [transcript_state06_of_recorded D E H h,frame06Address]
    exact recorded_answer0019 H h
  apply payload_value H 6 _ _ row06Carrier (by omega) (by omega) (by omega)
    row06Erased reply0019 reply0020 reply0021 ha
  · change H request0020 = reply0020
    exact recorded_answer0020 H h
  · change H request0021 = reply0021
    exact recorded_answer0021 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary06_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 6 =
      some (SelectedChallengeMap.sigma 6 reply0020) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 6 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 6 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 6 (pinnedTranscript D E H 6) (pinnedInput.proof 6)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge06_of_recorded D E H h]
#print axioms challenge06_of_recorded
#print axioms ordinary06_of_recorded
end AspisRefine.Pinned

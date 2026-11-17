import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState18
import AspisPinnedTranscriptFrame19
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
theorem challenge19_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 19 (pinnedTranscript D E H 19) (pinnedInput.proof 19)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 19 reply0059),reply0060) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 19))) 19 row19Carrier.val) = reply0058 := by
    rw [transcript_state19_of_recorded D E H h,frame19Address]
    exact recorded_answer0058 H h
  apply payload_value H 19 _ _ row19Carrier (by omega) (by omega) (by omega)
    row19Erased reply0058 reply0059 reply0060 ha
  · change H request0059 = reply0059
    exact recorded_answer0059 H h
  · change H request0060 = reply0060
    exact recorded_answer0060 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary19_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 19 =
      some (SelectedChallengeMap.sigma 19 reply0059) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 19 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 19 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 19 (pinnedTranscript D E H 19) (pinnedInput.proof 19)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge19_of_recorded D E H h]
#print axioms challenge19_of_recorded
#print axioms ordinary19_of_recorded
end AspisRefine.Pinned

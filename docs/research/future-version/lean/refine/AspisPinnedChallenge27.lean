import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState26
import AspisPinnedTranscriptFrame27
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
theorem challenge27_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 27 (pinnedTranscript D E H 27) (pinnedInput.proof 27)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 27 reply0084),reply0085) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 27))) 27 row27Carrier.val) = reply0083 := by
    rw [transcript_state27_of_recorded D E H h,frame27Address]
    exact recorded_answer0083 H h
  apply payload_value H 27 _ _ row27Carrier (by omega) (by omega) (by omega)
    row27Erased reply0083 reply0084 reply0085 ha
  · change H request0084 = reply0084
    exact recorded_answer0084 H h
  · change H request0085 = reply0085
    exact recorded_answer0085 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary27_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 27 =
      some (SelectedChallengeMap.sigma 27 reply0084) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 27 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 27 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 27 (pinnedTranscript D E H 27) (pinnedInput.proof 27)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge27_of_recorded D E H h]
#print axioms challenge27_of_recorded
#print axioms ordinary27_of_recorded
end AspisRefine.Pinned

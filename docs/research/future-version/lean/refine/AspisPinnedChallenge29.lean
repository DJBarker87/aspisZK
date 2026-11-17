import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState28
import AspisPinnedTranscriptFrame29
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
theorem challenge29_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 29 (pinnedTranscript D E H 29) (pinnedInput.proof 29)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 29 reply0090),reply0091) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 29))) 29 row29Carrier.val) = reply0089 := by
    rw [transcript_state29_of_recorded D E H h,frame29Address]
    exact recorded_answer0089 H h
  apply payload_value H 29 _ _ row29Carrier (by omega) (by omega) (by omega)
    row29Erased reply0089 reply0090 reply0091 ha
  · change H request0090 = reply0090
    exact recorded_answer0090 H h
  · change H request0091 = reply0091
    exact recorded_answer0091 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary29_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 29 =
      some (SelectedChallengeMap.sigma 29 reply0090) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 29 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 29 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 29 (pinnedTranscript D E H 29) (pinnedInput.proof 29)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge29_of_recorded D E H h]
#print axioms challenge29_of_recorded
#print axioms ordinary29_of_recorded
end AspisRefine.Pinned

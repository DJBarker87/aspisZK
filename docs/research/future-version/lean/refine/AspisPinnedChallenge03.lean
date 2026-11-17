import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState02
import AspisPinnedTranscriptFrame03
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
theorem challenge03_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 3 (pinnedTranscript D E H 3) (pinnedInput.proof 3)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 3 reply0011),reply0012) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 3))) 3 row03Carrier.val) = reply0010 := by
    rw [transcript_state03_of_recorded D E H h,frame03Address]
    exact recorded_answer0010 H h
  apply payload_value H 3 _ _ row03Carrier (by omega) (by omega) (by omega)
    row03Erased reply0010 reply0011 reply0012 ha
  · change H request0011 = reply0011
    exact recorded_answer0011 H h
  · change H request0012 = reply0012
    exact recorded_answer0012 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary03_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 3 =
      some (SelectedChallengeMap.sigma 3 reply0011) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 3 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 3 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 3 (pinnedTranscript D E H 3) (pinnedInput.proof 3)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge03_of_recorded D E H h]
#print axioms challenge03_of_recorded
#print axioms ordinary03_of_recorded
end AspisRefine.Pinned

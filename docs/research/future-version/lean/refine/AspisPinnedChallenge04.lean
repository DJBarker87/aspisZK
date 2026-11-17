import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState03
import AspisPinnedTranscriptFrame04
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
theorem challenge04_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 4 (pinnedTranscript D E H 4) (pinnedInput.proof 4)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 4 reply0014),reply0015) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 4))) 4 row04Carrier.val) = reply0013 := by
    rw [transcript_state04_of_recorded D E H h,frame04Address]
    exact recorded_answer0013 H h
  apply payload_value H 4 _ _ row04Carrier (by omega) (by omega) (by omega)
    row04Erased reply0013 reply0014 reply0015 ha
  · change H request0014 = reply0014
    exact recorded_answer0014 H h
  · change H request0015 = reply0015
    exact recorded_answer0015 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary04_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 4 =
      some (SelectedChallengeMap.sigma 4 reply0014) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 4 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 4 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 4 (pinnedTranscript D E H 4) (pinnedInput.proof 4)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge04_of_recorded D E H h]
#print axioms challenge04_of_recorded
#print axioms ordinary04_of_recorded
end AspisRefine.Pinned

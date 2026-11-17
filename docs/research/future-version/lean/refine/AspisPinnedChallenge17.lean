import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState16
import AspisPinnedTranscriptFrame17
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
theorem challenge17_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 17 (pinnedTranscript D E H 17) (pinnedInput.proof 17)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 17 reply0053),reply0054) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 17))) 17 row17Carrier.val) = reply0052 := by
    rw [transcript_state17_of_recorded D E H h,frame17Address]
    exact recorded_answer0052 H h
  apply payload_value H 17 _ _ row17Carrier (by omega) (by omega) (by omega)
    row17Erased reply0052 reply0053 reply0054 ha
  · change H request0053 = reply0053
    exact recorded_answer0053 H h
  · change H request0054 = reply0054
    exact recorded_answer0054 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary17_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 17 =
      some (SelectedChallengeMap.sigma 17 reply0053) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 17 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 17 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 17 (pinnedTranscript D E H 17) (pinnedInput.proof 17)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge17_of_recorded D E H h]
#print axioms challenge17_of_recorded
#print axioms ordinary17_of_recorded
end AspisRefine.Pinned

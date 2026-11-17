import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState20
import AspisPinnedTranscriptFrame21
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
theorem challenge21_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 21 (pinnedTranscript D E H 21) (pinnedInput.proof 21)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 21 reply0065),reply0066) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 21))) 21 row21Carrier.val) = reply0064 := by
    rw [transcript_state21_of_recorded D E H h,frame21Address]
    exact recorded_answer0064 H h
  apply payload_value H 21 _ _ row21Carrier (by omega) (by omega) (by omega)
    row21Erased reply0064 reply0065 reply0066 ha
  · change H request0065 = reply0065
    exact recorded_answer0065 H h
  · change H request0066 = reply0066
    exact recorded_answer0066 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary21_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 21 =
      some (SelectedChallengeMap.sigma 21 reply0065) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 21 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 21 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 21 (pinnedTranscript D E H 21) (pinnedInput.proof 21)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge21_of_recorded D E H h]
#print axioms challenge21_of_recorded
#print axioms ordinary21_of_recorded
end AspisRefine.Pinned

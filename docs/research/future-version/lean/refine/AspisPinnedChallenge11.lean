import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState10
import AspisPinnedTranscriptFrame11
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
theorem challenge11_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 11 (pinnedTranscript D E H 11) (pinnedInput.proof 11)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 11 reply0035),reply0036) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 11))) 11 row11Carrier.val) = reply0034 := by
    rw [transcript_state11_of_recorded D E H h,frame11Address]
    exact recorded_answer0034 H h
  apply payload_value H 11 _ _ row11Carrier (by omega) (by omega) (by omega)
    row11Erased reply0034 reply0035 reply0036 ha
  · change H request0035 = reply0035
    exact recorded_answer0035 H h
  · change H request0036 = reply0036
    exact recorded_answer0036 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary11_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 11 =
      some (SelectedChallengeMap.sigma 11 reply0035) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 11 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 11 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 11 (pinnedTranscript D E H 11) (pinnedInput.proof 11)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge11_of_recorded D E H h]
#print axioms challenge11_of_recorded
#print axioms ordinary11_of_recorded
end AspisRefine.Pinned

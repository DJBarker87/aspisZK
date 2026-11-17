import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState17
import AspisPinnedTranscriptFrame18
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
theorem challenge18_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 18 (pinnedTranscript D E H 18) (pinnedInput.proof 18)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 18 reply0056),reply0057) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 18))) 18 row18Carrier.val) = reply0055 := by
    rw [transcript_state18_of_recorded D E H h,frame18Address]
    exact recorded_answer0055 H h
  apply payload_value H 18 _ _ row18Carrier (by omega) (by omega) (by omega)
    row18Erased reply0055 reply0056 reply0057 ha
  · change H request0056 = reply0056
    exact recorded_answer0056 H h
  · change H request0057 = reply0057
    exact recorded_answer0057 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary18_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 18 =
      some (SelectedChallengeMap.sigma 18 reply0056) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 18 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 18 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 18 (pinnedTranscript D E H 18) (pinnedInput.proof 18)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge18_of_recorded D E H h]
#print axioms challenge18_of_recorded
#print axioms ordinary18_of_recorded
end AspisRefine.Pinned

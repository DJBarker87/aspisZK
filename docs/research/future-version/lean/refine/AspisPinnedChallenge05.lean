import AspisPinnedChallengeCertificates
import AspisPinnedTranscriptState04
import AspisPinnedTranscriptFrame05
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
theorem challenge05_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 5 (pinnedTranscript D E H 5) (pinnedInput.proof 5)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 5 reply0017),reply0018) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 5))) 5 row05Carrier.val) = reply0016 := by
    rw [transcript_state05_of_recorded D E H h,frame05Address]
    exact recorded_answer0016 H h
  apply payload_value H 5 _ _ row05Carrier (by omega) (by omega) (by omega)
    row05Erased reply0016 reply0017 reply0018 ha
  · change H request0017 = reply0017
    exact recorded_answer0017 H h
  · change H request0018 = reply0018
    exact recorded_answer0018 H h

/-- The reader observes this challenge in the actual forty-row transcript. -/
theorem ordinary05_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 5 =
      some (SelectedChallengeMap.sigma 5 reply0017) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 5 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 5 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 5 (pinnedTranscript D E H 5) (pinnedInput.proof 5)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge05_of_recorded D E H h]
#print axioms challenge05_of_recorded
#print axioms ordinary05_of_recorded
end AspisRefine.Pinned

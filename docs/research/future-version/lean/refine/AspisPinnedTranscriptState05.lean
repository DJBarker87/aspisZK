import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState04
import AspisPinnedTranscriptFrame05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state06_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 6)) = reply0018 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 5 (pinnedTranscript D E H 5)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 5 (pinnedTranscript D E H 5))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 5 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 5))) 5 row05Carrier.val) = reply0016 := by
    rw [transcript_state05_of_recorded D E H h, frame05Address]
    exact recorded_answer0016 H h
  apply payload_state H 5 _ _ row05Carrier (by omega) (by omega) (by omega) row05Erased reply0016 reply0018 ha
  change H request0018 = reply0018
  exact recorded_answer0018 H h
#print axioms transcript_state06_of_recorded
end AspisRefine.Pinned

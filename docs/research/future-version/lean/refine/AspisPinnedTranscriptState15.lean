import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState14
import AspisPinnedTranscriptFrame15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state16_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 16)) = reply0048 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 15 (pinnedTranscript D E H 15)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 15 (pinnedTranscript D E H 15))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 15 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 15))) 15 row15Carrier.val) = reply0046 := by
    rw [transcript_state15_of_recorded D E H h, frame15Address]
    exact recorded_answer0046 H h
  apply payload_state H 15 _ _ row15Carrier (by omega) (by omega) (by omega) row15Erased reply0046 reply0048 ha
  change H request0048 = reply0048
  exact recorded_answer0048 H h
#print axioms transcript_state16_of_recorded
end AspisRefine.Pinned

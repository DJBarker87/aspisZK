import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState23
import AspisPinnedTranscriptFrame24
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state25_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 25)) = reply0075 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 24 (pinnedTranscript D E H 24)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 24 (pinnedTranscript D E H 24))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 24 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 24))) 24 row24Carrier.val) = reply0073 := by
    rw [transcript_state24_of_recorded D E H h, frame24Address]
    exact recorded_answer0073 H h
  apply payload_state H 24 _ _ row24Carrier (by omega) (by omega) (by omega) row24Erased reply0073 reply0075 ha
  change H request0075 = reply0075
  exact recorded_answer0075 H h
#print axioms transcript_state25_of_recorded
end AspisRefine.Pinned

import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState18
import AspisPinnedTranscriptFrame19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state20_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 20)) = reply0060 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 19 (pinnedTranscript D E H 19)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 19 (pinnedTranscript D E H 19))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 19 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 19))) 19 row19Carrier.val) = reply0058 := by
    rw [transcript_state19_of_recorded D E H h, frame19Address]
    exact recorded_answer0058 H h
  apply payload_state H 19 _ _ row19Carrier (by omega) (by omega) (by omega) row19Erased reply0058 reply0060 ha
  change H request0060 = reply0060
  exact recorded_answer0060 H h
#print axioms transcript_state20_of_recorded
end AspisRefine.Pinned

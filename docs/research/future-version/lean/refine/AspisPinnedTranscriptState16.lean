import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState15
import AspisPinnedTranscriptFrame16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state17_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 17)) = reply0051 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 16 (pinnedTranscript D E H 16)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 16 (pinnedTranscript D E H 16))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 16 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 16))) 16 row16Carrier.val) = reply0049 := by
    rw [transcript_state16_of_recorded D E H h, frame16Address]
    exact recorded_answer0049 H h
  apply payload_state H 16 _ _ row16Carrier (by omega) (by omega) (by omega) row16Erased reply0049 reply0051 ha
  change H request0051 = reply0051
  exact recorded_answer0051 H h
#print axioms transcript_state17_of_recorded
end AspisRefine.Pinned

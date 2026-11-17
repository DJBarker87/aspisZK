import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState06
import AspisPinnedTranscriptFrame07
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state08_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 8)) = reply0024 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 7 (pinnedTranscript D E H 7)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 7 (pinnedTranscript D E H 7))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 7 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 7))) 7 row07Carrier.val) = reply0022 := by
    rw [transcript_state07_of_recorded D E H h, frame07Address]
    exact recorded_answer0022 H h
  apply payload_state H 7 _ _ row07Carrier (by omega) (by omega) (by omega) row07Erased reply0022 reply0024 ha
  change H request0024 = reply0024
  exact recorded_answer0024 H h
#print axioms transcript_state08_of_recorded
end AspisRefine.Pinned

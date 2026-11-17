import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState11
import AspisPinnedTranscriptFrame12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state13_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 13)) = reply0039 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 12 (pinnedTranscript D E H 12)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 12 (pinnedTranscript D E H 12))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 12 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 12))) 12 row12Carrier.val) = reply0037 := by
    rw [transcript_state12_of_recorded D E H h, frame12Address]
    exact recorded_answer0037 H h
  apply payload_state H 12 _ _ row12Carrier (by omega) (by omega) (by omega) row12Erased reply0037 reply0039 ha
  change H request0039 = reply0039
  exact recorded_answer0039 H h
#print axioms transcript_state13_of_recorded
end AspisRefine.Pinned

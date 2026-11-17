import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState21
import AspisPinnedTranscriptFrame22
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state23_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 23)) = reply0069 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 22 (pinnedTranscript D E H 22)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 22 (pinnedTranscript D E H 22))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 22 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 22))) 22 row22Carrier.val) = reply0067 := by
    rw [transcript_state22_of_recorded D E H h, frame22Address]
    exact recorded_answer0067 H h
  apply payload_state H 22 _ _ row22Carrier (by omega) (by omega) (by omega) row22Erased reply0067 reply0069 ha
  change H request0069 = reply0069
  exact recorded_answer0069 H h
#print axioms transcript_state23_of_recorded
end AspisRefine.Pinned

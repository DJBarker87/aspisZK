import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState19
import AspisPinnedTranscriptFrame20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state21_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 21)) = reply0063 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 20 (pinnedTranscript D E H 20)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 20 (pinnedTranscript D E H 20))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 20 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 20))) 20 row20Carrier.val) = reply0061 := by
    rw [transcript_state20_of_recorded D E H h, frame20Address]
    exact recorded_answer0061 H h
  apply payload_state H 20 _ _ row20Carrier (by omega) (by omega) (by omega) row20Erased reply0061 reply0063 ha
  change H request0063 = reply0063
  exact recorded_answer0063 H h
#print axioms transcript_state21_of_recorded
end AspisRefine.Pinned

import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState27
import AspisPinnedTranscriptFrame28
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state29_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 29)) = reply0088 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 28 (pinnedTranscript D E H 28)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 28 (pinnedTranscript D E H 28))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 28 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 28))) 28 row28Carrier.val) = reply0086 := by
    rw [transcript_state28_of_recorded D E H h, frame28Address]
    exact recorded_answer0086 H h
  apply payload_state H 28 _ _ row28Carrier (by omega) (by omega) (by omega) row28Erased reply0086 reply0088 ha
  change H request0088 = reply0088
  exact recorded_answer0088 H h
#print axioms transcript_state29_of_recorded
end AspisRefine.Pinned

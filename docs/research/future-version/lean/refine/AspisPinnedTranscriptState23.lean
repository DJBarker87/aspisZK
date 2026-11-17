import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState22
import AspisPinnedTranscriptFrame23
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state24_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 24)) = reply0072 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 23 (pinnedTranscript D E H 23)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 23 (pinnedTranscript D E H 23))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 23 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 23))) 23 row23Carrier.val) = reply0070 := by
    rw [transcript_state23_of_recorded D E H h, frame23Address]
    exact recorded_answer0070 H h
  apply payload_state H 23 _ _ row23Carrier (by omega) (by omega) (by omega) row23Erased reply0070 reply0072 ha
  change H request0072 = reply0072
  exact recorded_answer0072 H h
#print axioms transcript_state24_of_recorded
end AspisRefine.Pinned

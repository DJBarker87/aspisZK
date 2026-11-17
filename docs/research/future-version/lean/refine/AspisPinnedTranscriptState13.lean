import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState12
import AspisPinnedTranscriptFrame13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state14_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 14)) = reply0042 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 13 (pinnedTranscript D E H 13)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 13 (pinnedTranscript D E H 13))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 13 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 13))) 13 row13Carrier.val) = reply0040 := by
    rw [transcript_state13_of_recorded D E H h, frame13Address]
    exact recorded_answer0040 H h
  apply payload_state H 13 _ _ row13Carrier (by omega) (by omega) (by omega) row13Erased reply0040 reply0042 ha
  change H request0042 = reply0042
  exact recorded_answer0042 H h
#print axioms transcript_state14_of_recorded
end AspisRefine.Pinned

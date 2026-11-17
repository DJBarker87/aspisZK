import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState13
import AspisPinnedTranscriptFrame14
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state15_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 15)) = reply0045 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 14 (pinnedTranscript D E H 14)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 14 (pinnedTranscript D E H 14))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 14 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 14))) 14 row14Carrier.val) = reply0043 := by
    rw [transcript_state14_of_recorded D E H h, frame14Address]
    exact recorded_answer0043 H h
  apply payload_state H 14 _ _ row14Carrier (by omega) (by omega) (by omega) row14Erased reply0043 reply0045 ha
  change H request0045 = reply0045
  exact recorded_answer0045 H h
#print axioms transcript_state15_of_recorded
end AspisRefine.Pinned

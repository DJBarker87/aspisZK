import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState00
import AspisPinnedTranscriptFrame01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state02_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 2)) = reply0006 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 1 (pinnedTranscript D E H 1)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 1 (pinnedTranscript D E H 1))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 1 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 1))) 1 row01Carrier.val) = reply0004 := by
    rw [transcript_state01_of_recorded D E H h, frame01Address]
    exact recorded_answer0004 H h
  apply payload_state H 1 _ _ row01Carrier (by omega) (by omega) (by omega) row01Erased reply0004 reply0006 ha
  change H request0006 = reply0006
  exact recorded_answer0006 H h
#print axioms transcript_state02_of_recorded
end AspisRefine.Pinned

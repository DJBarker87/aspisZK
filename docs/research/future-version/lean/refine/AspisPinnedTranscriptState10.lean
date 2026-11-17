import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState09
import AspisPinnedTranscriptFrame10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state11_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 11)) = reply0033 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 10 (pinnedTranscript D E H 10)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 10 (pinnedTranscript D E H 10))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 10 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 10))) 10 row10Carrier.val) = reply0031 := by
    rw [transcript_state10_of_recorded D E H h, frame10Address]
    exact recorded_answer0031 H h
  apply payload_state H 10 _ _ row10Carrier (by omega) (by omega) (by omega) row10Erased reply0031 reply0033 ha
  change H request0033 = reply0033
  exact recorded_answer0033 H h
#print axioms transcript_state11_of_recorded
end AspisRefine.Pinned

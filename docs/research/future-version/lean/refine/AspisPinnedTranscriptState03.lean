import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState02
import AspisPinnedTranscriptFrame03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state04_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 4)) = reply0012 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 3 (pinnedTranscript D E H 3)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 3 (pinnedTranscript D E H 3))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 3 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 3))) 3 row03Carrier.val) = reply0010 := by
    rw [transcript_state03_of_recorded D E H h, frame03Address]
    exact recorded_answer0010 H h
  apply payload_state H 3 _ _ row03Carrier (by omega) (by omega) (by omega) row03Erased reply0010 reply0012 ha
  change H request0012 = reply0012
  exact recorded_answer0012 H h
#print axioms transcript_state04_of_recorded
end AspisRefine.Pinned

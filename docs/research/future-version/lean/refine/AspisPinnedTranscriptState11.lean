import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState10
import AspisPinnedTranscriptFrame11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state12_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 12)) = reply0036 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 11 (pinnedTranscript D E H 11)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 11 (pinnedTranscript D E H 11))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 11 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 11))) 11 row11Carrier.val) = reply0034 := by
    rw [transcript_state11_of_recorded D E H h, frame11Address]
    exact recorded_answer0034 H h
  apply payload_state H 11 _ _ row11Carrier (by omega) (by omega) (by omega) row11Erased reply0034 reply0036 ha
  change H request0036 = reply0036
  exact recorded_answer0036 H h
#print axioms transcript_state12_of_recorded
end AspisRefine.Pinned

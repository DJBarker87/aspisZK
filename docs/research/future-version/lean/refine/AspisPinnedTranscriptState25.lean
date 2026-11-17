import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState24
import AspisPinnedTranscriptFrame25
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state26_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 26)) = reply0078 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 25 (pinnedTranscript D E H 25)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 25 (pinnedTranscript D E H 25))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 25 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 25))) 25 row25Carrier.val) = reply0076 := by
    rw [transcript_state25_of_recorded D E H h, frame25Address]
    exact recorded_answer0076 H h
  apply payload_state H 25 _ _ row25Carrier (by omega) (by omega) (by omega) row25Erased reply0076 reply0078 ha
  change H request0078 = reply0078
  exact recorded_answer0078 H h
#print axioms transcript_state26_of_recorded
end AspisRefine.Pinned

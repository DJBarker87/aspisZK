import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState29
import AspisPinnedTranscriptFrame30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state31_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 31)) = reply0094 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 30 (pinnedTranscript D E H 30)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 30 (pinnedTranscript D E H 30))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 30 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 30))) 30 row30Carrier.val) = reply0092 := by
    rw [transcript_state30_of_recorded D E H h, frame30Address]
    exact recorded_answer0092 H h
  apply payload_state H 30 _ _ row30Carrier (by omega) (by omega) (by omega) row30Erased reply0092 reply0094 ha
  change H request0094 = reply0094
  exact recorded_answer0094 H h
#print axioms transcript_state31_of_recorded
end AspisRefine.Pinned

import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state01_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 1)) = reply0003 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 0 (pinnedTranscript D E H 0)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 0 (pinnedTranscript D E H 0))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 0 _ (by omega)]
  rw [pinned_message_zero]
  apply initial_state H _ root _ reply0000 reply0001 reply0003
  · rw [show (pinnedTranscript D E H 0).statement = pinnedInput.statement from AspisR33.transcript_statement ..]
    change H request0000 = reply0000
    exact recorded_answer0000 H h
  · change H request0001 = reply0001
    exact recorded_answer0001 H h
  · change H request0003 = reply0003
    exact recorded_answer0003 H h
#print axioms transcript_state01_of_recorded
end AspisRefine.Pinned

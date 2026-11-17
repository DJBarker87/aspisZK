import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState16
import AspisPinnedTranscriptFrame17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state18_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 18)) = reply0054 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 17 (pinnedTranscript D E H 17)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 17 (pinnedTranscript D E H 17))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 17 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 17))) 17 row17Carrier.val) = reply0052 := by
    rw [transcript_state17_of_recorded D E H h, frame17Address]
    exact recorded_answer0052 H h
  apply payload_state H 17 _ _ row17Carrier (by omega) (by omega) (by omega) row17Erased reply0052 reply0054 ha
  change H request0054 = reply0054
  exact recorded_answer0054 H h
#print axioms transcript_state18_of_recorded
end AspisRefine.Pinned

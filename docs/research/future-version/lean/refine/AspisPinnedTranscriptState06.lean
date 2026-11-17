import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState05
import AspisPinnedTranscriptFrame06
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state07_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 7)) = reply0021 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 6 (pinnedTranscript D E H 6)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 6 (pinnedTranscript D E H 6))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 6 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 6))) 6 row06Carrier.val) = reply0019 := by
    rw [transcript_state06_of_recorded D E H h, frame06Address]
    exact recorded_answer0019 H h
  apply payload_state H 6 _ _ row06Carrier (by omega) (by omega) (by omega) row06Erased reply0019 reply0021 ha
  change H request0021 = reply0021
  exact recorded_answer0021 H h
#print axioms transcript_state07_of_recorded
end AspisRefine.Pinned

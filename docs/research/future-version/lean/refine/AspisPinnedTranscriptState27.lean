import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState26
import AspisPinnedTranscriptFrame27
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state28_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 28)) = reply0085 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 27 (pinnedTranscript D E H 27)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 27 (pinnedTranscript D E H 27))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 27 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 27))) 27 row27Carrier.val) = reply0083 := by
    rw [transcript_state27_of_recorded D E H h, frame27Address]
    exact recorded_answer0083 H h
  apply payload_state H 27 _ _ row27Carrier (by omega) (by omega) (by omega) row27Erased reply0083 reply0085 ha
  change H request0085 = reply0085
  exact recorded_answer0085 H h
#print axioms transcript_state28_of_recorded
end AspisRefine.Pinned

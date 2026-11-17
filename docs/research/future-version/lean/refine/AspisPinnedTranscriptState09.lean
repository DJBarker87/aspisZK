import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState08
import AspisPinnedTranscriptFrame09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state10_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 10)) = reply0030 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 9 (pinnedTranscript D E H 9)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 9 (pinnedTranscript D E H 9))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 9 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 9))) 9 row09Carrier.val) = reply0028 := by
    rw [transcript_state09_of_recorded D E H h, frame09Address]
    exact recorded_answer0028 H h
  apply payload_state H 9 _ _ row09Carrier (by omega) (by omega) (by omega) row09Erased reply0028 reply0030 ha
  change H request0030 = reply0030
  exact recorded_answer0030 H h
#print axioms transcript_state10_of_recorded
end AspisRefine.Pinned

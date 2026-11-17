import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState01
import AspisPinnedTranscriptFrame02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state03_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 3)) = reply0009 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 2 (pinnedTranscript D E H 2)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 2 (pinnedTranscript D E H 2))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 2 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 2))) 2 row02Carrier.val) = reply0007 := by
    rw [transcript_state02_of_recorded D E H h, frame02Address]
    exact recorded_answer0007 H h
  apply payload_state H 2 _ _ row02Carrier (by omega) (by omega) (by omega) row02Erased reply0007 reply0009 ha
  change H request0009 = reply0009
  exact recorded_answer0009 H h
#print axioms transcript_state03_of_recorded
end AspisRefine.Pinned

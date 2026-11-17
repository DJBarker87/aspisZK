import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState03
import AspisPinnedTranscriptFrame04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state05_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 5)) = reply0015 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 4 (pinnedTranscript D E H 4)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 4 (pinnedTranscript D E H 4))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 4 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 4))) 4 row04Carrier.val) = reply0013 := by
    rw [transcript_state04_of_recorded D E H h, frame04Address]
    exact recorded_answer0013 H h
  apply payload_state H 4 _ _ row04Carrier (by omega) (by omega) (by omega) row04Erased reply0013 reply0015 ha
  change H request0015 = reply0015
  exact recorded_answer0015 H h
#print axioms transcript_state05_of_recorded
end AspisRefine.Pinned

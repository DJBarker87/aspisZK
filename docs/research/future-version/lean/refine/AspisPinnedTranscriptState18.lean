import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState17
import AspisPinnedTranscriptFrame18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state19_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 19)) = reply0057 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 18 (pinnedTranscript D E H 18)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 18 (pinnedTranscript D E H 18))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 18 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 18))) 18 row18Carrier.val) = reply0055 := by
    rw [transcript_state18_of_recorded D E H h, frame18Address]
    exact recorded_answer0055 H h
  apply payload_state H 18 _ _ row18Carrier (by omega) (by omega) (by omega) row18Erased reply0055 reply0057 ha
  change H request0057 = reply0057
  exact recorded_answer0057 H h
#print axioms transcript_state19_of_recorded
end AspisRefine.Pinned

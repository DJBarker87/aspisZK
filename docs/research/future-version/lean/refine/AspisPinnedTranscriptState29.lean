import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState28
import AspisPinnedTranscriptFrame29
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state30_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 30)) = reply0091 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 29 (pinnedTranscript D E H 29)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 29 (pinnedTranscript D E H 29))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 29 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 29))) 29 row29Carrier.val) = reply0089 := by
    rw [transcript_state29_of_recorded D E H h, frame29Address]
    exact recorded_answer0089 H h
  apply payload_state H 29 _ _ row29Carrier (by omega) (by omega) (by omega) row29Erased reply0089 reply0091 ha
  change H request0091 = reply0091
  exact recorded_answer0091 H h
#print axioms transcript_state30_of_recorded
end AspisRefine.Pinned

import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState07
import AspisPinnedTranscriptFrame08
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state09_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 9)) = reply0027 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 8 (pinnedTranscript D E H 8)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 8 (pinnedTranscript D E H 8))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 8 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 8))) 8 row08Carrier.val) = reply0025 := by
    rw [transcript_state08_of_recorded D E H h, frame08Address]
    exact recorded_answer0025 H h
  apply payload_state H 8 _ _ row08Carrier (by omega) (by omega) (by omega) row08Erased reply0025 reply0027 ha
  change H request0027 = reply0027
  exact recorded_answer0027 H h
#print axioms transcript_state09_of_recorded
end AspisRefine.Pinned

import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState20
import AspisPinnedTranscriptFrame21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state22_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 22)) = reply0066 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 21 (pinnedTranscript D E H 21)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 21 (pinnedTranscript D E H 21))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 21 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 21))) 21 row21Carrier.val) = reply0064 := by
    rw [transcript_state21_of_recorded D E H h, frame21Address]
    exact recorded_answer0064 H h
  apply payload_state H 21 _ _ row21Carrier (by omega) (by omega) (by omega) row21Erased reply0064 reply0066 ha
  change H request0066 = reply0066
  exact recorded_answer0066 H h
#print axioms transcript_state22_of_recorded
end AspisRefine.Pinned

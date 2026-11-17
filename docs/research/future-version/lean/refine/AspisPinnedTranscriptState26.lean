import AspisPinnedTranscriptCertificates
import AspisPinnedTranscriptData
import AspisPinnedRecordedAnswers
import AspisPinnedTranscriptState25
import AspisPinnedTranscriptFrame26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
theorem transcript_state27_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H 27)) = reply0082 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 26 (pinnedTranscript D E H 26)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 26 (pinnedTranscript D E H 26))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 26 _ (by omega)]
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 26))) 26 row26Carrier.val) = reply0079 := by
    rw [transcript_state26_of_recorded D E H h, frame26Address]
    exact recorded_answer0079 H h
  apply reseed_state H _ _ row26Carrier row26Erased reply0079 reply0081 reply0082 ha
  · change H request0081 = reply0081
    exact recorded_answer0081 H h
  · rw [show (pinnedTranscript D E H 26).statement = pinnedInput.statement from AspisR33.transcript_statement ..]
    change H request0082 = reply0082
    exact recorded_answer0082 H h
#print axioms transcript_state27_of_recorded
end AspisRefine.Pinned

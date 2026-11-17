import AspisPinnedSpecialChallengeCertificates
import AspisPinnedQueryAttachment
import AspisPinnedTranscriptState26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft
open PinnedCertificates
attribute [local irreducible] semanticRows AspisR33.transcriptR33 proofBytes

theorem challenge00_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 0 (pinnedTranscript D E H 0) (pinnedInput.proof 0)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 0 reply0002),reply0003) := by
  rw [pinned_message_zero]
  apply initial_value H _ root _ reply0000 reply0001 reply0002 reply0003
  · rw [show (pinnedTranscript D E H 0).statement = pinnedInput.statement from AspisR33.transcript_statement ..]
    change H request0000 = reply0000
    exact recorded_answer0000 H h
  · change H request0001 = reply0001
    exact recorded_answer0001 H h
  · change H request0002 = reply0002
    exact recorded_answer0002 H h
  · change H request0003 = reply0003
    exact recorded_answer0003 H h

theorem challenge26_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 26 (pinnedTranscript D E H 26) (pinnedInput.proof 26)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 26 reply0080),reply0082) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 26))) 26 row26Carrier.val) = reply0079 := by
    rw [transcript_state26_of_recorded D E H h,frame26Address]
    exact recorded_answer0079 H h
  apply reseed_value H _ _ row26Carrier row26Erased reply0079 reply0080 reply0081 reply0082 ha
  · change H request0080 = reply0080
    exact recorded_answer0080 H h
  · change H request0081 = reply0081
    exact recorded_answer0081 H h
  · rw [show (pinnedTranscript D E H 26).statement = pinnedInput.statement from AspisR33.transcript_statement ..]
    change H request0082 = reply0082
    exact recorded_answer0082 H h

theorem transcript_state32_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 32)) = reply0101 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 31 (pinnedTranscript D E H 31))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 31 _ (by omega),
    actual_query_challenge_of_recorded D E H h]

def row32Carrier : SelectedTranscriptParams.Message := ⟨framed [],by change 4 ≤ 3717; omega⟩
theorem row32Erased : LiteralTranscript.erase (pinnedInput.proof 32) = .payload row32Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 32) = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (32:Nat) ≠ 0),ite_eq_left (by omega : (32:Nat)<33)]
  have hb : rowBytes (Messages.storedView proofBytes pinnedParsed) 32 = framed [] := rfl
  rw [hb]
  have he : Messages.bounded (framed []) = row32Carrier := Subtype.ext (Messages.bounded_exact _ row32Carrier.property)
  rw [he]
  rfl

theorem challenge32_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 32 (pinnedTranscript D E H 32) (pinnedInput.proof 32)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 32 reply0113),reply0114) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 32))) 32 row32Carrier.val) = reply0112 := by
    rw [transcript_state32_of_recorded D E H h]
    change H request0112 = reply0112
    exact recorded_answer0112 H h
  apply payload_value H 32 _ _ row32Carrier (by omega) (by omega) (by omega)
    row32Erased reply0112 reply0113 reply0114 ha
  · change H request0113 = reply0113
    exact recorded_answer0113 H h
  · change H request0114 = reply0114
    exact recorded_answer0114 H h

theorem transcript_state33_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 33)) = reply0114 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 32 (pinnedTranscript D E H 32)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 32 (pinnedTranscript D E H 32))).toProgram).2.2 = _
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 32 _ (by omega),
    challenge32_of_recorded D E H h]

#print axioms challenge00_of_recorded
#print axioms challenge26_of_recorded
#print axioms transcript_state32_of_recorded
#print axioms row32Erased
#print axioms challenge32_of_recorded
#print axioms transcript_state33_of_recorded
end AspisRefine.Pinned

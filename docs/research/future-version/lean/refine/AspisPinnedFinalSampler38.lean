import AspisPinnedFinalSampler37
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits38 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1543668522,by norm_num [AspisCircleGroupOrder.P]⟩,⟨434820608,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1161443958,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1210119455,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits38Rank : (R0C.ModuloField.blockRank reply0131).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits38).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits38,reply0131,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits38Value : SelectedChallengeMap.sigma 38 reply0131 = LiteralOpeningView.eK Final04Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (38:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (38=28 ∨ 38=29 ∨ 38=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits38 FinalDigits38Rank]
  rfl

def finalCarrier38 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final04Constant Final04Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased38 : LiteralTranscript.erase (AspisR33.claimsMessage Final04Constant Final04Quadratic) = .payload finalCarrier38 := by rfl

theorem finalFrame38 : RawTranscriptFrameBytes.absorb reply0129 38 finalCarrier38.val = request0130 := by rfl

theorem finalMessage38_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 38
      (pinnedTranscript D E H 38) = AspisR33.claimsMessage Final04Constant Final04Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final04Supplier
theorem finalSampler38_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 38 (pinnedTranscript D E H 38)
      (AspisR33.claimsMessage Final04Constant Final04Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final04Point),reply0132) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 38))) 38 finalCarrier38.val) = reply0130 := by
    rw [finalState38_of_recorded D E H h,finalFrame38]
    exact recorded_answer0130 H h
  have hb : H (bytes reply0130 ++ [1]) = reply0131 := recorded_answer0131 H h
  have hx : H (bytes reply0130 ++ [2]) = reply0132 := recorded_answer0132 H h
  rw [← FinalDigits38Value]
  exact payload_value H 38 _ _ finalCarrier38 (by omega) (by omega) (by omega)
    finalErased38 _ _ _ ha hb hx

theorem finalState39_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 39)) = reply0132 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 38 (pinnedTranscript D E H 38)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 38
      (pinnedTranscript D E H 38))).toProgram).2.2 = _
  rw [finalMessage38_of_recorded D E H h,finalSampler38_of_recorded D E H h]

theorem finalEntry38_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[38]? =
      some (AspisR33.claimsMessage Final04Constant Final04Quadratic,(.ordinary (LiteralOpeningView.eK Final04Point),reply0132)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 38 (by omega)
  dsimp only at he
  rw [finalMessage38_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 38 (pinnedTranscript D E H 38)
    (AspisR33.claimsMessage Final04Constant Final04Quadratic)).toProgram).2) = _
  rw [finalSampler38_of_recorded D E H h]
#print axioms FinalDigits38Rank
#print axioms FinalDigits38Value
#print axioms finalErased38
#print axioms finalFrame38
#print axioms finalMessage38_of_recorded
#print axioms finalSampler38_of_recorded
#print axioms finalState39_of_recorded
#print axioms finalEntry38_of_recorded
end AspisRefine.PinnedArithmetic

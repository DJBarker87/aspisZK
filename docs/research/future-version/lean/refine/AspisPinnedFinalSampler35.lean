import AspisPinnedFinalSampler34
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits35 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1036321761,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1714670485,by norm_num [AspisCircleGroupOrder.P]⟩,⟨558153474,by norm_num [AspisCircleGroupOrder.P]⟩,⟨563693494,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits35Rank : (R0C.ModuloField.blockRank reply0122).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits35).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits35,reply0122,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits35Value : SelectedChallengeMap.sigma 35 reply0122 = LiteralOpeningView.eK Final01Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (35:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (35=28 ∨ 35=29 ∨ 35=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits35 FinalDigits35Rank]
  rfl

def finalCarrier35 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final01Constant Final01Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased35 : LiteralTranscript.erase (AspisR33.claimsMessage Final01Constant Final01Quadratic) = .payload finalCarrier35 := by rfl

theorem finalFrame35 : RawTranscriptFrameBytes.absorb reply0120 35 finalCarrier35.val = request0121 := by rfl

theorem finalMessage35_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 35
      (pinnedTranscript D E H 35) = AspisR33.claimsMessage Final01Constant Final01Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final01Supplier
theorem finalSampler35_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 35 (pinnedTranscript D E H 35)
      (AspisR33.claimsMessage Final01Constant Final01Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final01Point),reply0123) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 35))) 35 finalCarrier35.val) = reply0121 := by
    rw [finalState35_of_recorded D E H h,finalFrame35]
    exact recorded_answer0121 H h
  have hb : H (bytes reply0121 ++ [1]) = reply0122 := recorded_answer0122 H h
  have hx : H (bytes reply0121 ++ [2]) = reply0123 := recorded_answer0123 H h
  rw [← FinalDigits35Value]
  exact payload_value H 35 _ _ finalCarrier35 (by omega) (by omega) (by omega)
    finalErased35 _ _ _ ha hb hx

theorem finalState36_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 36)) = reply0123 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 35 (pinnedTranscript D E H 35)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 35
      (pinnedTranscript D E H 35))).toProgram).2.2 = _
  rw [finalMessage35_of_recorded D E H h,finalSampler35_of_recorded D E H h]

theorem finalEntry35_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[35]? =
      some (AspisR33.claimsMessage Final01Constant Final01Quadratic,(.ordinary (LiteralOpeningView.eK Final01Point),reply0123)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 35 (by omega)
  dsimp only at he
  rw [finalMessage35_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 35 (pinnedTranscript D E H 35)
    (AspisR33.claimsMessage Final01Constant Final01Quadratic)).toProgram).2) = _
  rw [finalSampler35_of_recorded D E H h]
#print axioms FinalDigits35Rank
#print axioms FinalDigits35Value
#print axioms finalErased35
#print axioms finalFrame35
#print axioms finalMessage35_of_recorded
#print axioms finalSampler35_of_recorded
#print axioms finalState36_of_recorded
#print axioms finalEntry35_of_recorded
end AspisRefine.PinnedArithmetic

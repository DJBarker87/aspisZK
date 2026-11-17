import AspisPinnedFinalSampler33
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead00
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits34 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1862694253,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1997168222,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1099435429,by norm_num [AspisCircleGroupOrder.P]⟩,⟨798145656,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits34Rank : (R0C.ModuloField.blockRank reply0119).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits34).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits34,reply0119,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits34Value : SelectedChallengeMap.sigma 34 reply0119 = LiteralOpeningView.eK Final00Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (34:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (34=28 ∨ 34=29 ∨ 34=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits34 FinalDigits34Rank]
  rfl

def finalCarrier34 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final00Constant Final00Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased34 : LiteralTranscript.erase (AspisR33.claimsMessage Final00Constant Final00Quadratic) = .payload finalCarrier34 := by rfl

theorem finalFrame34 : RawTranscriptFrameBytes.absorb reply0117 34 finalCarrier34.val = request0118 := by rfl

theorem finalMessage34_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 34
      (pinnedTranscript D E H 34) = AspisR33.claimsMessage Final00Constant Final00Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final00Supplier
theorem finalSampler34_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 34 (pinnedTranscript D E H 34)
      (AspisR33.claimsMessage Final00Constant Final00Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final00Point),reply0120) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 34))) 34 finalCarrier34.val) = reply0118 := by
    rw [finalState34_of_recorded D E H h,finalFrame34]
    exact recorded_answer0118 H h
  have hb : H (bytes reply0118 ++ [1]) = reply0119 := recorded_answer0119 H h
  have hx : H (bytes reply0118 ++ [2]) = reply0120 := recorded_answer0120 H h
  rw [← FinalDigits34Value]
  exact payload_value H 34 _ _ finalCarrier34 (by omega) (by omega) (by omega)
    finalErased34 _ _ _ ha hb hx

theorem finalState35_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 35)) = reply0120 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 34 (pinnedTranscript D E H 34)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 34
      (pinnedTranscript D E H 34))).toProgram).2.2 = _
  rw [finalMessage34_of_recorded D E H h,finalSampler34_of_recorded D E H h]

theorem finalEntry34_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[34]? =
      some (AspisR33.claimsMessage Final00Constant Final00Quadratic,(.ordinary (LiteralOpeningView.eK Final00Point),reply0120)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 34 (by omega)
  dsimp only at he
  rw [finalMessage34_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 34 (pinnedTranscript D E H 34)
    (AspisR33.claimsMessage Final00Constant Final00Quadratic)).toProgram).2) = _
  rw [finalSampler34_of_recorded D E H h]
#print axioms FinalDigits34Rank
#print axioms FinalDigits34Value
#print axioms finalErased34
#print axioms finalFrame34
#print axioms finalMessage34_of_recorded
#print axioms finalSampler34_of_recorded
#print axioms finalState35_of_recorded
#print axioms finalEntry34_of_recorded
end AspisRefine.PinnedArithmetic

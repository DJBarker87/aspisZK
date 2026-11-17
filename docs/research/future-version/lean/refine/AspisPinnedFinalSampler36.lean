import AspisPinnedFinalSampler35
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits36 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨877733559,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1761497112,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1616413571,by norm_num [AspisCircleGroupOrder.P]⟩,⟨179616767,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits36Rank : (R0C.ModuloField.blockRank reply0125).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits36).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits36,reply0125,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits36Value : SelectedChallengeMap.sigma 36 reply0125 = LiteralOpeningView.eK Final02Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (36:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (36=28 ∨ 36=29 ∨ 36=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits36 FinalDigits36Rank]
  rfl

def finalCarrier36 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final02Constant Final02Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased36 : LiteralTranscript.erase (AspisR33.claimsMessage Final02Constant Final02Quadratic) = .payload finalCarrier36 := by rfl

theorem finalFrame36 : RawTranscriptFrameBytes.absorb reply0123 36 finalCarrier36.val = request0124 := by rfl

theorem finalMessage36_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 36
      (pinnedTranscript D E H 36) = AspisR33.claimsMessage Final02Constant Final02Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final02Supplier
theorem finalSampler36_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 36 (pinnedTranscript D E H 36)
      (AspisR33.claimsMessage Final02Constant Final02Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final02Point),reply0126) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 36))) 36 finalCarrier36.val) = reply0124 := by
    rw [finalState36_of_recorded D E H h,finalFrame36]
    exact recorded_answer0124 H h
  have hb : H (bytes reply0124 ++ [1]) = reply0125 := recorded_answer0125 H h
  have hx : H (bytes reply0124 ++ [2]) = reply0126 := recorded_answer0126 H h
  rw [← FinalDigits36Value]
  exact payload_value H 36 _ _ finalCarrier36 (by omega) (by omega) (by omega)
    finalErased36 _ _ _ ha hb hx

theorem finalState37_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 37)) = reply0126 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 36 (pinnedTranscript D E H 36)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 36
      (pinnedTranscript D E H 36))).toProgram).2.2 = _
  rw [finalMessage36_of_recorded D E H h,finalSampler36_of_recorded D E H h]

theorem finalEntry36_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[36]? =
      some (AspisR33.claimsMessage Final02Constant Final02Quadratic,(.ordinary (LiteralOpeningView.eK Final02Point),reply0126)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 36 (by omega)
  dsimp only at he
  rw [finalMessage36_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 36 (pinnedTranscript D E H 36)
    (AspisR33.claimsMessage Final02Constant Final02Quadratic)).toProgram).2) = _
  rw [finalSampler36_of_recorded D E H h]
#print axioms FinalDigits36Rank
#print axioms FinalDigits36Value
#print axioms finalErased36
#print axioms finalFrame36
#print axioms finalMessage36_of_recorded
#print axioms finalSampler36_of_recorded
#print axioms finalState37_of_recorded
#print axioms finalEntry36_of_recorded
end AspisRefine.PinnedArithmetic

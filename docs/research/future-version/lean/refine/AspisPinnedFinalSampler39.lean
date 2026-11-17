import AspisPinnedFinalSampler38
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits39 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨639854340,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1505613629,by norm_num [AspisCircleGroupOrder.P]⟩,⟨721457992,by norm_num [AspisCircleGroupOrder.P]⟩,⟨715650501,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits39Rank : (R0C.ModuloField.blockRank reply0134).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits39).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits39,reply0134,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits39Value : SelectedChallengeMap.sigma 39 reply0134 = LiteralOpeningView.eK Final05Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (39:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (39=28 ∨ 39=29 ∨ 39=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits39 FinalDigits39Rank]
  rfl

def finalCarrier39 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final05Constant Final05Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased39 : LiteralTranscript.erase (AspisR33.claimsMessage Final05Constant Final05Quadratic) = .payload finalCarrier39 := by rfl

theorem finalFrame39 : RawTranscriptFrameBytes.absorb reply0132 39 finalCarrier39.val = request0133 := by rfl

theorem finalMessage39_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 39
      (pinnedTranscript D E H 39) = AspisR33.claimsMessage Final05Constant Final05Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final05Supplier
theorem finalSampler39_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 39 (pinnedTranscript D E H 39)
      (AspisR33.claimsMessage Final05Constant Final05Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final05Point),reply0135) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 39))) 39 finalCarrier39.val) = reply0133 := by
    rw [finalState39_of_recorded D E H h,finalFrame39]
    exact recorded_answer0133 H h
  have hb : H (bytes reply0133 ++ [1]) = reply0134 := recorded_answer0134 H h
  have hx : H (bytes reply0133 ++ [2]) = reply0135 := recorded_answer0135 H h
  rw [← FinalDigits39Value]
  exact payload_value H 39 _ _ finalCarrier39 (by omega) (by omega) (by omega)
    finalErased39 _ _ _ ha hb hx

theorem finalState40_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)) = reply0135 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 39 (pinnedTranscript D E H 39)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 39
      (pinnedTranscript D E H 39))).toProgram).2.2 = _
  rw [finalMessage39_of_recorded D E H h,finalSampler39_of_recorded D E H h]

theorem finalEntry39_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[39]? =
      some (AspisR33.claimsMessage Final05Constant Final05Quadratic,(.ordinary (LiteralOpeningView.eK Final05Point),reply0135)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 39 (by omega)
  dsimp only at he
  rw [finalMessage39_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 39 (pinnedTranscript D E H 39)
    (AspisR33.claimsMessage Final05Constant Final05Quadratic)).toProgram).2) = _
  rw [finalSampler39_of_recorded D E H h]
#print axioms FinalDigits39Rank
#print axioms FinalDigits39Value
#print axioms finalErased39
#print axioms finalFrame39
#print axioms finalMessage39_of_recorded
#print axioms finalSampler39_of_recorded
#print axioms finalState40_of_recorded
#print axioms finalEntry39_of_recorded
end AspisRefine.PinnedArithmetic

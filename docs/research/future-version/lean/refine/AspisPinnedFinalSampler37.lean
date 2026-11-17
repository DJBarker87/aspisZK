import AspisPinnedFinalSampler36
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
import AspisPinnedFinalRead03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits37 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨762970557,by norm_num [AspisCircleGroupOrder.P]⟩,⟨188417461,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1205110411,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1477221960,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits37Rank : (R0C.ModuloField.blockRank reply0128).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits37).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits37,reply0128,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits37Value : SelectedChallengeMap.sigma 37 reply0128 = LiteralOpeningView.eK Final03Point := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (37:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (37=28 ∨ 37=29 ∨ 37=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits37 FinalDigits37Rank]
  rfl

def finalCarrier37 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload Final03Constant Final03Quadratic),by change 68 ≤ 3717; omega⟩
theorem finalErased37 : LiteralTranscript.erase (AspisR33.claimsMessage Final03Constant Final03Quadratic) = .payload finalCarrier37 := by rfl

theorem finalFrame37 : RawTranscriptFrameBytes.absorb reply0126 37 finalCarrier37.val = request0127 := by rfl

theorem finalMessage37_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 37
      (pinnedTranscript D E H 37) = AspisR33.claimsMessage Final03Constant Final03Quadratic := by
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)]
  exact Final03Supplier
theorem finalSampler37_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 37 (pinnedTranscript D E H 37)
      (AspisR33.claimsMessage Final03Constant Final03Quadratic)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK Final03Point),reply0129) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 37))) 37 finalCarrier37.val) = reply0127 := by
    rw [finalState37_of_recorded D E H h,finalFrame37]
    exact recorded_answer0127 H h
  have hb : H (bytes reply0127 ++ [1]) = reply0128 := recorded_answer0128 H h
  have hx : H (bytes reply0127 ++ [2]) = reply0129 := recorded_answer0129 H h
  rw [← FinalDigits37Value]
  exact payload_value H 37 _ _ finalCarrier37 (by omega) (by omega) (by omega)
    finalErased37 _ _ _ ha hb hx

theorem finalState38_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 38)) = reply0129 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 37 (pinnedTranscript D E H 37)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 37
      (pinnedTranscript D E H 37))).toProgram).2.2 = _
  rw [finalMessage37_of_recorded D E H h,finalSampler37_of_recorded D E H h]

theorem finalEntry37_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[37]? =
      some (AspisR33.claimsMessage Final03Constant Final03Quadratic,(.ordinary (LiteralOpeningView.eK Final03Point),reply0129)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 37 (by omega)
  dsimp only at he
  rw [finalMessage37_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 37 (pinnedTranscript D E H 37)
    (AspisR33.claimsMessage Final03Constant Final03Quadratic)).toProgram).2) = _
  rw [finalSampler37_of_recorded D E H h]
#print axioms FinalDigits37Rank
#print axioms FinalDigits37Value
#print axioms finalErased37
#print axioms finalFrame37
#print axioms finalMessage37_of_recorded
#print axioms finalSampler37_of_recorded
#print axioms finalState38_of_recorded
#print axioms finalEntry37_of_recorded
end AspisRefine.PinnedArithmetic

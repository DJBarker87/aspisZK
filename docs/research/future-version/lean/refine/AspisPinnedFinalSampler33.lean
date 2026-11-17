import AspisPinnedRecordedDerivedRow
import AspisPinnedSpecialChallenges
import AspisPinnedChallengeDigits
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes AspisR33.transcriptR33
def FinalDigits33 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨356716354,by norm_num [AspisCircleGroupOrder.P]⟩,⟨962810520,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1308806584,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1791687946,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem FinalDigits33Rank : (R0C.ModuloField.blockRank reply0116).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv FinalDigits33).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,FinalDigits33,reply0116,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem FinalDigits33Value : SelectedChallengeMap.sigma 33 reply0116 = LiteralOpeningView.eK FinalLambda := by
  rw [SelectedChallengeMap.sigma,ite_eq_right (by omega : (33:Nat) ≠ 27),
    ite_eq_right (by omega : ¬ (33=28 ∨ 33=29 ∨ 33=30)),
    R0P.SemSource.semChal,qm31_of_digits _ FinalDigits33 FinalDigits33Rank]
  rfl

def finalCarrier33 : SelectedTranscriptParams.Message :=
  ⟨AspisRefine.Pinned.framed (AspisR33.claimsPayload FinalClaimS FinalRhs2),by change 68 ≤ 3717; omega⟩
theorem finalErased33 : LiteralTranscript.erase (AspisR33.claimsMessage FinalClaimS FinalRhs2) = .payload finalCarrier33 := by rfl

theorem finalFrame33 : RawTranscriptFrameBytes.absorb reply0114 33 finalCarrier33.val = request0115 := by rfl

theorem finalMessage33_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 33
      (pinnedTranscript D E H 33) = AspisR33.claimsMessage FinalClaimS FinalRhs2 := by
  rw [AspisR33.message_33]
  exact AspisR33.derived33_success _ _ _ _ (pinned_recorded_derived_row_of_recorded D E H h).1
theorem finalSampler33_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 33 (pinnedTranscript D E H 33)
      (AspisR33.claimsMessage FinalClaimS FinalRhs2)).toProgram).2 =
      (.ordinary (LiteralOpeningView.eK FinalLambda),reply0117) := by
  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 33))) 33 finalCarrier33.val) = reply0115 := by
    rw [transcript_state33_of_recorded D E H h,finalFrame33]
    exact recorded_answer0115 H h
  have hb : H (bytes reply0115 ++ [1]) = reply0116 := recorded_answer0116 H h
  have hx : H (bytes reply0115 ++ [2]) = reply0117 := recorded_answer0117 H h
  rw [← FinalDigits33Value]
  exact payload_value H 33 _ _ finalCarrier33 (by omega) (by omega) (by omega)
    finalErased33 _ _ _ ha hb hx

theorem finalState34_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 34)) = reply0117 := by
  rw [transcript_state_next]
  change (eval H (LiteralByteSampler.samp 33 (pinnedTranscript D E H 33)
    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof 33
      (pinnedTranscript D E H 33))).toProgram).2.2 = _
  rw [finalMessage33_of_recorded D E H h,finalSampler33_of_recorded D E H h]

theorem finalEntry33_of_recorded (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedTranscript D E H 40).rounds[33]? =
      some (AspisR33.claimsMessage FinalClaimS FinalRhs2,(.ordinary (LiteralOpeningView.eK FinalLambda),reply0117)) := by
  have he := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 33 (by omega)
  dsimp only at he
  rw [finalMessage33_of_recorded D E H h] at he
  rw [he]
  change some (_, (eval H (LiteralByteSampler.samp 33 (pinnedTranscript D E H 33)
    (AspisR33.claimsMessage FinalClaimS FinalRhs2)).toProgram).2) = _
  rw [finalSampler33_of_recorded D E H h]
#print axioms FinalDigits33Rank
#print axioms FinalDigits33Value
#print axioms finalErased33
#print axioms finalFrame33
#print axioms finalMessage33_of_recorded
#print axioms finalSampler33_of_recorded
#print axioms finalState34_of_recorded
#print axioms finalEntry33_of_recorded
end AspisRefine.PinnedArithmetic

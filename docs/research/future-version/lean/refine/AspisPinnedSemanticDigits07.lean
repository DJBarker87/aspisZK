import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic07
import AspisPinnedChallenge22
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits07 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1480039701,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1197037227,by norm_num [AspisCircleGroupOrder.P]⟩,⟨836297659,by norm_num [AspisCircleGroupOrder.P]⟩,⟨517975969,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits07Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0068).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits07).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits07,AspisRefine.Pinned.reply0068,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits07Value : AspisR1.SelectedChallengeMap.sigma 22 AspisRefine.Pinned.reply0068 = Semantic07Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 22 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits07 SemanticDigits07Rank]
  rfl

theorem SemanticDigits07Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 22 =
      some Semantic07Point := by
  rw [AspisRefine.Pinned.ordinary22_of_recorded D E H h,SemanticDigits07Value]
#print axioms SemanticDigits07Rank
#print axioms SemanticDigits07Value
#print axioms SemanticDigits07Actual
end AspisRefine.PinnedArithmetic

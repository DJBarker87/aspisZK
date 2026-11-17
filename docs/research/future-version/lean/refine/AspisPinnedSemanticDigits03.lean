import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic03
import AspisPinnedChallenge18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits03 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨472246015,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1443945730,by norm_num [AspisCircleGroupOrder.P]⟩,⟨615334549,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1533533015,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits03Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0056).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits03).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits03,AspisRefine.Pinned.reply0056,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits03Value : AspisR1.SelectedChallengeMap.sigma 18 AspisRefine.Pinned.reply0056 = Semantic03Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 18 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits03 SemanticDigits03Rank]
  rfl

theorem SemanticDigits03Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 18 =
      some Semantic03Point := by
  rw [AspisRefine.Pinned.ordinary18_of_recorded D E H h,SemanticDigits03Value]
#print axioms SemanticDigits03Rank
#print axioms SemanticDigits03Value
#print axioms SemanticDigits03Actual
end AspisRefine.PinnedArithmetic

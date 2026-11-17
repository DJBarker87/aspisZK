import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic05
import AspisPinnedChallenge20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits05 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1805957264,by norm_num [AspisCircleGroupOrder.P]⟩,⟨38253490,by norm_num [AspisCircleGroupOrder.P]⟩,⟨539843148,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1806758468,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits05Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0062).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits05).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits05,AspisRefine.Pinned.reply0062,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits05Value : AspisR1.SelectedChallengeMap.sigma 20 AspisRefine.Pinned.reply0062 = Semantic05Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 20 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits05 SemanticDigits05Rank]
  rfl

theorem SemanticDigits05Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 20 =
      some Semantic05Point := by
  rw [AspisRefine.Pinned.ordinary20_of_recorded D E H h,SemanticDigits05Value]
#print axioms SemanticDigits05Rank
#print axioms SemanticDigits05Value
#print axioms SemanticDigits05Actual
end AspisRefine.PinnedArithmetic

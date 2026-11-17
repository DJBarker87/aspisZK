import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic08
import AspisPinnedChallenge23
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits08 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1285111356,by norm_num [AspisCircleGroupOrder.P]⟩,⟨318736469,by norm_num [AspisCircleGroupOrder.P]⟩,⟨67293026,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2127609548,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits08Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0071).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits08).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits08,AspisRefine.Pinned.reply0071,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits08Value : AspisR1.SelectedChallengeMap.sigma 23 AspisRefine.Pinned.reply0071 = Semantic08Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 23 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits08 SemanticDigits08Rank]
  rfl

theorem SemanticDigits08Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 23 =
      some Semantic08Point := by
  rw [AspisRefine.Pinned.ordinary23_of_recorded D E H h,SemanticDigits08Value]
#print axioms SemanticDigits08Rank
#print axioms SemanticDigits08Value
#print axioms SemanticDigits08Actual
end AspisRefine.PinnedArithmetic

import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic00
import AspisPinnedChallenge15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits00 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1511927145,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1367067203,by norm_num [AspisCircleGroupOrder.P]⟩,⟨908449669,by norm_num [AspisCircleGroupOrder.P]⟩,⟨571299951,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits00Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0047).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits00).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits00,AspisRefine.Pinned.reply0047,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits00Value : AspisR1.SelectedChallengeMap.sigma 15 AspisRefine.Pinned.reply0047 = Semantic00Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 15 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits00 SemanticDigits00Rank]
  rfl

theorem SemanticDigits00Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 15 =
      some Semantic00Point := by
  rw [AspisRefine.Pinned.ordinary15_of_recorded D E H h,SemanticDigits00Value]
#print axioms SemanticDigits00Rank
#print axioms SemanticDigits00Value
#print axioms SemanticDigits00Actual
end AspisRefine.PinnedArithmetic

import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic01
import AspisPinnedChallenge16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits01 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1469791511,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1126526438,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1344709337,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1266426467,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits01Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0050).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits01).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits01,AspisRefine.Pinned.reply0050,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits01Value : AspisR1.SelectedChallengeMap.sigma 16 AspisRefine.Pinned.reply0050 = Semantic01Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 16 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits01 SemanticDigits01Rank]
  rfl

theorem SemanticDigits01Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 16 =
      some Semantic01Point := by
  rw [AspisRefine.Pinned.ordinary16_of_recorded D E H h,SemanticDigits01Value]
#print axioms SemanticDigits01Rank
#print axioms SemanticDigits01Value
#print axioms SemanticDigits01Actual
end AspisRefine.PinnedArithmetic

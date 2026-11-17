import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic09
import AspisPinnedChallenge24
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits09 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1670970354,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1832283886,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2084695798,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1122047282,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits09Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0074).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits09).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits09,AspisRefine.Pinned.reply0074,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits09Value : AspisR1.SelectedChallengeMap.sigma 24 AspisRefine.Pinned.reply0074 = Semantic09Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 24 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits09 SemanticDigits09Rank]
  rfl

theorem SemanticDigits09Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 24 =
      some Semantic09Point := by
  rw [AspisRefine.Pinned.ordinary24_of_recorded D E H h,SemanticDigits09Value]
#print axioms SemanticDigits09Rank
#print axioms SemanticDigits09Value
#print axioms SemanticDigits09Actual
end AspisRefine.PinnedArithmetic

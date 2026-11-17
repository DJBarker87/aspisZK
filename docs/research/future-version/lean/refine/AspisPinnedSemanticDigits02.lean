import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic02
import AspisPinnedChallenge17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits02 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1756230971,by norm_num [AspisCircleGroupOrder.P]⟩,⟨177006750,by norm_num [AspisCircleGroupOrder.P]⟩,⟨257661079,by norm_num [AspisCircleGroupOrder.P]⟩,⟨406702892,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits02Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0053).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits02).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits02,AspisRefine.Pinned.reply0053,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits02Value : AspisR1.SelectedChallengeMap.sigma 17 AspisRefine.Pinned.reply0053 = Semantic02Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 17 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits02 SemanticDigits02Rank]
  rfl

theorem SemanticDigits02Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 17 =
      some Semantic02Point := by
  rw [AspisRefine.Pinned.ordinary17_of_recorded D E H h,SemanticDigits02Value]
#print axioms SemanticDigits02Rank
#print axioms SemanticDigits02Value
#print axioms SemanticDigits02Actual
end AspisRefine.PinnedArithmetic

import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic06
import AspisPinnedChallenge21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits06 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨44443108,by norm_num [AspisCircleGroupOrder.P]⟩,⟨29757077,by norm_num [AspisCircleGroupOrder.P]⟩,⟨446762601,by norm_num [AspisCircleGroupOrder.P]⟩,⟨38768132,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits06Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0065).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits06).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits06,AspisRefine.Pinned.reply0065,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits06Value : AspisR1.SelectedChallengeMap.sigma 21 AspisRefine.Pinned.reply0065 = Semantic06Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 21 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits06 SemanticDigits06Rank]
  rfl

theorem SemanticDigits06Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 21 =
      some Semantic06Point := by
  rw [AspisRefine.Pinned.ordinary21_of_recorded D E H h,SemanticDigits06Value]
#print axioms SemanticDigits06Rank
#print axioms SemanticDigits06Value
#print axioms SemanticDigits06Actual
end AspisRefine.PinnedArithmetic

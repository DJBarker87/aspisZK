import AspisPinnedChallengeDigits
import AspisPinnedArithmeticSemantic04
import AspisPinnedChallenge19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def SemanticDigits04 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1287379526,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1339165779,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2024972819,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1391986700,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem SemanticDigits04Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0059).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv SemanticDigits04).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,SemanticDigits04,AspisRefine.Pinned.reply0059,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem SemanticDigits04Value : AspisR1.SelectedChallengeMap.sigma 19 AspisRefine.Pinned.reply0059 = Semantic04Point := by
  rw [AspisR1.SelectedChallengeMap.semantic_row 19 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ SemanticDigits04 SemanticDigits04Rank]
  rfl

theorem SemanticDigits04Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 19 =
      some Semantic04Point := by
  rw [AspisRefine.Pinned.ordinary19_of_recorded D E H h,SemanticDigits04Value]
#print axioms SemanticDigits04Rank
#print axioms SemanticDigits04Value
#print axioms SemanticDigits04Actual
end AspisRefine.PinnedArithmetic

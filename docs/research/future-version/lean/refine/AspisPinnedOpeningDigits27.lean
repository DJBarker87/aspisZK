import AspisPinnedWideChallengeDigits
import AspisPinnedClaimedValue
import AspisPinnedChallenge27
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def OpeningDigits27 : Fin 8 → Fin AspisCircleGroupOrder.P := ![⟨1381464199,by norm_num [AspisCircleGroupOrder.P]⟩,⟨858939652,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1639812975,by norm_num [AspisCircleGroupOrder.P]⟩,⟨913586602,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2050049177,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1560322727,by norm_num [AspisCircleGroupOrder.P]⟩,⟨730557783,by norm_num [AspisCircleGroupOrder.P]⟩,⟨450446329,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem OpeningDigits27Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0084).val % (AspisCircleGroupOrder.P^8-1) + 1 =
    (finFunctionFinEquiv OpeningDigits27).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,OpeningDigits27,AspisRefine.Pinned.reply0084,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem OpeningDigits27Value : AspisR1.SelectedChallengeMap.sigma 27 AspisRefine.Pinned.reply0084 = PinnedGamma := by
  simp only [AspisR1.SelectedChallengeMap.sigma,show (27:Nat) = 27 from rfl,
    ite_true]
  rw [gamma_of_digits _ OpeningDigits27 OpeningDigits27Rank]
  rfl

theorem OpeningDigits27Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 27 =
      some PinnedGamma := by
  rw [AspisRefine.Pinned.ordinary27_of_recorded D E H h,OpeningDigits27Value]
#print axioms OpeningDigits27Rank
#print axioms OpeningDigits27Value
#print axioms OpeningDigits27Actual
end AspisRefine.PinnedArithmetic

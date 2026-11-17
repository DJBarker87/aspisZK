import AspisPinnedWideChallengeDigits
import AspisPinnedArithmeticOpening0
import AspisPinnedChallenge29
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def OpeningDigits29 : Fin 8 → Fin AspisCircleGroupOrder.P := ![⟨1361318910,by norm_num [AspisCircleGroupOrder.P]⟩,⟨364259840,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1651809092,by norm_num [AspisCircleGroupOrder.P]⟩,⟨932083656,by norm_num [AspisCircleGroupOrder.P]⟩,⟨895105837,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2013534656,by norm_num [AspisCircleGroupOrder.P]⟩,⟨171579535,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1818913953,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem OpeningDigits29Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0090).val % AspisCircleGroupOrder.P^8 =
    (finFunctionFinEquiv OpeningDigits29).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,OpeningDigits29,AspisRefine.Pinned.reply0090,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem OpeningDigits29Value : AspisR1.SelectedChallengeMap.sigma 29 AspisRefine.Pinned.reply0090 = Opening0Point := by
  rw [AspisR1.SelectedChallengeMap.sigma,ite_eq_right (by omega : (29:Nat) ≠ 27),ite_eq_left (by omega : (29:Nat) = 28 ∨ 29 = 29 ∨ 29 = 30)]
  rw [wide_of_digits _ OpeningDigits29 OpeningDigits29Rank]
  rfl

theorem OpeningDigits29Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 29 =
      some Opening0Point := by
  rw [AspisRefine.Pinned.ordinary29_of_recorded D E H h,OpeningDigits29Value]
#print axioms OpeningDigits29Rank
#print axioms OpeningDigits29Value
#print axioms OpeningDigits29Actual
end AspisRefine.PinnedArithmetic

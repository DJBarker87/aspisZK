import AspisPinnedWideChallengeDigits
import AspisPinnedArithmeticOpening1
import AspisPinnedChallenge30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def OpeningDigits30 : Fin 8 → Fin AspisCircleGroupOrder.P := ![⟨1937837481,by norm_num [AspisCircleGroupOrder.P]⟩,⟨273519656,by norm_num [AspisCircleGroupOrder.P]⟩,⟨737671663,by norm_num [AspisCircleGroupOrder.P]⟩,⟨973603676,by norm_num [AspisCircleGroupOrder.P]⟩,⟨801000388,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1355497171,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1717630063,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1991901045,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem OpeningDigits30Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0093).val % AspisCircleGroupOrder.P^8 =
    (finFunctionFinEquiv OpeningDigits30).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,OpeningDigits30,AspisRefine.Pinned.reply0093,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem OpeningDigits30Value : AspisR1.SelectedChallengeMap.sigma 30 AspisRefine.Pinned.reply0093 = Opening1Point := by
  rw [AspisR1.SelectedChallengeMap.sigma,ite_eq_right (by omega : (30:Nat) ≠ 27),ite_eq_left (by omega : (30:Nat) = 28 ∨ 30 = 29 ∨ 30 = 30)]
  rw [wide_of_digits _ OpeningDigits30 OpeningDigits30Rank]
  rfl

theorem OpeningDigits30Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 30 =
      some Opening1Point := by
  rw [AspisRefine.Pinned.ordinary30_of_recorded D E H h,OpeningDigits30Value]
#print axioms OpeningDigits30Rank
#print axioms OpeningDigits30Value
#print axioms OpeningDigits30Actual
end AspisRefine.PinnedArithmetic

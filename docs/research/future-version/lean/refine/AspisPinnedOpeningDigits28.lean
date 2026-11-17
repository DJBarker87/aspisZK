import AspisPinnedWideChallengeDigits
import AspisPinnedClaimedValue
import AspisPinnedChallenge28
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def OpeningDigits28 : Fin 8 → Fin AspisCircleGroupOrder.P := ![⟨275474810,by norm_num [AspisCircleGroupOrder.P]⟩,⟨742230543,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1018283652,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1332735673,by norm_num [AspisCircleGroupOrder.P]⟩,⟨44220908,by norm_num [AspisCircleGroupOrder.P]⟩,⟨33878285,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1347460269,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2085990710,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem OpeningDigits28Rank : (R0C.ModuloField.blockRank AspisRefine.Pinned.reply0087).val % AspisCircleGroupOrder.P^8 =
    (finFunctionFinEquiv OpeningDigits28).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,OpeningDigits28,AspisRefine.Pinned.reply0087,
    AspisRefine.Pinned.byteState,AspisRefine.Pinned.octets,AspisCircleGroupOrder.P,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

theorem OpeningDigits28Value : AspisR1.SelectedChallengeMap.sigma 28 AspisRefine.Pinned.reply0087 = PinnedKappa := by
  rw [AspisR1.SelectedChallengeMap.sigma,ite_eq_right (by omega : (28:Nat) ≠ 27),ite_eq_left (by omega : (28:Nat) = 28 ∨ 28 = 29 ∨ 28 = 30)]
  rw [wide_of_digits _ OpeningDigits28 OpeningDigits28Rank]
  rfl

theorem OpeningDigits28Actual (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State)
    (h : AspisRefine.Pinned.RecordedAgreement H) :
    AspisR1.LiteralChallengeRead.ordinaryAt (AspisRefine.Pinned.pinnedTranscript D E H 40).rounds 28 =
      some PinnedKappa := by
  rw [AspisRefine.Pinned.ordinary28_of_recorded D E H h,OpeningDigits28Value]
#print axioms OpeningDigits28Rank
#print axioms OpeningDigits28Value
#print axioms OpeningDigits28Actual
end AspisRefine.PinnedArithmetic

import Priv.P7.Contexts

noncomputable section
namespace V2.ZK.Campaign
set_option exponentiation.threshold 512
open V2.Sound.RO
open scoped V2.Sound.Concrete

theorem fieldSize : orderF = (2^31-1)^5 := by
  rw [orderF,← Nat.card_eq_fintype_card,V2.Sound.card_f,V2.Sound.p]

theorem ceiling : ⌈(radix : ℝ) / orderF⌉₊ = 2535301206359416914826800145153 := by
  rw [fieldSize,radix,Nat.ceil_eq_iff (by decide)]
  norm_num

theorem remainder : radix % orderF = 381116250383543610507298442165971595567872 := by
  rw [fieldSize,radix]
  norm_num

def exactBound (n q k p : ℕ) : ℝ :=
  min 1 (n * (((2:ℝ)^56 + 2^29 * (↑(q + 1369*k + 2^28*(p+(n-1)) : ℕ) + 1))/2^256 +
    8 * (3/2^256 + 29595/2^496) +
    24576 * (381116250383543610507298442165971595567872/2^256)^2 +
    2176 * (2535301206359416914826800145153/2^256)))

theorem exactFormula (n q k p : ℕ) :
    bound n q k p radix orderF = exactBound n q k p := by
  unfold bound charge atom oracle rejected
  rw [ceiling,remainder]
  unfold reads cap tail radix exactBound
  congr 2
  push_cast
  ring

theorem crossings :
    bound 7 (2^96) 0 0 radix orderF < dy 128 ∧
    dy 128 < bound 8 (2^96) 0 0 radix orderF ∧
    bound 61680 0 0 0 radix orderF < dy 128 ∧
    dy 128 < bound 61681 0 0 0 radix orderF := by
  simp only [exactFormula,exactBound,dy,min_lt_iff,lt_min_iff]
  norm_num

#print axioms ceiling
#print axioms remainder
#print axioms exactFormula
#print axioms crossings
end V2.ZK.Campaign

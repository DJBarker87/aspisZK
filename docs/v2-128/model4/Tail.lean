import model4.Amounts
import model4.Init
import model4.Pads
import model4.Paths
import model4.Links

noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
variable {w : Witness M} (h : covers w)
local notation "A" => ordered V2.Sound.Geom.v2Geometry w
include h

theorem occupancyOf (r i : ℕ) (hr : r = 1017 ∨ r = 1018) :
    occupancy stmt r (cell A r) i = 0 := by
  have hv : ∀ j : Fin 13, value r j.val = 0 := by rcases hr with rfl|rfl <;> decide
  have zero (c : ℕ) (hc : c < 13) : cell A r c = 0 := by
    rw [tailCell h (by omega) (by omega) (by omega),hv ⟨c,hc⟩,Nat.cast_zero,map_zero]
  unfold occupancy
  rw [show stmt.transfer = false from rfl]
  dsimp only
  rw [zero 0 (by decide),zero 1 (by decide),zero 11 (by decide),zero 12 (by decide)]
  split_ifs <;> try simp
  all_goals first | exact zero _ (by omega) | assumption

theorem sentinelOf (i : ℕ) : Pin3.sentinel (cell A 1019) i = 0 := by
  unfold Pin3.sentinel
  split_ifs
  · rw [tailCell h (by decide) (by decide) (by decide),tailCell h (by decide) (by decide) (by decide),
      ← map_mul,show (value 1019 0 : M) * value 1019 1 = 1 by decide,map_one,sub_self]
  · rw [tailCell h (by decide) (by decide) (by decide),tailCell h (by decide) (by decide) (by decide),
      ← map_mul,show (value 1019 2 : M) * value 1019 3 = 1 by decide,map_one,sub_self]
  rfl

theorem paid (r i : ℕ) (hr : r < 1024) :
    Pin3.payment stmt r (cell A r) (cell A (r+1)) (cell A (r ^^^ 12)) i = 0 := by
  unfold Pin3.payment
  split
  · subst r; exact sentinelOf h i
  unfold Payment.payment
  split
  · split
    · exact occupancyOf h _ _ (by assumption)
    split
    · exact initialOf allCertified h allInit _ _ hr (by assumption) (by assumption)
    rfl
  split
  · split
    · rename_i p
      exact paddingOf allCertified h allPads _ _ p.1 p.2.1 (by omega) p.2.2
    split
    · exact pathOf allCertified h allPaths _ _ (by assumption)
    rfl
  split
  · split
    · exact amounts h _ _ (by assumption)
    split
    · subst r; exact balance h _
    rfl
  split
  · exact digestOfRow h _ _
  exact scalarOf h _ _

#print axioms paid
end V2Model.Withdrawal

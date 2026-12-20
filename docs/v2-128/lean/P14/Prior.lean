import P14.Ratio
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) (i : Fin 8)
def priorInfo (i : Fin 8) (z : Record8) := fun j => if j < i then z j else none
def event (i : Fin 8) (E : Record8 → Prop) (z : Record8) :=
  E (priorInfo i z) ∧ (z i).isSome = true
def current (i : Fin 8) (T : Option Info → PMF Bool) (z : Record8) := T ((z i).getD none)

theorem pastEq (E : Record8 → Prop) (b d : Fin 8 → Option Info)
    (h : ∀ j, j < i → b j = d j) : event i E (stopped b) = event i E (stopped d) := by
  have same (j : Fin 8) (hj : j ≤ i) : reached b j ↔ reached d j := by
    constructor
    · intro a k hk
      rw [← h k (hk.trans_le hj)]
      exact a k hk
    · intro a k hk
      rw [h k (hk.trans_le hj)]
      exact a k hk
  have eq : priorInfo i (stopped b) = priorInfo i (stopped d) := by
    funext j
    by_cases hj : j < i
    · rw [priorInfo,priorInfo,if_pos hj,if_pos hj,stopped,stopped,propext (same j hj.le),h j hj]
    · rw [priorInfo,priorInfo,if_neg hj,if_neg hj]
  have flag : (stopped b i).isSome = (stopped d i).isSome := by
    by_cases r : reached b i
    · rw [stopped,stopped,if_pos r,if_pos ((same i le_rfl).mp r)]; rfl
    · rw [stopped,stopped,if_neg r,if_neg (mt (same i le_rfl).mpr r)]
  rw [event,event,eq,flag]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire

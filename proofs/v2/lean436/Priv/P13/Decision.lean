import Priv.P13.Outside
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
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

variable (e : Fin orderF ≃ F)
def signal : Reason ⊕ Option Trial.Pool → Reason ⊕ Bool
  | .inl r => .inl r
  | .inr y => .inr y.isSome
def decidePool (z : Trial.Pool) := signal (StrictRank.check e Trial.Domain.node z)

theorem enabledAll (x : Prefix) (ok : circles e (challenges x).1.1 ≠ none)
    (m : ℕ) : enabled e x m :=
  ⟨fun j _ => found _ _ _ _ (allReady e x ok j),fun _ => ok⟩

theorem fields (x y : Prefix) (agree : aligned e x y)
    (ok : circles e (challenges x).1.1 ≠ none) :
    (challenges x).2 = (challenges y).2 ∧
    chooseSet (challenges x).1.2 = chooseSet (challenges y).1.2 := by
  constructor
  · funext j
    have lt := ordinaryRange j
    exact agree (ordinary j) (by omega) (enabledAll e x ok _) (alwaysOpen _ _ (by omega) (by omega))
  · apply scanStable e
    intro j hj
    apply agree _ (by simp only [number]; omega) (enabledAll e x ok _)
    rw [openSlot,(squeezeSlots _ 0 0 j).2,if_pos (Fin.le_def.mp hj)]
    exact nofun

attribute [local irreducible] circles chooseSet Trial.Domain.node
theorem modelEq (x y : Trial.Pool) (same : x.2 = y.2)
    (a : circles e x.1.1 = circles e y.1.1) (b : chooseSet x.1.2 = chooseSet y.1.2) :
    Trial.model e Trial.Domain.node x = Trial.model e Trial.Domain.node y := by
  simp only [Trial.model,Trial.pointsOf,Trial.remaining,Trial.component,Trial.pairAt,a,b,same]

theorem stoppedDecision (x y : Prefix) (agree : aligned e x y) :
    decidePool e (challenges x) = decidePool e (challenges y) := by
  have a := sameCircle e x y agree
  unfold decidePool StrictRank.check
  by_cases good : circles e (challenges x).1.1 ≠ none
  · obtain ⟨same,b⟩ := fields e x y agree good
    have h : StrictRank.basis e (challenges x) = StrictRank.basis e (challenges y) := by
      simp only [propext (StrictRank.determinantTest e _),same]
    rw [modelEq e _ _ same a b,h]
    dsimp only
    split_ifs <;> rfl
  · have z := not_not.mp good
    have l : (Trial.model e Trial.Domain.node (challenges x)).circle = none := z
    have r : (Trial.model e Trial.Domain.node (challenges y)).circle = none := a.symm.trans z
    simp only [l,r,if_true]

#print axioms enabledAll
#print axioms fields
#print axioms modelEq
#print axioms stoppedDecision
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire

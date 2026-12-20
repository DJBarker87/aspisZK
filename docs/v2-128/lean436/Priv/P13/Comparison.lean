import Priv.P13.Decision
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
def raw (x : AllWords) : Prefix := fun k => x (hashAt (0,k))

theorem fromLabels (l : Log) (w : Coins) (x : AllWords) (n : ℕ)
    (ok : w.ok 0 = true) (big : ∀ j, rank j < n)
    (law : labels e w x l n) : signal (verdict e l 0) = decidePool e (challenges (raw x)) := by
  apply stoppedDecision
  intro j hj g on
  exact law (call j) (big _)
    (le_of_not_gt fun t => (not_lt.mpr (show j ≤ (220 : Fin 245) from hj))
      ((earlierCall _ _).mp t)) ⟨ok,g,fun _ => on⟩

def onlineAt (R : Finset Bytes) (c : Request) (h : Store) (w : Coins) (m : ℕ)
    (p : Fin m → Event) (y : Labels m radix) :=
  signal (verdict e (replaySlots R e c w m p (fun _ => none) h y).1 0)

attribute [local irreducible] replaySlots verdict
theorem sameDecision (R : Finset Bytes) (c : Request) (h : Store) (w : Coins) (x : AllWords)
    (m : ℕ) (p : Fin m → Event) (clocked : ∀ j, rank (p j) = j.val) (big : ∀ j, rank j < m)
    (ok : w.ok 0 = true) (salt : salts w x) (inj : Function.Injective x)
    (all : complete R) (free : clearAt x h 0) :
    onlineAt e R c h w m p (fun j => x (Online.slot (p j))) = decidePool e (challenges (raw x)) := by
  have law := replay R e w x c m p (fun _ => none) h 0
    (fun k => by rw [clocked,zero_add]) salt inj all (fun j lt => False.elim (Nat.not_lt_zero _ lt)) free
  rw [zero_add] at law
  exact fromLabels e _ w x _ ok big law

def salted (w : Coins) (x : AllWords) := privateCoins (x ∘ treeSlot) w
def reading (R : Finset Bytes) (c : Request) (h : Store) (w : Coins) (x : AllWords) :=
  onlineAt e R c h (salted w x) _ order.symm (x ∘ reserve)

attribute [local irreducible] onlineAt
theorem compareFirst (R : Finset Bytes) (c : Request) (h : Store) (w : Coins) (x : AllWords)
    (ok : w.ok 0 = true) (inj : Function.Injective x) (all : complete R) (free : clearAt x h 0) :
    reading e R c h w x = decidePool e (challenges (raw x)) :=
  sameDecision e R c h (salted w x) x _ order.symm
    (fun k => by rw [rank,Equiv.apply_symm_apply]) (fun j => (order j).isLt)
    ok (fun _ _ => rfl) inj all free

#print axioms fromLabels
#print axioms sameDecision
#print axioms compareFirst
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire

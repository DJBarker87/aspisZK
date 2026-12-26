import Priv.P13.Comparison
import Priv.P12.Hashed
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

variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (h : Store) (w : Coins)
local notation "μ" => uniformOfFintype AllWords

def hashedTrial :=
  (μ).bind fun x =>
    (hashed R e (salted w x) c h _ order.symm).map (fun a => signal (a 0).2)
def poolTrial := (uniformOfFintype Trial.Pool).map (decidePool e)

attribute [local irreducible] fill replaySlots
theorem tableLaw (m : ℕ) (p : Fin m → Event) :
    (hashed R e w c h m p).map (fun a => signal (a 0).2) =
      (uniformOfFintype (Labels m radix)).bind (fun y => PMF.pure (onlineAt e R c h w m p y)) := by
  let k := fun l (_ : Bytes → Digest) => PMF.pure (signal (verdict e l 0))
  rw [hashed,PMF.map_bind]
  simp only [PMF.pure_map,decisions]
  rw [defer R e c w k m p _ h]
  simp only [k,PMF.bind_const,onlineAt]

theorem independentSalts (x y : AllWords) (same : ∀ j, j ∉ Set.range reserve → x j = y j) :
    salted w x = salted w y := by
  have eq (u : Tree) (j : Leaf) : x (treeSlot (u,.inl j)) = y (treeSlot (u,.inl j)) := by
    apply same
    rintro ⟨i,hi⟩
    have h₁ := (exactSlots _).mpr ⟨order.symm i,hi⟩
    simp [savedSlot,treeSlot,Schedule.prior,out,hashAt] at h₁
  simp only [salted,privateCoins,Function.comp_apply,eq]

attribute [local irreducible] onlineAt hashed
theorem realLaw :
    hashedTrial e R c h w = (μ).bind (fun x => PMF.pure (reading e R c h w x)) := by
  simp only [hashedTrial,tableLaw,reading]
  exact separate reserve Online.injective (salted w) (independentSalts w)
    (fun z y => PMF.pure (onlineAt e R c h z _ order.symm y))

theorem rawLaw : ((μ).bind fun x => PMF.pure (decidePool e (challenges (raw x)))) = poolTrial e := by
  let f := fun j => hashAt (0,number j)
  have inj : Function.Injective f := by
    intro i j eq
    exact numberInj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj
      (Sum.inr.inj (Schedule.address.injective eq)))))).2
  let k := fun x => PMF.pure (decidePool e (parts x).1)
  refine (projection f inj k).trans ?_
  rw [split parts]
  simp only [k,Equiv.apply_symm_apply,PMF.bind_const]
  rfl

#print axioms tableLaw
#print axioms independentSalts
#print axioms realLaw
#print axioms rawLaw
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire

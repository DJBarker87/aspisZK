import Priv.P11.Cache

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Hybrid Hybrid.Lazy Forest Observer PrivateDraws
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

variable (e : Fin orderF ≃ Sound.F)

def usable (u : Expansion) : Prop :=
  let t := Forest.tapes u
  (∀ j, (baseWord (t.1 j)).isSome) ∧ (∀ j, (baseWord (t.2.1 j)).isSome) ∧
    ∀ j, (pairRead e (t.2.2 j)).isSome

def supply (t : Bundle) (i : Fin 8) :=
  ((t i).2.1,if ((t i).1 1 ≠ 0 ∧ (t i).1 2 ≠ 0 ∧ (t i).1 3 ≠ 0 ∧ usable e (t i).2.1) then true else false)

def material (t : Bundle) : Coins :=
  ⟨fun i => (supply e t i).1, fun i => (supply e t i).2, fun _ _ => 0⟩

theorem sanitised (t : Bundle) (h : ∀ i j, (t i).1 j ≠ 0) :
    material e t = material e (sanitise t) := by
  have h1 : supply e t = supply e (sanitise t) := by
    funext i
    simp [supply,sanitise,h,show (1 : Digest) ≠ 0 by decide]

  unfold material
  rw [h1]

def privateCoins (f : ForestTape) (t : Coins) : Coins :=
  {t with salt := fun u j => f (u,.inl j)}

/-- No scheduled public slot is evaluated by the private program. -/
def draw (p : Forest.Derivation.Public) (d : Digest) :=
  batch p d (fun _ _ _ => 0) (fun _ => ⟨[],[],fun _ => 0,0⟩)
    (material e) privateCoins (sanitised e)

theorem unused (p : Forest.Derivation.Public) (d : Digest) (x : AllWords) (j : Event) :
    (draw e p d).input (slot j) x = none := by
  have h := (exactSlots (slot j)).mpr ⟨j,rfl⟩
  simp only [draw,batch,privatePart,if_pos h]

def freshCoins :=
  ((uniformOfFintype Bundle).map (material e)).bind fun z =>
    (uniformOfFintype ForestTape).bind fun y => PMF.pure (privateCoins y z)

theorem drawLaw (p : Forest.Derivation.Public) (d : Digest) :
    (uniformOfFintype AllWords).map (draw e p d).emit = freshCoins e :=
  Schedule.joint (material e) (fun y z => PMF.pure (privateCoins y z))

#print axioms material
#print axioms sanitised
#print axioms unused
#print axioms drawLaw
end V2.ZK.Campaign.Seeded.Online

import Priv.P12.Guard
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Hybrid Hybrid.Lazy Sound.RO Sound.RO.Exchange Deferred
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (R : Finset Bytes) (e : Fin orderF ≃ Sound.F) (w : Coins)
  (c d : Request) (h g : Store) (m : ℕ) (p : Fin m → Event)

def decisions (l : Log) := fun i => (decide (live e w l i),verdict e l i)

/-- Sample a single function before computing the commitments, and read
every subsequent challenge from that same function. -/
def hashed :=
  (uniformOfFintype (Table R)).bind fun t =>
    PMF.pure (decisions e w (fill e c w (Deferred.oracle R h t) m p (fun _ => none)))

def collisions := avg (uniformOfFintype (Words m)) fun y =>
  if clean R e w c m p (fun _ => none) h y ∧ clean R e w d m p (fun _ => none) g y
  then 0 else 1

attribute [local irreducible] fill replaySlots clean
theorem coupled :
    Close (hashed R e w c h m p) (hashed R e w d g m p) (collisions R e w c d h g m p) := by
  let k := fun l (_ : Bytes → Digest) => PMF.pure (decisions e w l)
  rw [hashed,hashed,defer R e c w k m p _ h,defer R e d w k m p _ g]
  simp only [k,bind_const]
  apply mixture
  intro y
  split
  next ok =>
    have eq : decisions e w (replaySlots R e c w m p (fun _ => none) h y).1 =
        decisions e w (replaySlots R e d w m p (fun _ => none) g y).1 := by
      funext i
      obtain ⟨a,b⟩ := guard R e w c d m p h g y ok.1 ok.2 i
      simp only [decisions,a,b]
    rw [eq]
    exact Close.same _
  next => exact Close.one _ _

theorem hashedGuard :
    Close (hashed R e w c h (8*widthAttempt) order.symm)
      (hashed R e w d g (8*widthAttempt) order.symm)
      (collisions R e w c d h g (8*widthAttempt) order.symm) :=
  coupled R e w c d h g _ order.symm

#print axioms decisions
#print axioms coupled
#print axioms hashedGuard
end V2.ZK.Campaign.Seeded.Online

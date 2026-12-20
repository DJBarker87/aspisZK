import P13.Retention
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

variable (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request)
    (i : Fin 8) (j : Inactive)
attribute [local irreducible] replaySlots finish order
theorem keptAt (w : Coins) (m : ℕ) (p : Fin m → Event) (h : Store) (y : Labels m radix)
    (clocked : ∀ k, (order (p k)).val = k.val) (enough : (order (top i)).val < m)
    (s : Sound.Sample) (paths : Log)
    (ok : (wholeAt R e c w m p (fun _ => none) h y).1 = .published i s paths)
    (yes : (paths (top i)).isSome = true) :
    (wholeAt R e c w m p (fun _ => none) h y).2 (parked w i j) ≠ none := by
  simp only [wholeAt] at ok ⊢
  intro miss
  exact usedTree e w i _ s paths ok yes
    (skipped R e c w i j m p (fun _ => none) h y 0
      (fun k => by rw [clocked,zero_add]) (by rw [zero_add]; exact enough)
      (fun a => False.elim (Nat.not_lt_zero _ a)) (fun _ => rfl) miss)

attribute [local irreducible] wholeAt
theorem stored (h : Store) (x : AllWords) (s : Sound.Sample) (paths : Log)
    (ok : (runPayment R e c h x).1 = .published i s paths)
    (yes : (paths (top i)).isSome = true) :
    (runPayment R e c h x).2 (blank (x (saltSlot i j))) ≠ none := by
  have salt : blank (x (saltSlot i j)) = parked (coinsAt e x) i j := rfl
  simp only [runPayment,whole,salt] at ok ⊢
  exact keptAt R e c i j (coinsAt e x) _ order.symm h (x ∘ reserve)
    (fun k => by rw [Equiv.apply_symm_apply]) (Fin.isLt _) s paths ok yes
#print axioms keptAt
#print axioms stored
end V2.ZK.Campaign.Seeded.Online.Wire

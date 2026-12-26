import P14.Limit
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


open TrialHash
variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (w : Coins) (j : Inactive)
def recorded (l : Log) (r : ℕ) :=
  time (bottom 0 j) < r → active e w l (bottom 0 j) →
    ∃ d, l (bottom 0 j) = some (parked w 0 j,d)

attribute [local irreducible] next
theorem issued (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m)
    (r : ℕ) (clocked : ∀ k, time (p k) = r+k.val) (old : recorded e w j l r) :
    recorded e w j (replaySlots R e c w m p l h y).1 (r+m) := by
  induction m generalizing r l h with
  | zero => exact old
  | succ m ih =>
    rw [replaySlots,show r+(m+1) = r+1+m by omega]
    have now : time (p 0) = r := by simpa using clocked 0
    apply ih _ _ _ _ _ (fun k => by rw [Fin.tail,clocked,Fin.val_succ]; omega)
    intro lt a
    have before : active e w l (bottom 0 j) := by
      refine stable _ _ _ _ _ ?_ a
      intro z hz
      exact (Function.update_of_ne (show z ≠ p 0 by rintro rfl; omega) _ _).symm
    by_cases eq : bottom 0 j = p 0
    · rw [record,← eq,Function.update_self,paddingKey e c w 0 j l before.1]
      exact ⟨_,rfl⟩
    · rw [record,Function.update_of_ne eq]
      exact old (by
        have ne : time (bottom 0 j) ≠ time (p 0) := fun he => eq (order.injective (Fin.ext he))
        omega) before

attribute [local irreducible] replaySlots
theorem issuedHit (h : Store) (b : Bucket) (x : AllWords) (a : hit e R c h b x) :
    let l := (replaySlots R e c (coinsAt e x) _ order.symm (fun _ => none) h (x ∘ reserve)).1
    ∃ j k d, (∀ s, ¬disclose 0 s (bottom 0 j)) ∧
      l (bottom 0 j) = some (query b k,d) := by
  intro l
  obtain ⟨first,j,k,eq⟩ := a
  change firstProof (serialise (finish e (coinsAt e x) l)) = true at first
  rw [firstResult] at first
  have on : active e (coinsAt e x) l (bottom 0 j) :=
    ⟨caseOfSuccess e _ _ first,fun t => False.elim (Bool.false_ne_true t)⟩
  have recd := issued e R c (coinsAt e x) j _ order.symm (fun _ => none) h (x ∘ reserve) 0
    (fun k => by rw [time,Equiv.apply_symm_apply,zero_add]) (fun a => False.elim (Nat.not_lt_zero _ a))
  obtain ⟨d,hd⟩ := recd (by rw [zero_add]; exact Fin.isLt _) on
  exact ⟨j,k,d,privateLeaf j,by rw [eq]; exact hd⟩

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire

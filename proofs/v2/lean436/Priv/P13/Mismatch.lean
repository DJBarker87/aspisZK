import Priv.P13.Saved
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

theorem half {A : Type} [Fintype A] [Nonempty A] (bad : A → Prop) (swap : Equiv.Perm A)
    (hit : ∀ a, bad a ∨ bad (swap a)) : 1/2 ≤ chance (uniformOfFintype A) bad := by
  let p := uniformOfFintype A
  let f := fun a => if bad a then (1:ℝ) else 0
  have same : avg p (fun a => f (swap a)) = avg p f := by
    simp only [p,avg,uniformOfFintype_apply]
    exact Equiv.sum_comp swap (fun x => ((↑(Fintype.card A) : ENNReal)⁻¹).toReal * f x)
  have h : avg p (fun _ => 1) ≤ avg p (fun a => f a + f (swap a)) := by
    apply meanMono
    intro a
    have := hit a
    unfold f
    split_ifs <;> first | norm_num; done | tauto
  rw [constantMean,show avg p (fun a => f a + f (swap a)) =
    avg p f + avg p (fun a => f (swap a)) by simp only [avg,mul_add,Finset.sum_add_distrib],same] at h
  change 1/2 ≤ avg p f
  linarith only [h]

variable {n r : ℕ} {V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
  {a : Online.Input} (w : Witness a) (h : Store) (x : AllWords)
  (t : Outcome → Calls V n r)

def visited (e : Fin orderF ≃ F) (c : Calls V n r) (k : Bytes) : Prop :=
  ∀ y f, ∃ j, Secret.keys (compile e c) y f j = k

local notation "out" => report e (renderPayment e a) w x
local notation "exec" => runPayment R e (request w) h x
attribute [local irreducible] runPayment report
theorem mismatch (k : Bytes) (mem : k ∈ R) (read : visited e (t out) k)
    (fresh : publish h out k = none) (kept : (exec).1 = out → (exec).2 k ≠ none) :
    1/2 ≤ chance (uniformOfFintype (Future R n))
      (exposure R e w (renderPayment e a) t h x) := by
  let swap : Equiv.Perm (Future R n) :=
    Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.addRight (1 : Digest))) (Equiv.refl _)
  apply half _ swap
  intro b
  by_cases eq : (exec).1 = out
  · obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (kept eq)
    have step (u : Future R n) (ne : d ≠ u.1 ⟨k,mem⟩) :
        exposure R e w (renderPayment e a) t h x u := by
      obtain ⟨j,hj⟩ := read u.2 (Deferred.oracle R (publish h out) u.1)
      right
      refine ⟨j,?_⟩
      dsimp only
      rw [hj]
      simpa only [Deferred.oracle,hd,fresh,Option.getD_some,Option.getD_none,dif_pos mem] using ne
    by_cases neq : d ≠ b.1 ⟨k,mem⟩
    · exact .inl (step b neq)
    · right
      apply step
      change d ≠ b.1 ⟨k,mem⟩ + 1
      rw [not_not.mp neq]
      intro bad
      have : (1 : Digest) = 0 := add_left_cancel (bad.symm.trans (add_zero _).symm)
      exact (by decide : (1 : Digest) ≠ 0) this
  · exact .inl (.inl eq)
#print axioms half
#print axioms mismatch
end V2.ZK.Campaign.Seeded.Online.Wire

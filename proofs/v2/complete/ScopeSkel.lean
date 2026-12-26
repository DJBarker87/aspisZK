import FillBirthday

/-!
# Scope depends only on the skeleton of a call tree (`ScopeSkel`)

Two `Online.Calls` trees with the same requests and the same shape (differing only in the
`done` views) compile to games with equal key scope. Used to place the keys of the
collision-flag tree inside the table of `freshTable`.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.MultiRho3
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem mem_gather' {A : Type} [Fintype A] (f : A → Finset Bytes) (x : Bytes) :
    x ∈ gather f ↔ ∃ j, x ∈ f j := by
  unfold gather
  simp [Finset.mem_biUnion]

attribute [local irreducible] gather

theorem gather_mono {A : Type} [Fintype A] (f g : A → Finset Bytes) (h : ∀ j, f j ⊆ g j) :
    gather f ⊆ gather g := by
  intro x hx
  obtain ⟨j, hj⟩ := (mem_gather' f x).mp hx
  exact (mem_gather' g x).mpr ⟨j, h j hj⟩

theorem scope_mpr {V : Type} {n a b : ℕ} (pf : a = b) (g : Game V n b) :
    scope (Eq.mpr (congrArg (fun x => Game V n x) pf) g) = scope g := by
  subst pf; rfl

theorem scope_ask_eq {V : Type} {n r : ℕ} (k : Bytes) (t : Digest → Game V n r) :
    scope (.ask k t : Game V n (r+1)) = insert k (gather fun z => scope (t z)) := rfl

theorem scope_pay_eq {V : Type} {n r : ℕ} (b : Hybrid.Lazy.Secret.Batch Bytes Coins radix internal Group)
    (sim : PMF Coins) (law) (t : Coins → Game V n r) :
    scope (Hybrid.Lazy.Secret.Play.pay b sim law t : Game V (n+1) r) =
      gather fun w : AllWords => (gather fun i => {(b.input i w).getD []}) ∪ scope (t (b.emit w)) := rfl

theorem scope_drive_mono (e : Fin orderF ≃ Sound.F) (c : Request) (a : Coins) {V V' : Type} {n r n' r' : ℕ}
    (cont : Log → Game V n r) (cont' : Log → Game V' n' r') (h : ∀ l, scope (cont l) ⊆ scope (cont' l)) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      scope (drive e c a cont m p l) ⊆ scope (drive e c a cont' m p l) := by
  intro m
  induction m with
  | zero => intro p l; exact h l
  | succ m ih =>
    intro p l
    rw [show drive e c a cont (m+1) p l = (.ask _ _ : Game V n (r+m+1)) from rfl,
      show drive e c a cont' (m+1) p l = (.ask _ _ : Game V' n' (r'+m+1)) from rfl,
      scope_ask_eq, scope_ask_eq]
    exact Finset.insert_subset_insert _ (gather_mono _ _ fun z => ih _ _)

theorem scope_issue_mono (e : Fin orderF ≃ Sound.F) (c : Request) (a : Coins) {V V' : Type} {n r : ℕ}
    (k : Outcome → Game V n r) (k' : Outcome → Game V' n r) (h : ∀ y, scope (k y) ⊆ scope (k' y)) :
    scope (Online.issue e a c k) ⊆ scope (Online.issue e a c k') :=
  by
    unfold Online.issue
    exact scope_drive_mono e c a (fun log => k (finish e a log)) (fun log => k' (finish e a log))
      (fun l => h _) (8 * widthAttempt) _ _

/-- Same requests and shape; the `done` views may differ. -/
inductive Skel {V₁ V₂ : Type} : ∀ {n r : ℕ}, Calls V₁ n r → Calls V₂ n r → Prop
  | done {v₁ : PMF V₁} {v₂ : PMF V₂} : Skel (.done v₁) (.done v₂)
  | ask {n r : ℕ} {b : Bytes} {t₁ : Digest → Calls V₁ n r} {t₂ : Digest → Calls V₂ n r}
      (h : ∀ z, Skel (t₁ z) (t₂ z)) : Skel (.ask b t₁) (.ask b t₂)
  | pay {n r : ℕ} {c : Request} {t₁ : Outcome → Calls V₁ n r} {t₂ : Outcome → Calls V₂ n r}
      (h : ∀ y, Skel (t₁ y) (t₂ y)) : Skel (.pay c t₁) (.pay c t₂)

theorem scope_compileWith_skel (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    {V₁ V₂ : Type} {n r : ℕ} {t₁ : Calls V₁ n r} {t₂ : Calls V₂ n r} (hs : Skel t₁ t₂) :
    scope (compileWith π e t₁) ⊆ scope (compileWith π e t₂) := by
  induction hs with
  | done => intro x hx; simpa [compileWith, scope] using hx
  | @ask n r b t₁ t₂ h ih =>
    unfold compileWith
    rw [scope_mpr, scope_mpr]
    rotate_left
    · unfold Online.charge; omega
    · unfold Online.charge; omega
    rw [scope_ask_eq, scope_ask_eq]
    exact Finset.insert_subset_insert _ (gather_mono _ _ ih)
  | @pay n r c t₁ t₂ h ih =>
    unfold compileWith
    rw [scope_mpr, scope_mpr]
    rotate_left
    · exact Online.single n r
    · exact Online.single n r
    rw [scope_ask_eq, scope_ask_eq]
    refine Finset.insert_subset_insert _ (gather_mono _ _ fun u => ?_)
    rw [scope_pay_eq, scope_pay_eq]
    refine gather_mono _ _ fun w => Finset.union_subset_union (Finset.Subset.refl _) ?_
    exact scope_issue_mono (n := n) (r := Online.charge n r) e c _ (fun y => compileWith π e (t₁ y)) (fun y => compileWith π e (t₂ y)) ih

end V2.Complete

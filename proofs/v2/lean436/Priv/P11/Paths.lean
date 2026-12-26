import Priv.P11.Draw

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def location (t : Fin 3) (u : Line₁) :=
  if t = 2 then u.1.val else (Exchange.line u).val

/-- In a one-based binary heap the ancestor at height d has index
(N + location) / 2^d. A parent key includes both child digests. -/
def disclose (i : Fin 8) (s : Sound.Sample) : Event → Prop
  | .inr (j,_) => j = i
  | .inl ((j,t),v) => j = i ∧ ∃ u ∈ s.val, ∃ d : Fin 22,
      (N + location t u) / 2^d.val = v.val+1

def release (l : Log) (i : Fin 8) (s : Sound.Sample) : Log :=
  fun j => if disclose i s j then l j else none

inductive Outcome where
  | failedSeed | failedScan | exhausted
  | published (i : Fin 8) (s : Sound.Sample) (paths : Log)

variable (e : Fin orderF ≃ F) (w : Coins) (l : Log)

def conclude (i : Fin 8) : Outcome :=
  match chooseSet (challenges (replies l i)).1.2 with
  | none => .failedScan
  | some s => .published i s (release l i s)

def finish : Outcome :=
  if ok : ∃ i, live e w l i ∧ verdict e l i = .inr (some (challenges (replies l i))) then
    conclude l ok.choose
  else if ∃ i, live e w l i ∧ verdict e l i = .inr none then .failedScan
  else if ∀ i, w.ok i = true then .exhausted else .failedSeed

def Consistent {a : ℕ} (h : CacheAt a) : Outcome → Prop
  | .published i s paths => Retains h paths ∧ ∀ j, ¬disclose i s j → paths j = none
  | _ => True

theorem published {a : ℕ} {h : CacheAt a} (hl : Retains h l) :
    Consistent h (finish e w l) := by
  unfold finish
  split
  · unfold conclude
    split
    · trivial
    · constructor
      · intro j k v hj
        unfold release at hj
        split at hj
        · exact hl _ _ _ hj
        · contradiction
      · intro j hj
        exact if_neg hj
  · split_ifs <;> trivial

variable {View : Type} {n r : ℕ}
def issue (c : Request) (t : Outcome → Game View n r) : Game View n (r+8*widthAttempt) :=
  drive e c w (fun log => t (finish e w log)) _ order.symm (fun _ => none)

theorem retained {a : ℕ} (h : CacheAt a) (c : Request) (t : Outcome → Game View n r) :
    ∃ (a' : ℕ) (h' : CacheAt a') (y : Outcome),
      Consistent h' y ∧ (∀ u z, Kept h u z → Kept h' u z) ∧
      Secret.real [] (issue e w c t) h = Secret.real [] (t y) h' := by
  obtain ⟨b,h',ok,past,eq⟩ := recorded h e c w (fun log => t (finish e w log))
    _ order.symm (fun _ => none) (by intro _ _ _ hh; contradiction)
  exact ⟨b,h',_,published e w _ ok,past,eq⟩

#print axioms disclose
#print axioms finish
#print axioms published
#print axioms retained
end V2.ZK.Campaign.Seeded.Online

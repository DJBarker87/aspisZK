import ExplicitVerifier

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format f5w24_verify f5w24_one_tx
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Reads := List (Parts × Block)

/-- Chronological reads. A prefix may end inside either operand of a bind
or during any iteration. Responses may even disagree on repeated keys. -/
inductive Trail : {α : Type} → Program α → Reads → Option α → Prop where
  | stop {α} (p : Program α) : Trail p [] none
  | silent {α} (a : α) : Trail (.silent (.ok a)) [] (some a)
  | hash (p : Parts) (b : Block) : Trail (.digest p) [(p,b)] (some b)
  | left {α β} {x : Program α} {f : α → Program β} {l} :
      Trail x l none → Trail (.seq x f) l none
  | seq {α β} {x : Program α} {f : α → Program β} {l r a o} :
      Trail x l (some a) → Trail (f a) r o → Trail (.seq x f) (l ++ r) o
  | cut {α β} {f : α → Program (ControlFlow α β)} {a l} :
      Trail (f a) l none → Trail (.iter f a) l none
  | done {α β} {f : α → Program (ControlFlow α β)} {a b l} :
      Trail (f a) l (some (.done b)) → Trail (.iter f a) l (some b)
  | cont {α β} {f : α → Program (ControlFlow α β)} {a a' l r o} :
      Trail (f a) l (some (.cont a')) → Trail (.iter f a') r o →
      Trail (.iter f a) (l ++ r) o

variable {α β : Type} {n m : ℕ} {P : α → ℕ → Prop} {Q : β → ℕ → Prop}

/-- On return the continuation may spend the unused balance or discard it. -/
def Pays (x : Program α) (n : ℕ) (P : α → ℕ → Prop) :=
  ∀ ⦃l o⦄, Trail x l o → l.length ≤ n ∧
    ∀ a, o = some a → ∃ r, l.length + r ≤ n ∧ P a r

def Cost (x : Program α) (n : ℕ) := Pays x n (fun _ _ => True)

theorem seq {x : Program α} {f : α → Program β}
    (h : Pays x n (fun a r => Pays (f a) r Q)) : Pays (.seq x f) n Q := by
  intro l o t
  cases t with
  | stop => simp
  | left t => exact ⟨(h t).1, by simp⟩
  | seq first last =>
    obtain ⟨r,hr,hx⟩ := (h first).2 _ rfl
    obtain ⟨hl,hp⟩ := hx last
    rw [List.length_append]
    refine ⟨by omega, fun a ha => ?_⟩
    obtain ⟨s, hs, hp⟩ := hp a ha
    exact ⟨s, by omega, hp⟩

theorem skip {x : Result α} (h : ∀ a, x = .ok a → P a n) :
    Pays (.silent x) n P := by
  intro l o t
  cases t with
  | stop => simp
  | silent a =>
    refine ⟨Nat.zero_le _, ?_⟩
    rintro _ ⟨⟩
    exact ⟨n, by simp, h _ rfl⟩

theorem ret {a : α} (h : P a n) : Pays (.silent (.ok a)) n P := by
  apply skip
  intro b e
  have : a = b := by simpa using e
  exact this ▸ h

theorem pay {p : Parts} {post : Block → ℕ → Prop}
    (hn : 1 ≤ n) (h : ∀ b, post b (n-1)) : Pays (.digest p) n post := by
  intro l o t
  cases t with
  | stop => simp
  | hash p b =>
    refine ⟨hn, ?_⟩
    rintro _ ⟨⟩
    exact ⟨n-1, by simp only [List.length_cons,List.length_nil]; omega, h b⟩

theorem spend {x : Program α} (c : Cost x m) (hn : m ≤ n)
    (h : ∀ a, P a (n-m)) : Pays x n P := by
  intro l o t
  have := (c t).1
  exact ⟨by omega, fun a _ => ⟨_, by omega, h a⟩⟩

def step (I : α → ℕ → Prop) (Q : β → ℕ → Prop) : ControlFlow α β → ℕ → Prop
  | .cont a => I a
  | .done b => Q b

theorem iterate {f : α → Program (ControlFlow α β)} {a : α}
    (I : α → ℕ → Prop) (init : I a n)
    (body : ∀ s k, I s k → Pays (f s) k (step I Q)) :
    Pays (.iter f a) n Q := by
  intro l o t
  generalize eq : Program.iter f a = x at t
  induction t generalizing a n with
  | stop => simp
  | silent | hash | left | seq => cases eq
  | cut ht _ =>
    cases eq
    exact ⟨(body _ _ init ht).1, by simp⟩
  | done ht _ =>
    cases eq
    refine ⟨(body _ _ init ht).1, ?_⟩
    rintro _ ⟨⟩
    exact (body _ _ init ht).2 _ rfl
  | cont ht _ _ ih =>
    cases eq
    obtain ⟨r,hr,hi⟩ := (body _ _ init ht).2 _ rfl
    obtain ⟨hl,hp⟩ := ih hi body rfl
    rw [List.length_append]
    refine ⟨by omega, fun b hb => ?_⟩
    obtain ⟨s,hs,hq⟩ := hp _ hb
    exact ⟨s,by omega,hq⟩

#print axioms iterate
end
end V2.Campaign.Meter

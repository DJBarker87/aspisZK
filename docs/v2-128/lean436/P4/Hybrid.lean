import ZK.Composition
import Sound.Sampler

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid
open PMF

variable {U n a q : ℕ} {P State View : Type}

abbrev Labels (n U : ℕ) := Fin n → Fin U
abbrev Visible (n U : ℕ) := Fin n → Option (Fin U)
abbrev Key (U : ℕ) (P : Type) := Fin U × P

/-- The first field is a uniform label. The suffix can include the
public payload. The background table and the observer's initial coins
may be fixed by an outer mixture. -/
structure Session (U n a q : ℕ) (P State View : Type) where
  hide : Fin n → Bool
  prior : Fin a → Key U P
  base : Key U P → Fin U
  suffix : Visible n U → Fin n → P
  value : Visible n U → Fin n → Fin U
  initial : Visible n U → State
  ask : State → Key U P
  update : State → Fin U → State
  finish : State → PMF View
  conflict : PMF View

variable (s : Session U n a q P State View)

def showLabels (x : Labels n U) : Visible n U :=
  fun i => if s.hide i then none else some (x i)

def table (v : Visible n U) (k : Key U P) :=
  if h : ∃ i, v i = some k.1 ∧ s.suffix v i = k.2 then
    s.value v (Classical.choose h)
  else s.base k

/-- Extend the retained table by the erased entries on hidden keys. -/
def privateTable (x : Labels n U) (k : Key U P) :=
  if h : ∃ i, s.hide i ∧ x i = k.1 ∧ s.suffix (showLabels s x) i = k.2 then
    s.value (showLabels s x) (Classical.choose h)
  else table s (showLabels s x) k

def walk (H : Key U P → Fin U) (v : Visible n U) : ℕ → State
  | 0 => s.initial v
  | j+1 => let r := walk H v j
           s.update r (H (s.ask r))

def query (v : Visible n U) (j : Fin q) :=
  (s.ask (walk s (table s v) v j.val)).1

def clash (v : Visible n U) :=
  (∃ i j y, i ≠ j ∧ v i = some y ∧ v j = some y) ∨
    ∃ i j, v i = some (s.prior j).1

def erased (x : Labels n U) :=
  s.finish (walk s (table s (showLabels s x)) (showLabels s x) q)

def full (x : Labels n U) :=
  if clash s (fun i => some (x i)) then s.conflict
  else s.finish (walk s (privateTable s x) (showLabels s x) q)

def programmed (x : Labels n U) :=
  if clash s (showLabels s x) then s.conflict else erased s x

abbrev Site (n a q : ℕ) := Fin n × (Fin n ⊕ Fin a ⊕ Fin q)

def hit (r : Site n a q) (x : Labels n U) : Prop :=
  match r.2 with
  | .inl j => r.1 ≠ j ∧ x r.1 = x j
  | .inr (.inl j) => x r.1 = (s.prior j).1
  | .inr (.inr j) => s.hide r.1 ∧ x r.1 = query s (showLabels s x) j

theorem agreement (x : Labels n U) (clean : ∀ r, ¬hit s r x) :
    full s x = erased s x ∧ erased s x = programmed s x := by
  have free (v : Visible n U) (hv : ∀ i z, v i = some z → x i = z) : ¬clash s v := by
    rintro (⟨i,j,y,ne,hi,hj⟩|⟨i,j,h⟩)
    · exact clean (i,.inl j) ⟨ne,(hv i y hi).trans (hv j y hj).symm⟩
    · exact clean (i,.inr (.inl j)) (hv i _ h)
  have same (j : ℕ) (hj : j ≤ q) :
      walk s (privateTable s x) (showLabels s x) j =
        walk s (table s (showLabels s x)) (showLabels s x) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [walk,walk]
      rw [ih (by omega)]
      unfold privateTable
      split
      · rename_i h
        obtain ⟨i,hi,he,_⟩ := h
        exact (clean (i,.inr (.inr ⟨j,hj⟩)) ⟨hi,he⟩).elim
      · rfl
  have publicFree := free (showLabels s x) (by
    intro i z h
    unfold showLabels at h
    split at h
    · contradiction
    · exact Option.some.inj h)
  rw [full,programmed,if_neg publicFree,
    if_neg (free (fun i => some (x i)) (fun _ _ h => Option.some.inj h)),same q le_rfl]
  exact ⟨rfl,rfl⟩

#print axioms agreement
end V2.ZK.Hybrid

import fgred.Reduction
import Mathlib.Logic.Equiv.Fintype

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Capacity
open Finset
variable {A I : Type} [Fintype A] [Fintype I]

/-- A row specifies a complete forward or inverse answer. The public rows
may include repeated requests. -/
abbrev Row (A : Type) := A × A

def agrees (π : Equiv.Perm A) (r : Row A) := π r.1 = r.2

def fibre (log : List (Row A)) : Finset (Equiv.Perm A) :=
  univ.filter fun π => ∀ e ∈ log, agrees π e

def full (log : List (Row A)) (x y : I → A) :=
  (fibre log).filter fun π => ∀ i, π (x i) = y i

def separate (log : List (Row A)) (x y : I → A) :=
  Function.Injective x ∧ Function.Injective y ∧
  ∀ i e, e ∈ log → x i ≠ e.1 ∧ y i ≠ e.2

/-- Rename fresh answers while fixing every recorded public reply. -/
private theorem rename (log : List (Row A)) (a b : I → A)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (avoid : ∀ i e, e ∈ log → a i ≠ e.2 ∧ b i ≠ e.2) :
    ∃ τ : Equiv.Perm A, (∀ i, τ (a i) = b i) ∧ ∀ e ∈ log, τ e.2 = e.2 := by
  let P := {x : A // x ∈ log.map Prod.snd}
  let f (u : I → A) : I ⊕ P → A := Sum.elim u Subtype.val
  have inj (u : I → A) (hu : Function.Injective u)
      (h : ∀ i e, e ∈ log → u i ≠ e.2) : Function.Injective (f u) := by
    have ne (i : I) (z : P) : u i ≠ z.val := by
      obtain ⟨e,he,eq⟩ := List.mem_map.mp z.property
      exact eq ▸ h i e he
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (hu eq)
    · exact (ne i j eq).elim
    · exact (ne j i eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  obtain ⟨τ,h⟩ := Equiv.Perm.exists_extending_pair (f a) (f b)
    (inj a ha fun i e he => (avoid i e he).1) (inj b hb fun i e he => (avoid i e he).2)
  exact ⟨τ, fun i => h (.inl i), fun e he =>
    h (.inr ⟨e.2,List.mem_map.mpr ⟨e,he,rfl⟩⟩)⟩

/-- In a uniform permutation, prescribing n fresh pairs costs at most a
factor |A|^n, even after conditioning on the complete public table. -/
theorem completions (log : List (Row A)) (x y : I → A) (ok : separate log x y) :
    (fibre log).card ≤ Fintype.card (I → A) * (full log x y).card := by
  let part (z : I → A) := full log x z
  have le (z : I → A) : (part z).card ≤ (full log x y).card := by
    by_cases hz : (part z).Nonempty
    · obtain ⟨π,hπ⟩ := hz
      obtain ⟨hm,hx⟩ := mem_filter.mp hπ
      have hh := (mem_filter.mp hm).2
      have iz : Function.Injective z := by
        intro i j eq
        exact ok.1 (π.injective (by rw [hx,hx,eq]))
      obtain ⟨τ,ht,fix⟩ := rename log z y iz ok.2.1 (by
        intro i e he
        exact ⟨fun h => (ok.2.2 i e he).1 (π.injective
          ((hx i).trans (h.trans (hh e he).symm))), (ok.2.2 i e he).2⟩)
      apply card_le_card_of_injOn (fun ρ => ρ.trans τ)
      · intro ρ hρ
        obtain ⟨hmem,hr⟩ := mem_filter.mp hρ
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · intro e he
          change τ (ρ e.1) = e.2
          exact (congrArg τ ((mem_filter.mp hmem).2 e he)).trans (fix e he)
        · intro i
          exact (congrArg τ (hr i)).trans (ht i)
      · intro ρ _ σ _ eq
        exact Equiv.ext fun a => τ.injective (Equiv.congr_fun eq a)
    · rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
      exact Nat.zero_le _
  have sub : fibre log ⊆ univ.biUnion part := by
    intro π h
    exact mem_biUnion.mpr ⟨fun i => π (x i),mem_univ _,mem_filter.mpr ⟨h,fun _ => rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := univ) (fun i _ => le i)

/-- A hidden coordinate chosen uniformly from D. Fixing the other coins,
each excluded equality can discard at most one value of the coordinate. -/
theorem few {D J : Type} [Fintype D] [Fintype J] (bad : D → Prop)
    (tests : J → D → Prop) (cover : ∀ d, bad d → ∃ j, tests j d)
    (one : ∀ j a b, tests j a → tests j b → a = b) :
    (univ.filter bad).card ≤ Fintype.card J := by
  let s (j : J) := univ.filter (tests j)
  have sub : univ.filter bad ⊆ univ.biUnion s := by
    intro d hd
    obtain ⟨j,h⟩ := cover d (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have le (j : J) : (s j).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => one j a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simpa using sum_le_sum (s := univ) (fun j _ => le j)))

#print axioms completions
#print axioms few
end Capacity
end V2Model.FG

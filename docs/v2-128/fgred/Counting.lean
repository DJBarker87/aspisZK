import fgred.Capacity

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Capacity
open Finset
variable {K D A I : Type} [Fintype K] [Fintype D] [Fintype I]

/-- Fixing all but one coordinate leaves at most one satisfying value. -/
def Single (p : (K → D) → Prop) :=
  ∃ k, ∀ a b, (∀ j, j ≠ k → a j = b j) → p a → p b → a = b

theorem thin (p : (K → D) → Prop) (h : Single p) :
    (univ.filter p).card * Fintype.card D ≤ Fintype.card (K → D) := by
  obtain ⟨k,hk⟩ := h
  rw [← card_univ, ← card_product]
  apply card_le_card_of_injOn (fun z => Function.update z.1 k z.2)
  · intro a _
    exact mem_univ _
  · rintro ⟨a,u⟩ ha ⟨b,v⟩ hb eq
    change Function.update a k u = Function.update b k v at eq
    have same (j) (ne : j ≠ k) : a j = b j := by
      simpa [ne] using congrFun eq j
    exact Prod.ext (hk a b same (mem_filter.mp (mem_product.mp ha).1).2
      (mem_filter.mp (mem_product.mp hb).1).2) (by simpa using congrFun eq k)

abbrev Tests (I J : Type) := (I × J) ⊕ (I × J) ⊕ (I × I) ⊕ (I × I) ⊕ Unit

/-- Each private input and answer excludes at most one value per public
row. Different internal rows can share a hidden coordinate if they have
different tags. -/
structure Regular (x y : (K → D) → I → A) (win : (K → D) → Prop) : Prop where
  input : ∀ i a, Single fun h => x h i = a
  output : ∀ i a, Single fun h => y h i = a
  inputs : ∀ i j, Single fun h => i ≠ j ∧ x h i = x h j
  outputs : ∀ i j, Single fun h => i ≠ j ∧ y h i = y h j
  guess : Single win

def exclusions (m q : ℕ) := m*q + (m*q + (m*m + (m*m + 1)))

def safe (log : List (Row A)) (x y : (K → D) → I → A) (win : (K → D) → Prop) :=
  univ.filter fun h => separate log (x h) (y h) ∧ ¬ win h

theorem hidden (log : List (Row A)) (x y : (K → D) → I → A) (win : (K → D) → Prop)
    (r : Regular x y win) :
    (Fintype.card (K → D) - (safe log x y win).card) * Fintype.card D ≤
      exclusions (Fintype.card I) log.length * Fintype.card (K → D) := by
  let T := Tests I (Fin log.length)
  let test : T → (K → D) → Prop
    | .inl (i,j) => fun h => x h i = (log.get j).1
    | .inr (.inl (i,j)) => fun h => y h i = (log.get j).2
    | .inr (.inr (.inl (i,j))) => fun h => i ≠ j ∧ x h i = x h j
    | .inr (.inr (.inr (.inl (i,j)))) => fun h => i ≠ j ∧ y h i = y h j
    | .inr (.inr (.inr (.inr _))) => win
  have single : ∀ t, Single (test t) := by
    rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|_)
    · exact r.input _ _
    · exact r.output _ _
    · exact r.inputs _ _
    · exact r.outputs _ _
    · exact r.guess
  let bad (t : T) := univ.filter (test t)
  have cover : (safe log x y win)ᶜ ⊆ univ.biUnion bad := by
    intro h hh
    by_contra hn
    have no (t : T) : ¬test t h :=
      fun ht => hn (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
    apply (mem_compl.mp hh)
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_,?_⟩,no (.inr (.inr (.inr (.inr ()))))⟩
    · intro i j eq
      exact Classical.byContradiction fun hne => no (.inr (.inr (.inl (i,j)))) ⟨hne,eq⟩
    · intro i j eq
      exact Classical.byContradiction fun hne => no (.inr (.inr (.inr (.inl (i,j))))) ⟨hne,eq⟩
    · intro i e he
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
      exact ⟨no (.inl (i,j)),no (.inr (.inl (i,j)))⟩
  rw [← card_compl]
  refine (Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  have count : Fintype.card T = exclusions (Fintype.card I) log.length := by
    simp [T,Tests,exclusions]
  simpa only [sum_const,card_univ,smul_eq_mul,count] using
    sum_le_sum (s := univ) (fun t _ => thin (test t) (single t))

#print axioms thin
#print axioms hidden
end Capacity
end V2Model.FG

import F2DensityCounting
import AspisRR124IdealMass

/-! Count repeats in iid vectors without any hypothesis on the bucket map.
For each ordered-by-index pair, swap one coordinate between two injective
vectors. The first result has exactly one repeated pair, identifying the swap. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical Finset AspisRR.Round124
attribute [local irreducible] Finset.univ
variable {A B : Type} {n : Nat}

def exchange (p : Pair n) (z : (Fin n → A) × (Fin n → A)) :=
  (Function.update z.1 p.val.2 (z.2 p.val.1), Function.update z.2 p.val.1 (z.1 p.val.2))

theorem exchange_inj (p : Pair n) : Function.Injective (exchange (A := A) p) := by
  apply Function.LeftInverse.injective (g := exchange p)
  intro z
  simp [exchange]

def uniquePair (f : A → B) (p : Pair n) (x : Fin n → A) : Prop :=
  ∀ q : Pair n, f (x q.val.1) = f (x q.val.2) ↔ q = p

theorem exchange_unique (f : A → B) (p : Pair n) (x y : Fin n → A)
    (hx : Function.Injective (f ∘ x)) (e : f (x p.val.1) = f (y p.val.1)) :
    uniquePair f p (exchange p (x,y)).1 := by
  intro q
  have a := p.property
  have b := q.property
  simp only [exchange, Function.update_apply]
  constructor
  · intro h
    split at h <;> split at h
    · grind
    · next he hn =>
        have eq : p.val.1 = q.val.2 := hx (e.trans h)
        grind
    · next hn he =>
        have eq : q.val.1 = p.val.1 := hx (h.trans e.symm)
        exact Subtype.ext (Prod.ext eq he)
    · exact False.elim (b.ne (hx h))
  · rintro rfl
    simp [a.ne,e]

def repeated (f : A → B) (x : Fin n → A) : Prop :=
  ∃ i j, i < j ∧ f (x i) = f (x j)

variable [Fintype A] [Fintype B]

theorem repeated_count (f : A → B) (n : Nat) :
    n.choose 2 * ((univ.filter fun x : Fin n → A => ¬ repeated f x).card ^ 2) ≤
      Fintype.card B * ((univ.filter fun x : Fin n → A => repeated f x).card *
        Fintype.card (Fin n → A)) := by
  let G := univ.filter fun x : Fin n → A => ¬ repeated f x
  let D := univ.filter fun x : Fin n → A => repeated f x
  let U := fun p : Pair n => univ.filter (uniquePair f p)
  have one (p : Pair n) : G.card ^ 2 ≤ Fintype.card B *
      ((U p).card * Fintype.card (Fin n → A)) := by
    apply (F2Morning.restricted_pair_count G (fun x => f (x p.val.1))).trans
    apply Nat.mul_le_mul_left
    rw [← card_univ (α := Fin n → A), ← card_product]
    apply card_le_card_of_injOn (exchange p) _ (exchange_inj p).injOn
    rintro ⟨x,y⟩ hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    have h := (mem_filter.mp (mem_product.mp hm).1).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, exchange_unique f p x y ?_ he⟩,mem_univ _⟩
    intro i j hij
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact h ⟨i,j,lt,hij⟩
    · exact h ⟨j,i,gt,hij.symm⟩
  have dis : (↑(univ : Finset (Pair n)) : Set (Pair n)).PairwiseDisjoint U := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro x hp hq
    exact ne (((mem_filter.mp hq).2 p).mp (((mem_filter.mp hp).2 p).mpr rfl))
  have sub : univ.biUnion U ⊆ D := by
    intro x hx
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,p.val.1,p.val.2,p.property,
      ((mem_filter.mp hp).2 p).mpr rfl⟩
  have h := sum_le_sum (s := univ) (fun p _ => one p)
  rw [sum_const, card_univ, pair_count, smul_eq_mul, ← mul_sum, ← sum_mul,
      ← card_biUnion dis] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_card sub)))

#print axioms exchange_inj
#print axioms exchange_unique
#print axioms repeated_count
end AspisE2E.F2Average

import F2MorningProspectiveSaltTail

/-! Count collisions inside a restricted output range, retaining the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning
open Classical Finset

attribute [local irreducible] Finset.univ

theorem restricted_pair_count {A B : Type} [Fintype B]
    (s : Finset A) (f : A → B) :
    s.card ^ 2 ≤ Fintype.card B *
      ((s ×ˢ s).filter fun p => f p.1 = f p.2).card := by
  let pairs := (s ×ˢ s).filter fun p => f p.1 = f p.2
  let fibre := fun b => s.filter fun a => f a = b
  have h (b : B) : (pairs.filter fun p => f p.1 = b) = fibre b ×ˢ fibre b := by
    ext p
    simp only [pairs, fibre, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨a,c⟩,e⟩,d⟩ => ⟨⟨a,d⟩,c,e.symm.trans d⟩,
      fun ⟨⟨a,d⟩,c,e⟩ => ⟨⟨⟨a,c⟩,d.trans e.symm⟩,d⟩⟩
  have hs : s.card = ∑ b, (fibre b).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)
  have hp : pairs.card = ∑ b, (fibre b).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := univ)
      (fun _ _ => mem_univ _)]
    simp only [h, card_product, sq]
  change s.card ^ 2 ≤ Fintype.card B * pairs.card
  rw [hs, hp]
  simpa only [card_univ, Nat.cast_id] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b => (fibre b).card)

#print axioms restricted_pair_count
end AspisE2E.F2Morning

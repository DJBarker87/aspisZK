import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! A supported pair has a preimage when its first coordinate is surjective
and each fixed-first-coordinate fibre is exactly the second-map image. -/
namespace ManySpend.Cover

theorem supported_pair_preimage {A B U V : Type} [AddGroup U]
    (first : B → U) (offset : U) (second : A → B → V) (good : U → V → Prop)
    (onto : Function.Surjective first)
    (fibres : ∀ b v, (∃ a, second a b = v) ↔ good (first b + offset) v)
    (u : U) (v : V) (hv : good u v) :
    ∃ a b, first b + offset = u ∧ second a b = v := by
  obtain ⟨b,hb⟩ := onto (u-offset)
  have hu : first b + offset = u := by rw [hb, sub_add_cancel]
  obtain ⟨a,ha⟩ := (fibres b v).mpr (hu.symm ▸ hv)
  exact ⟨a,b,hu,ha⟩

/-- Equal successful fibre sizes and one successful draw give every output
an input. No assertion about the failure atom is needed. -/
theorem balanced_some_surjective {X Y : Type} [Finite X] (f : X → Option Y)
    (balanced : ∀ y z, Nat.card {x // f x = some y} = Nat.card {x // f x = some z})
    (x : X) (y : Y) (success : f x = some y) (z : Y) :
    ∃ x', f x' = some z := by
  haveI : Nonempty {x // f x = some y} := ⟨⟨x,success⟩⟩
  have hp : 0 < Nat.card {x // f x = some y} := Nat.card_pos
  rw [balanced y z] at hp
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨w.val,w.property⟩

end ManySpend.Cover
#print axioms ManySpend.Cover.supported_pair_preimage

#print axioms ManySpend.Cover.balanced_some_surjective

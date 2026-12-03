import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

/-! Positive-weight support transport. A scalar law equality for every event
transfers a pointwise property only on positive-weight source entries. -/
namespace ManySpend.Cover
noncomputable section
open Classical

 def weightedMass {X Y : Type} (xs : List (X × ℚ)) (f : X → Y) (ev : Y → Prop) : ℚ :=
  (xs.map (fun z => if ev (f z.1) then z.2 else 0)).sum

 theorem weightedMass_nonneg {X Y : Type} (xs : List (X × ℚ)) (f : X → Y)
    (ev : Y → Prop) (nonneg : ∀ z ∈ xs, 0 ≤ z.2) : 0 ≤ weightedMass xs f ev := by
  apply List.sum_nonneg
  intro q hq
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact nonneg z hz
  · exact le_rfl

 theorem weightedMass_pos {X Y : Type} (xs : List (X × ℚ)) (f : X → Y)
    (ev : Y → Prop) (nonneg : ∀ z ∈ xs, 0 ≤ z.2)
    (x : X) (w : ℚ) (mem : (x,w) ∈ xs) (pos : 0 < w) (holds : ev (f x)) :
    0 < weightedMass xs f ev := by
  induction xs with
  | nil => simp at mem
  | cons z zs ih =>
    simp only [List.mem_cons] at mem
    simp only [weightedMass, List.map_cons, List.sum_cons]
    have hn := weightedMass_nonneg zs f ev (fun t ht => nonneg t (List.mem_cons_of_mem _ ht))
    rcases mem with h | h
    · subst z
      rw [if_pos holds]
      exact add_pos_of_pos_of_nonneg pos hn
    · have hp := ih (fun t ht => nonneg t (List.mem_cons_of_mem _ ht)) h
      have hz : 0 ≤ (if ev (f z.1) then z.2 else 0) := by
        split_ifs
        · exact nonneg z (List.mem_cons_self)
        · exact le_rfl
      exact add_pos_of_nonneg_of_pos hz hp

 /-- No claim about zero-weight tapes is needed or obtained. -/
 theorem property_of_equal_laws {X Y Z : Type} (xs : List (X × ℚ)) (ys : List (Y × ℚ))
    (f : X → Z) (g : Y → Z) (good : Z → Prop)
    (nonneg : ∀ z ∈ xs, 0 ≤ z.2)
    (laws : ∀ ev, weightedMass xs f ev = weightedMass ys g ev)
    (native : ∀ y w, (y,w) ∈ ys → good (g y))
    (x : X) (w : ℚ) (mem : (x,w) ∈ xs) (pos : 0 < w) : good (f x) := by
  by_contra bad
  have positive := weightedMass_pos xs f (fun z => ¬ good z) nonneg x w mem pos bad
  rw [laws] at positive
  have zero : weightedMass ys g (fun z => ¬ good z) = 0 := by
    apply List.sum_eq_zero
    intro q hq
    obtain ⟨⟨y,v⟩, hy, rfl⟩ := List.mem_map.mp hq
    exact if_neg (not_not.mpr (native y v hy))
  rw [zero] at positive
  exact (lt_irrefl 0) positive

end
end ManySpend.Cover
#print axioms ManySpend.Cover.property_of_equal_laws

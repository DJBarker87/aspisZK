import CompilerRowCopyValueEq25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-! Helper geometry and uniqueness lemmas for the 136 terminal copy links (`CompilerRowCopyPole25`).
Note: the former theorem `rows_pole25` (claiming that a successful helper build implied
no nonzero-weight slot had `chi - value = 0`) became false once the prover switched to the
total helper `build_copy_logup_helper_total` with the muted copy residual, and has been retired. -/

/-- Producer and consumer cells of the 136 terminal links are pairwise distinct, and slots are below 2. -/
def cellsUnique25 : Bool :=
  (List.range 136).all fun i => (List.range 136).all fun i' =>
    decide (i = i') ||
      (!(decide ((copyLinks.val.getD i default).producer.row.val = (copyLinks.val.getD i' default).producer.row.val ∧
        (copyLinks.val.getD i default).producer.slot.val = (copyLinks.val.getD i' default).producer.slot.val)) &&
       !(decide ((copyLinks.val.getD i default).consumer.row.val = (copyLinks.val.getD i' default).consumer.row.val ∧
        (copyLinks.val.getD i default).consumer.slot.val = (copyLinks.val.getD i' default).consumer.slot.val)))

theorem cells_unique25 : cellsUnique25 = true := by
  unfold cellsUnique25
  decide +kernel

theorem cells_unique25' (i i' : Nat) (hi : i < 136) (hi' : i' < 136) (hne : i ≠ i') :
    ¬ ((copyLinks[i]!).producer.row.val = (copyLinks[i']!).producer.row.val ∧
        (copyLinks[i]!).producer.slot.val = (copyLinks[i']!).producer.slot.val) ∧
    ¬ ((copyLinks[i]!).consumer.row.val = (copyLinks[i']!).consumer.row.val ∧
        (copyLinks[i]!).consumer.slot.val = (copyLinks[i']!).consumer.slot.val) := by
  have h := cells_unique25
  unfold cellsUnique25 at h
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not] at h
  have h2 := h i hi i' hi'
  have e1 : copyLinks[i]! = copyLinks.val.getD i default := by
    rw [Array.getElem!_Nat_eq,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD]
  have e2 : copyLinks[i']! = copyLinks.val.getD i' default := by
    rw [Array.getElem!_Nat_eq,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD]
  rw [e1,e2]
  rcases h2 with h2 | h2
  · exact absurd h2 hne
  · exact h2

theorem copy_slots_lt25 : ∀ i, i < 136 → (copyLinks[i]!).producer.slot.val < 2 ∧ (copyLinks[i]!).consumer.slot.val < 2 := by
  intro i hi
  have hel : copyLinks.val.length = 136 := by
    have := copyLinks.property
    simpa using this
  have hmem : copyLinks[i]! ∈ copyLinks.val := by
    rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    simpa using List.getElem_mem (by omega : i < copyLinks.val.length)
  obtain ⟨_,h1,h2⟩ := copy_links_shape _ hmem
  exact ⟨h1,h2⟩

theorem sum_single25 (A : Nat → Prop) [DecidablePred A] (F : Nat → QM31Exact) (i0 : Nat) (hi0 : i0 < 136)
    (hA : A i0) (hu : ∀ i, i < 136 → A i → i = i0) :
    ∑ i ∈ Finset.range 136, (if A i then F i else 0) = F i0 := by
  rw [Finset.sum_eq_single i0]
  · simp [hA]
  · intro b hb hne
    have hb' := Finset.mem_range.mp hb
    have : ¬ A b := fun h => hne (hu b hb' h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi0) h

theorem sum_none25 (A : Nat → Prop) [DecidablePred A] (F : Nat → QM31Exact)
    (hn : ∀ i, i < 136 → ¬ A i) : ∑ i ∈ Finset.range 136, (if A i then F i else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [hn i (Finset.mem_range.mp hi)]

#print axioms cells_unique25'
#print axioms copy_slots_lt25
end I3

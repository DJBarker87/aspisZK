import AspisSemanticHorner
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem composition_semantic_loop_eq (a : Array aspis_core.field.QM31 24#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    composition_parts_loop0 a p c i = hornerLoop a p c i := rfl

theorem composition_poseidon_loop_eq (a : Array aspis_core.field.QM31 4#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    composition_parts_loop1 a p c i = hornerLoop a p c i := rfl

theorem mask_horner_loop_eq (a : Array aspis_core.field.QM31 27#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 a p c i =
      hornerLoop a p c i := rfl

theorem composition_semantic_horner_refines
    (theta c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 24#usize)
    (i : Usize) (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 24) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
             composition_parts_loop0 a p c i) = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c) := by
  obtain ⟨p, hp, h⟩ := prepared_horner_refines theta ht
  obtain ⟨z, hz, cz, ez⟩ := h _ a c i ha hc (by simpa using hi)
  exact ⟨z, by simpa only [hp, bind_ok, bind_tc_ok, composition_semantic_loop_eq] using hz, cz, ez⟩

theorem composition_poseidon_horner_refines
    (theta c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 4#usize)
    (i : Usize) (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 4) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
             composition_parts_loop1 a p c i) = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c) := by
  obtain ⟨p, hp, h⟩ := prepared_horner_refines theta ht
  obtain ⟨z, hz, cz, ez⟩ := h _ a c i ha hc (by simpa using hi)
  exact ⟨z, by simpa only [hp, bind_ok, bind_tc_ok, composition_poseidon_loop_eq] using hz, cz, ez⟩

theorem selected_mask_horner_refines
    (linear c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 27#usize)
    (i : Usize) (ht : CanonQM31 linear) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 27) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new linear
             aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 a p c i) =
        .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 linear * acc + absQM31 x) (absQM31 c) := by
  obtain ⟨p, hp, h⟩ := prepared_horner_refines linear ht
  obtain ⟨z, hz, cz, ez⟩ := h _ a c i ha hc (by simpa using hi)
  exact ⟨z, by simpa only [hp, bind_ok, bind_tc_ok, mask_horner_loop_eq] using hz, cz, ez⟩

#print axioms composition_semantic_loop_eq
#print axioms composition_poseidon_loop_eq
#print axioms mask_horner_loop_eq
#print axioms composition_semantic_horner_refines
#print axioms composition_poseidon_horner_refines
#print axioms selected_mask_horner_refines
end AspisRefine.Semantic

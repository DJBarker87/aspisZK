import AspisSemanticHornerLoops
import AspisSemanticArrayValues
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Exact two-stage source Horner continuation: Poseidon first, semantic
second, then the copy residual as the degree-28 coefficient. -/
theorem composition_horner_refines
    (theta copy : aspis_core.field.QM31)
    (semantic : Array aspis_core.field.QM31 24#usize)
    (poseidon : Array aspis_core.field.QM31 4#usize)
    (ht : CanonQM31 theta) (hc : CanonQM31 copy)
    (hs : ∀ j, CanonQM31 (arrayAt semantic j))
    (hp : ∀ j, CanonQM31 (arrayAt poseidon j)) :
    ∃ out, (do
      let prepared ← aspis_core.field.PreparedQm31Multiplier.new theta
      let c ← composition_parts_loop0 semantic prepared copy 24#usize
      composition_parts_loop1 poseidon prepared c 4#usize) = .ok out ∧
      CanonQM31 out ∧
      absQM31 out = ((poseidon.val++semantic.val).map absQM31).foldr
        (fun x acc => absQM31 theta*acc+x) (absQM31 copy) := by
  obtain ⟨p,hn,run⟩ := prepared_horner_refines theta ht
  have canonical {N : Usize} (a : Array aspis_core.field.QM31 N)
      (h : ∀ j, CanonQM31 (arrayAt a j)) : ∀ x ∈ a.val, CanonQM31 x := by
    intro x hx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
    subst x
    exact h ⟨i,by have := a.property; omega⟩
  obtain ⟨c,hc0,cc,ec⟩ := run _ semantic copy 24#usize (canonical semantic hs) hc (by omega)
  obtain ⟨out,ho,co,eo⟩ := run _ poseidon c 4#usize (canonical poseidon hp) cc (by omega)
  refine ⟨out,?_,co,?_⟩
  · simp only [hn,bind_tc_eq,bind_ok,composition_semantic_loop_eq,composition_poseidon_loop_eq,hc0,ho]
  · rw [eo,ec]
    have ls : semantic.val.length=24 := semantic.property
    have lp : poseidon.val.length=4 := poseidon.property
    simp only [show (24#usize).val=24 from by scalar_tac,
      show (4#usize).val=4 from by scalar_tac,List.take_of_length_le (by omega : semantic.val.length≤24),
      List.take_of_length_le (by omega : poseidon.val.length≤4),List.map_append,List.foldr_append,List.foldr_map]

#print axioms composition_horner_refines
end AspisRefine.Semantic

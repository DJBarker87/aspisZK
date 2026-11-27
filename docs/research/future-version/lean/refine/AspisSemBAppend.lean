import AspisSemBAppendSum
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem SemBFact_append_levels_packed_selector_tensor
    (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ch : ∀ j, CanonQM31 (arrayAt high j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt frontier k) j)) :
    ∃ out, append_levels_packed_selector_tensor index frontier opened high=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        semBAppendSum index frontier opened high 0 side j) := by
  let zero := Array.repeat 2#usize aspis_core.field.QM31.ZERO
  have cz : ∀ j, CanonQM31 (arrayAt zero j) := by
    intro j
    simpa only [zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨out,ho,cout,eout⟩ := semB_append_loop contract index frontier opened high zero zero 0#usize co ch cf cz cz
  refine ⟨out,ho,cout,?_⟩
  intro side j
  rw [eout]
  simp only [ite_self,zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate,
    absQM31_zero,zero_add,show (0#usize).val=0 from by scalar_tac]

#check SemBFact_append_levels_packed_selector_tensor
#print axioms SemBFact_append_levels_packed_selector_tensor
end AspisRefine.Semantic

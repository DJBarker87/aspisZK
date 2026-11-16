import AspisSemanticPoseidonPackedGroups
import AspisSemanticPoseidonMap4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Packing distributes over the unchanged external layer's four column sums. -/
theorem state_packed_external_model (state : Fin 16 → QM31Exact) (g : Fin 4) :
    let groupPack := fun g : Fin 4 => R0P.poseidonPackingFormula
      (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (R0P.poseidonMat4 (fun k : Fin 4 => state ⟨4*g.val+k.val,by omega⟩))
    groupPack g + ((((0+groupPack 0)+groupPack 1)+groupPack 2)+groupPack 3) =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => R0P.poseidonExternalLinear state
          ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩) := by
  dsimp only
  fin_cases g <;>
    simp [R0P.poseidonPackingFormula,R0P.poseidonExternalLinear,R0P.poseidonMat4] <;> ring

/-- Complete actual packed external layer, projected from the existing model layer. -/
theorem state_external_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, external_linear_packed state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonExternalLinear (fun j => absQM31 (arrayAt state j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)) := by
  have cz : CanonQM31 aspis_core.field.QM31.ZERO := qm31_zero_canon
  have ez : absQM31 aspis_core.field.QM31.ZERO = 0 := absQM31_zero
  let initial := Array.repeat 4#usize aspis_core.field.QM31.ZERO
  have ci (j) : CanonQM31 (arrayAt initial j) := by
    simpa only [initial,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using cz
  obtain ⟨a,ha,ca,ea⟩ := state_packed_group_loop contract state initial 0#usize hc ci
  have eg (g : Fin 4) : absQM31 (arrayAt a g) = stateGroupPack state g := by
    simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using ea g
  obtain ⟨s0,h0,c0,e0⟩ := qm31_add_refines aspis_core.field.QM31.ZERO (arrayAt a ⟨0,by scalar_tac⟩) cz (ca _)
  obtain ⟨s1,h1,c1,e1⟩ := qm31_add_refines s0 (arrayAt a ⟨1,by scalar_tac⟩) c0 (ca _)
  obtain ⟨s2,h2,c2,e2⟩ := qm31_add_refines s1 (arrayAt a ⟨2,by scalar_tac⟩) c1 (ca _)
  obtain ⟨sum,hs,cs,es⟩ := qm31_add_refines s2 (arrayAt a ⟨3,by scalar_tac⟩) c2 (ca _)
  obtain ⟨out,ho,co,eo⟩ := state_packed_map4 contract a sum ca cs
  refine ⟨out,?_,co,?_⟩
  · simp only [external_linear_packed,← show initial=Array.repeat 4#usize aspis_core.field.QM31.ZERO from rfl,
      ha,bind_ok,array_index_at a 0#usize (by decide),array_index_at a 1#usize (by decide),
      array_index_at a 2#usize (by decide),array_index_at a 3#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,h0,h1,h2,hs,ho]
  · intro g
    rw [eo,es,e2,e1,e0,ez]
    simp only [eg]
    exact state_packed_external_model (fun j => absQM31 (arrayAt state j)) g

#print axioms state_packed_external_model
#print axioms state_external_packed_refines
end AspisRefine.Semantic

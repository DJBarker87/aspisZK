import AspisSemanticPoseidonInterpolateColumns
import AspisSemanticPoseidonPackedRound
import AspisSemanticPoseidonConstants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Actual interpolated external pair projected from the unchanged two-round model. -/
theorem state_interpolated_full_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state low : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, interpolated_full_pair_packed state low = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonInterpolatedFullPair
            (fun j => absQM31 (arrayAt state j)) (fun j => absQM31 (arrayAt low j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)) := by
  let w := Array.make 3#usize [arrayAt low ⟨1,by scalar_tac⟩,
    arrayAt low ⟨9,by scalar_tac⟩,arrayAt low ⟨10,by scalar_tac⟩]
  have hw (j) : CanonQM31 (arrayAt w j) := by
    have hj : j.val<3 := j.isLt
    generalize hv : j.val=k at *
    interval_cases k <;> simp only [w,arrayAt,Array.make,Array.from_val,hv,
      List.getElem_cons_zero,List.getElem_cons_succ] <;>
      first | exact hl ⟨1,by scalar_tac⟩ | exact hl ⟨9,by scalar_tac⟩ | exact hl ⟨10,by scalar_tac⟩
  let ei := arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨2,by scalar_tac⟩
  let ef0 := arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL ⟨0,by scalar_tac⟩
  let ef2 := arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL ⟨2,by scalar_tac⟩
  let oi := arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨3,by scalar_tac⟩
  let of1 := arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL ⟨1,by scalar_tac⟩
  let of3 := arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL ⟨3,by scalar_tac⟩
  obtain ⟨even,he,ce,ee⟩ := state_interpolate_columns_refines w ei ef0 ef2 hw
    (state_initial_constant_bound 2) (state_final_constant_bound 0) (state_final_constant_bound 2)
  obtain ⟨odd,ho,co,eo⟩ := state_interpolate_columns_refines w oi of1 of3 hw
    (state_initial_constant_bound 3) (state_final_constant_bound 1) (state_final_constant_bound 3)
  obtain ⟨a,ha,ca,ea⟩ := state_full_round_refines contract state even hc ce
  obtain ⟨out,hout,cout,eout⟩ := state_full_round_packed_refines contract a odd ca co
  have ew0 : arrayAt w ⟨0,by scalar_tac⟩=arrayAt low ⟨1,by scalar_tac⟩ := rfl
  have ew1 : arrayAt w ⟨1,by scalar_tac⟩=arrayAt low ⟨9,by scalar_tac⟩ := rfl
  have ew2 : arrayAt w ⟨2,by scalar_tac⟩=arrayAt low ⟨10,by scalar_tac⟩ := rfl
  have eEven : (fun j : Fin 16 => absQM31 (arrayAt even j)) =
      (fun j : Fin 16 => absQM31 (arrayAt low ⟨1,by scalar_tac⟩)*R0P.poseidonExternalInitial 2 j +
        absQM31 (arrayAt low ⟨9,by scalar_tac⟩)*R0P.poseidonExternalFinal 0 j +
        absQM31 (arrayAt low ⟨10,by scalar_tac⟩)*R0P.poseidonExternalFinal 2 j) := by
    funext j
    rw [ee]
    simp only [stateInterpolateColumn,ew0,ew1,ew2,ei,ef0,ef2]
    exact congrArg₂ (·+·)
      (congrArg₂ (·+·)
        (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨1,by scalar_tac⟩)*x) (state_initial_constant_model 2 j))
        (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨9,by scalar_tac⟩)*x) (state_final_constant_model 0 j)))
      (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨10,by scalar_tac⟩)*x) (state_final_constant_model 2 j))
  have eOdd : (fun j : Fin 16 => absQM31 (arrayAt odd j)) =
      (fun j : Fin 16 => absQM31 (arrayAt low ⟨1,by scalar_tac⟩)*R0P.poseidonExternalInitial 3 j +
        absQM31 (arrayAt low ⟨9,by scalar_tac⟩)*R0P.poseidonExternalFinal 1 j +
        absQM31 (arrayAt low ⟨10,by scalar_tac⟩)*R0P.poseidonExternalFinal 3 j) := by
    funext j
    rw [eo]
    simp only [stateInterpolateColumn,ew0,ew1,ew2,oi,of1,of3]
    exact congrArg₂ (·+·)
      (congrArg₂ (·+·)
        (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨1,by scalar_tac⟩)*x) (state_initial_constant_model 3 j))
        (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨9,by scalar_tac⟩)*x) (state_final_constant_model 1 j)))
      (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨10,by scalar_tac⟩)*x) (state_final_constant_model 3 j))
  dsimp only [w,ei,ef0,ef2] at he
  dsimp only [w,oi,of1,of3] at ho
  refine ⟨out,?_,cout,?_⟩
  · simp only [interpolated_full_pair_packed,
      array_index_at low 1#usize (by decide),array_index_at low 9#usize (by decide),array_index_at low 10#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_INITIAL 2#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_INITIAL 3#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_FINAL 0#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_FINAL 1#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_FINAL 2#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_FINAL 3#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,
      bind_ok,he,ho,ha,hout]
  · intro g
    rw [eout,funext ea,eEven,eOdd]
    rfl

#print axioms state_interpolated_full_pair_refines
end AspisRefine.Semantic

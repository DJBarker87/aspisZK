import I3MapSpecializations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem map_pointwise_value_selectors (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) : StdArrayMapValueSelectors19 := by
  intro selectors output success i
  have h := row _ (Array.make 3#usize [0#usize,2#usize,4#usize]) selectors
    (fun a => aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul 16#usize
        aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) a))
    (by intro a; simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok]) output success i
  have idx : Usize.wrapping_add (Usize.wrapping_mul 16#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK)
      (Array.make 3#usize [0#usize,2#usize,4#usize])[i.val]! = valueRowIndices[i.val]! := by
    apply UScalar.eq_of_val_eq
    rcases platform with hbits | hbits <;> fin_cases i <;> simp [valueRowIndices,aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK,
      Array.getElem!_Nat_eq,Array.make_val,Usize.size,Usize.numBits,hbits]
  rw [idx] at h
  exact h

#print axioms map_pointwise_value_selectors
end I3

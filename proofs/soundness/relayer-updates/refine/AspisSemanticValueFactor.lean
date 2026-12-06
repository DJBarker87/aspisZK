import AspisSemanticValueRange
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Literal surrounding value consumer (stage-1 fee version: the `add_value_lanes` header gains
`fee_amount`, the conservation selector also weights `fee_conservation.partial_range`, and the second
conservation lane subtracts the lifted fee), with only the already proved
unweighted range segment factored into its named source helper. -/
noncomputable def valueAccumulationSource (fee_amount : U32) (packed : Array aspis_core.field.QM31 24#usize)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Result (Array aspis_core.field.QM31 24#usize) := do
  let selectors ← core.array.Array.map
    add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (Array.make 3#usize [0#usize,2#usize,4#usize]) s
  let q0 ← Array.index_usize selectors 0#usize
  let a ← aspis_core.field.QM31.add aspis_core.field.QM31.ZERO q0
  let q1 ← Array.index_usize selectors 1#usize
  let b ← aspis_core.field.QM31.add a q1
  let q2 ← Array.index_usize selectors 2#usize
  let rangeSelector ← aspis_core.field.QM31.add b q2
  let (o3,range) ← valueRangeSource o
  let packed1 ← add_preweighted_shared_selector packed 49#usize range rangeSelector
  let row := Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) 6#usize
  let conservationSelector ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row
  let part ← aspis_statement.pool_v1.fee_conservation.partial_range o3
  let packed2 ← add_preweighted_shared_selector packed1 49#usize part conservationSelector
  let x0 ← Array.index_usize o3.z 0#usize
  let x1 ← Array.index_usize o3.z 1#usize
  let d0 ← aspis_core.field.QM31.sub x0 x1
  let x2 ← Array.index_usize o3.z 2#usize
  let d1 ← aspis_core.field.QM31.sub d0 x2
  let r0 ← aspis_core.field.QM31.mul conservationSelector d1
  let y0 ← Array.index_usize o3.succ_z 0#usize
  let y1 ← Array.index_usize o3.succ_z 1#usize
  let d2 ← aspis_core.field.QM31.sub y0 y1
  let feeLane ← lift_m31 fee_amount
  let d3 ← aspis_core.field.QM31.sub d2 feeLane
  let r1 ← aspis_core.field.QM31.mul conservationSelector d3
  add_preweighted packed2 82#usize (Array.make 2#usize [r0,r1])

/-- Pure source factoring, on the entire emitted domain, including failures. -/
theorem add_value_factor (fee_amount : U32) (packed : Array aspis_core.field.QM31 24#usize)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    add_value_lanes fee_amount packed o s=valueAccumulationSource fee_amount packed o s := by
  simp only [add_value_lanes,valueAccumulationSource,valueRangeSource,lift,uncurry,
    bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]
  rfl

#print axioms add_value_factor
end AspisRefine.Semantic

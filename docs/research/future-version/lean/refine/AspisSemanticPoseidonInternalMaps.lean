import AspisSemanticPoseidonInternalConstants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The actual ordered seven-element weights map, under its explicit library contract. -/
theorem state_internal_weights_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) (low : Array aspis_core.field.QM31 16#usize) :
    core.array.Array.map interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      interpolated_internal_pair.ROWS low = .ok (Array.make 7#usize [arrayAt low ⟨2,by scalar_tac⟩,arrayAt low ⟨3,by scalar_tac⟩,arrayAt low ⟨4,by scalar_tac⟩,arrayAt low ⟨5,by scalar_tac⟩,arrayAt low ⟨6,by scalar_tac⟩,arrayAt low ⟨7,by scalar_tac⟩,arrayAt low ⟨8,by scalar_tac⟩]) := by
  have hm := contract interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 interpolated_internal_pair.ROWS low
  have rhs : AspisContracts.CoreArraySliceOps.mapList interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      interpolated_internal_pair.ROWS.val low = .ok ([arrayAt low ⟨2,by scalar_tac⟩,arrayAt low ⟨3,by scalar_tac⟩,arrayAt low ⟨4,by scalar_tac⟩,arrayAt low ⟨5,by scalar_tac⟩,arrayAt low ⟨6,by scalar_tac⟩,arrayAt low ⟨7,by scalar_tac⟩,arrayAt low ⟨8,by scalar_tac⟩],low) := by
    simp [interpolated_internal_pair.ROWS,Array.make,Array.from_val,
      AspisContracts.CoreArraySliceOps.mapList,
      interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      array_index_at low 2#usize (by decide),
      array_index_at low 3#usize (by decide),
      array_index_at low 4#usize (by decide),
      array_index_at low 5#usize (by decide),
      array_index_at low 6#usize (by decide),
      array_index_at low 7#usize (by decide),
      array_index_at low 8#usize (by decide),
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,
      show (4#usize).val=4 from by scalar_tac,
      show (5#usize).val=5 from by scalar_tac,
      show (6#usize).val=6 from by scalar_tac,
      show (7#usize).val=7 from by scalar_tac,
      show (8#usize).val=8 from by scalar_tac]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  cases he : core.array.Array.map interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 interpolated_internal_pair.ROWS low with
  | ret arr =>
    simp [he,bind_tc_eq] at hm
    congr 1
    apply Aeneas.Std.Array.ext _ _
    exact hm
  | vis e k => simp [he] at hm
  | div => simp [he] at hm

/-- The actual ordered seven-element even map, under its explicit library contract. -/
theorem state_internal_even_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) :
    core.array.Array.map interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩]) := by
  have hm := contract interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 interpolated_internal_pair.ROWS ()
  have rhs : AspisContracts.CoreArraySliceOps.mapList interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS.val () = .ok ([arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩],()) := by
    simp [interpolated_internal_pair.ROWS,Array.make,Array.from_val,
      AspisContracts.CoreArraySliceOps.mapList,
      interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31,
      state_internal_even_closure 2#usize (by decide) (by decide),
      state_internal_even_closure 3#usize (by decide) (by decide),
      state_internal_even_closure 4#usize (by decide) (by decide),
      state_internal_even_closure 5#usize (by decide) (by decide),
      state_internal_even_closure 6#usize (by decide) (by decide),
      state_internal_even_closure 7#usize (by decide) (by decide),
      state_internal_even_closure 8#usize (by decide) (by decide),
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,
      show (4#usize).val=4 from by scalar_tac,
      show (5#usize).val=5 from by scalar_tac,
      show (6#usize).val=6 from by scalar_tac,
      show (7#usize).val=7 from by scalar_tac,
      show (8#usize).val=8 from by scalar_tac]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  cases he : core.array.Array.map interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 interpolated_internal_pair.ROWS () with
  | ret arr =>
    simp [he,bind_tc_eq] at hm
    congr 1
    apply Aeneas.Std.Array.ext _ _
    exact hm
  | vis e k => simp [he] at hm
  | div => simp [he] at hm

/-- The actual ordered seven-element odd map, under its explicit library contract. -/
theorem state_internal_odd_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) :
    core.array.Array.map interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩]) := by
  have hm := contract interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 interpolated_internal_pair.ROWS ()
  have rhs : AspisContracts.CoreArraySliceOps.mapList interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS.val () = .ok ([arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩],()) := by
    simp [interpolated_internal_pair.ROWS,Array.make,Array.from_val,
      AspisContracts.CoreArraySliceOps.mapList,
      interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31,
      state_internal_odd_closure 2#usize (by decide) (by decide),
      state_internal_odd_closure 3#usize (by decide) (by decide),
      state_internal_odd_closure 4#usize (by decide) (by decide),
      state_internal_odd_closure 5#usize (by decide) (by decide),
      state_internal_odd_closure 6#usize (by decide) (by decide),
      state_internal_odd_closure 7#usize (by decide) (by decide),
      state_internal_odd_closure 8#usize (by decide) (by decide),
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,
      show (4#usize).val=4 from by scalar_tac,
      show (5#usize).val=5 from by scalar_tac,
      show (6#usize).val=6 from by scalar_tac,
      show (7#usize).val=7 from by scalar_tac,
      show (8#usize).val=8 from by scalar_tac]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  cases he : core.array.Array.map interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 interpolated_internal_pair.ROWS () with
  | ret arr =>
    simp [he,bind_tc_eq] at hm
    congr 1
    apply Aeneas.Std.Array.ext _ _
    exact hm
  | vis e k => simp [he] at hm
  | div => simp [he] at hm

#print axioms state_internal_weights_map
#print axioms state_internal_even_map
#print axioms state_internal_odd_map
end AspisRefine.Semantic

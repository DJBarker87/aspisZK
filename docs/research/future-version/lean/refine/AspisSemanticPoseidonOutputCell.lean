import AspisSemanticPoseidonColumns
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Low two source index bits are the model column, width-generically. -/
theorem state_column_index (i : Usize) : (i &&& 3#usize).val = i.val%4 := by
  rw [UScalar.val_and]
  change i.val &&& 3 = i.val%4
  exact Nat.and_two_pow_sub_one_eq_mod i.val 2

/-- Every total-view source limb is bounded by its u32 representation. -/
theorem state_nat_bound (state : Array aspis_core.field.QM31 16#usize)
    (k : Nat) (j : Fin (4#usize).val) : stateNat state k j < 2^32 := by
  unfold stateNat
  split_ifs
  · have h := U32.le_max (arrayAt (stateLimbs (arrayAt state ⟨k,by scalar_tac⟩)) j)
    change _ ≤ 4294967295 at h
    omega
  · decide

theorem state_column_bound (state : Array aspis_core.field.QM31 16#usize)
    (c : Fin 4) (j : Fin (4#usize).val) : stateColumnNat state c j < 2^34 := by
  have h0 := state_nat_bound state c.val j
  have h1 := state_nat_bound state (4+c.val) j
  have h2 := state_nat_bound state (8+c.val) j
  have h3 := state_nat_bound state (12+c.val) j
  unfold stateColumnNat
  omega

/-- Exact final output raw cell, with its addition no-wrap bound. -/
theorem state_external_output_cell (xs : Array U32 4#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (index limb : Usize)
    (hl : limb.val < 4) (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ raw, external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (xs,sums,index) limb = .ok (raw,(xs,sums,index)) ∧
      raw.val = (arrayAt xs ⟨limb.val,by scalar_tac⟩).val +
        (arrayAt (arrayAt sums ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩)
          ⟨limb.val,by scalar_tac⟩).val ∧ raw.val < 2^35 := by
  have hb : (index &&& 3#usize).val < (4#usize).val := by rw [state_column_index]; scalar_tac
  let c : Fin (4#usize).val := ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩
  let j : Fin (4#usize).val := ⟨limb.val,by scalar_tac⟩
  let x := arrayAt xs j
  let s := arrayAt (arrayAt sums c) j
  refine ⟨U64.wrapping_add (core.convert.num.FromU64U32.from x) s,?_,?_⟩
  · simp only [external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
      uncurry,array_index_at xs limb (by scalar_tac),
      array_index_at sums (index &&& 3#usize) hb,state_column_index,
      array_index_at (arrayAt sums ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩) limb (by scalar_tac),lift,bind_ok]
    rfl
  · have hx := U32.le_max x
    change x.val ≤ 4294967295 at hx
    have hsum := hs c j
    change s.val < 2^34 at hsum
    have en : (U64.wrapping_add (core.convert.num.FromU64U32.from x) s).val = x.val+s.val := by
      rw [U64.wrapping_add_val_eq,UScalar.size_def,core.convert.num.FromU64U32.from_val_eq]
      exact Nat.mod_eq_of_lt (by change _ < 18446744073709551616; omega)
    exact ⟨en,by rw [en]; omega⟩

#print axioms state_column_index
#print axioms state_nat_bound
#print axioms state_column_bound
#print axioms state_external_output_cell
end AspisRefine.Semantic

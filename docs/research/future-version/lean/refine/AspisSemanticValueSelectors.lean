import AspisSemanticSharedPreweighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Every auxiliary-block row address is exact on either supported word width. -/
theorem value_row_address (k : Usize) (hk : k.val<16) :
    (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK).val=1008 ∧
    (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) k).val=1008+k.val := by
  have hw : 1024 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 1024 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hb : (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK).val=1008 := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [VALUE_AUXILIARY_BLOCK,show (16#usize).val=16 from by scalar_tac,
      show (63#usize).val=63 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hb,?_⟩
  rw [Usize.wrapping_add_val_eq,hb]
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual value-selector closure, including native address computation. -/
theorem value_selector_cell (s : Selectors) (k : Usize) (hk : k.val<16)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut s k = .ok (out,s) ∧
      CanonQM31 out ∧ absQM31 out=R0P.copySelectorRow (absSelectors s) ⟨1008+k.val,by omega⟩ := by
  let row := Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) k
  have erow : row.val=1008+k.val := (value_row_address k hk).2
  obtain ⟨out,ho,co,eo⟩ := selector_row_refines s row (by rw [erow]; omega) ch cl
  dsimp only [row] at ho
  refine ⟨out,?_,co,?_⟩
  · simp only [add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,ho,bind_ok]
  · rw [eo]
    apply congrArg
    exact Fin.ext erow

/-- The production three-element external map has exactly rows 1008/1010/1012. -/
theorem value_selectors_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (s : Selectors) (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out : Array aspis_core.field.QM31 3#usize, core.array.Array.map
        add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (Array.make 3#usize [0#usize,2#usize,4#usize]) s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.copySelectorRow (absSelectors s)
        ⟨1008+2*j.val,by have := j.isLt; scalar_tac⟩) := by
  obtain ⟨r0,h0,c0,e0⟩ := value_selector_cell s 0#usize (by scalar_tac) ch cl
  obtain ⟨r2,h2,c2,e2⟩ := value_selector_cell s 2#usize (by scalar_tac) ch cl
  obtain ⟨r4,h4,c4,e4⟩ := value_selector_cell s 4#usize (by scalar_tac) ch cl
  have hm := contract add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (Array.make 3#usize [0#usize,2#usize,4#usize]) s
  have rhs : AspisContracts.CoreArraySliceOps.mapList
      add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (Array.make 3#usize [0#usize,2#usize,4#usize]).val s = .ok ([r0,r2,r4],s) := by
    simp only [Array.make,Array.from_val,AspisContracts.CoreArraySliceOps.mapList,
      add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,h0,h2,h4,uncurry,bind_ok]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  have hout : core.array.Array.map add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (Array.make 3#usize [0#usize,2#usize,4#usize]) s = .ok (Array.make 3#usize [r0,r2,r4]) := by
    cases he : core.array.Array.map add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (Array.make 3#usize [0#usize,2#usize,4#usize]) s with
    | ret a =>
      simp [he,bind_tc_eq] at hm
      congr 1
      apply Aeneas.Std.Array.ext _ _
      exact hm
    | vis e k => simp [he] at hm
    | div => simp [he] at hm
  refine ⟨Array.make 3#usize [r0,r2,r4],hout,?_,?_⟩
  · intro j
    have hj : j.val<3 := by have := j.isLt; scalar_tac
    rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 from by omega) with h | h | h
    all_goals simp [arrayAt,Array.make,Array.from_val,h,c0,c2,c4]
  · intro j
    have hj : j.val<3 := by have := j.isLt; scalar_tac
    have cases : j=⟨0,by scalar_tac⟩ ∨ j=⟨1,by scalar_tac⟩ ∨ j=⟨2,by scalar_tac⟩ := by
      rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 from by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases with rfl | rfl | rfl <;> simp [arrayAt,Array.make,Array.from_val,e0,e2,e4]

#print axioms value_row_address
#print axioms value_selector_cell
#print axioms value_selectors_refines
end AspisRefine.Semantic

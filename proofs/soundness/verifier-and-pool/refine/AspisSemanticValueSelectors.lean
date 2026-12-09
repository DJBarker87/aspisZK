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

/-- The unrolled three-element value selector lookup from `add_value_lanes`. -/
def valueSelectorsSource (s : Selectors) : Result (Array aspis_core.field.QM31 3#usize) := do
  let i ← lift (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK)
  let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i
  let i1 ← lift (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK)
  let i2 ← lift (Usize.wrapping_add i1 2#usize)
  let q1 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i2
  let i3 ← lift (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK)
  let i4 ← lift (Usize.wrapping_add i3 4#usize)
  let q2 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i4
  Result.ok (Array.make 3#usize [q, q1, q2])

/-- The production three-element lookup has exactly rows 1008/1010/1012. -/
theorem value_selectors_refines
    (s : Selectors) (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out : Array aspis_core.field.QM31 3#usize, valueSelectorsSource s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.copySelectorRow (absSelectors s)
        ⟨1008+2*j.val,by have := j.isLt; scalar_tac⟩) := by
  have er0 : (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK).val = 1008 :=
    (value_row_address 0#usize (by scalar_tac)).1
  have er2 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) 2#usize).val = 1010 := by
    have h := (value_row_address 2#usize (by scalar_tac)).2
    simpa only [show (2#usize).val = 2 from by scalar_tac, Nat.reduceAdd] using h
  have er4 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) 4#usize).val = 1012 := by
    have h := (value_row_address 4#usize (by scalar_tac)).2
    simpa only [show (4#usize).val = 4 from by scalar_tac, Nat.reduceAdd] using h
  obtain ⟨r0,h0,c0,e0⟩ := selector_row_refines s _ (by rw [er0]; omega) ch cl
  obtain ⟨r2,h2,c2,e2⟩ := selector_row_refines s _ (by rw [er2]; omega) ch cl
  obtain ⟨r4,h4,c4,e4⟩ := selector_row_refines s _ (by rw [er4]; omega) ch cl
  have hout : valueSelectorsSource s = .ok (Array.make 3#usize [r0,r2,r4]) := by
    simp only [valueSelectorsSource, lift, h0, h2, h4, bind_ok]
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
    rcases cases with rfl | rfl | rfl
    · simp only [arrayAt,Array.make,Array.from_val,List.getElem_cons_zero,e0]
      exact congrArg _ (Fin.ext er0)
    · simp only [arrayAt,Array.make,Array.from_val,List.getElem_cons_succ,List.getElem_cons_zero,e2]
      exact congrArg _ (Fin.ext er2)
    · simp only [arrayAt,Array.make,Array.from_val,List.getElem_cons_succ,List.getElem_cons_zero,e4]
      exact congrArg _ (Fin.ext er4)

#print axioms value_row_address
#print axioms value_selectors_refines
end AspisRefine.Semantic

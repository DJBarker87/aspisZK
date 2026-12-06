import AspisSemBSourceArray
import AspisSemBTagDot
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBGroupKey semBTagDotValue

def semBScratchAbs (s : Slice aspis_core.field.QM31) (n : Nat) : QM31Exact :=
  absQM31 (s.val.getD n aspis_core.field.QM31.ZERO)

theorem semB_scratch_abs (s : Slice aspis_core.field.QM31) (n : Nat) (h : n<s.val.length) :
    semBScratchAbs s n=absQM31 s.val[n] := by
  simp [semBScratchAbs,List.getD,h]

/-- The actual tag-value from_fn array, including its zero-padded tail. -/
theorem semB_tensor_tags (s : Selectors) (scratch : Slice aspis_core.field.QM31)
    (start count : Usize) (hb : start.val+count.val≤30)
    (cs : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,scratch,start,s)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if h : j.val<count.val then
        semBTagDotValue s ⟨start.val+j.val,by omega⟩ else 0 := by
  let model := fun k => if h : k<count.val then semBTagDotValue s ⟨start.val+k,by omega⟩ else 0
  obtain ⟨out,ho,co,eo⟩ := semB_array_from_fn (N:=4#usize)
    finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (count,scratch,start,s) model (by
      intro k hk
      by_cases h : k.val<count.val
      · let addr := Usize.wrapping_add start k
        have ea : addr.val=start.val+k.val := semB_add_table _ _ (by scalar_tac)
        obtain ⟨v,hv,cv,ev⟩ := SemBFact_copy_tag_dot addr s (by rw [ea]; omega) cs
        dsimp only [addr] at hv
        refine ⟨v,?_,cv,?_⟩
        · simp! only [finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show k<count from h,ite_true,lift,bind_ok,copy_tag_coordinate_value,hv]
        · simpa only [model,dif_pos h,ea] using ev
      · refine ⟨aspis_core.field.QM31.ZERO,?_,qm31_zero_canon,?_⟩
        · simp! only [finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show ¬k<count from h,ite_false]
        · simp only [model,dif_neg h,absQM31_zero])
  exact ⟨out,ho,co,eo⟩

/-- The actual weight-value from_fn array, reading the proved scratch region. -/
theorem semB_tensor_weights (scratch : Slice aspis_core.field.QM31)
    (start count : Usize) (hb : start.val+count.val≤30) (hs : 103≤scratch.val.length)
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val]) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,scratch,start)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if j.val<count.val then semBScratchAbs scratch (30+start.val+j.val) else 0 := by
  let model := fun k => if k<count.val then semBScratchAbs scratch (30+start.val+k) else 0
  obtain ⟨out,ho,co,eo⟩ := semB_array_from_fn (N:=4#usize)
    finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (count,scratch,start) model (by
      intro k hk
      by_cases h : k.val<count.val
      · let base := Usize.wrapping_add COPY_SELECTOR_TENSOR_WEIGHT_OFFSET start
        let addr := Usize.wrapping_add base k
        have eb : base.val=30+start.val := by
          unfold base
          rw [COPY_SELECTOR_TENSOR_WEIGHT_OFFSET]
          exact semB_add_table _ _ (by scalar_tac)
        have ea : addr.val=30+start.val+k.val := by
          rw [semB_add_table _ _ (by rw [eb]; scalar_tac),eb]
        have ba : addr.val<scratch.val.length := by rw [ea]; omega
        have hread := semB_slice_index scratch addr ba
        dsimp only [addr,base] at hread
        refine ⟨scratch.val[addr.val],?_,cs ⟨addr.val,ba⟩,?_⟩
        · simp! only [finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show k<count from h,ite_true,lift,bind_ok,hread]
          rfl
        · simp only [model,if_pos h]
          simpa only [ea] using (semB_scratch_abs scratch (30+start.val+k.val) (by omega)).symm
      · refine ⟨aspis_core.field.QM31.ZERO,?_,qm31_zero_canon,?_⟩
        · simp! only [finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show ¬k<count from h,ite_false]
        · simp only [model,if_neg h,absQM31_zero])
  exact ⟨out,ho,co,eo⟩

/-- The actual low-selector from_fn array, at the frozen group-local keys. -/
theorem semB_tensor_lows (s : Selectors) (start count : Usize) (hb : start.val+count.val≤30)
    (cs : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (count,s,start)=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=if h : j.val<count.val then
        absQM31 (arrayAt s.low (semBGroupKey ⟨start.val+j.val,by omega⟩).2) else 0 := by
  let model := fun k => if h : k<count.val then
    absQM31 (arrayAt s.low (semBGroupKey ⟨start.val+k,by omega⟩).2) else 0
  obtain ⟨out,ho,co,eo⟩ := semB_array_from_fn (N:=4#usize)
    finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (count,s,start) model (by
      intro k hk
      by_cases h : k.val<count.val
      · let addr := Usize.wrapping_add start k
        have ea : addr.val=start.val+k.val := semB_add_table _ _ (by scalar_tac)
        let c : Fin 30 := ⟨addr.val,by rw [ea]; omega⟩
        let localIndex := core.convert.num.FromUsizeU8.from (arrayAt COPY_GROUP_LOCAL_COORDINATE_LOCALS ⟨addr.val,by have := c.isLt; scalar_tac⟩)
        have el : localIndex.val=(semBGroupKey c).2.val := by
          rw [core.convert.num.FromUsizeU8.from_val_eq]
          exact (semB_group_key_source c).2
        have bl : localIndex.val<16 := by rw [el]; exact (semBGroupKey c).2.isLt
        let v := arrayAt s.low ⟨localIndex.val,by scalar_tac⟩
        have hread := array_index_at COPY_GROUP_LOCAL_COORDINATE_LOCALS addr (by have := c.isLt; scalar_tac)
        dsimp only [addr] at hread
        have hlow := array_index_at s.low localIndex (by scalar_tac)
        dsimp only [localIndex,addr] at hlow
        refine ⟨v,?_,cs _,?_⟩
        · simp! only [finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show k<count from h,ite_true,lift,bind_ok,
            hread,hlow]
          rfl
        · simp only [model,dif_pos h]
          have ec : c=⟨start.val+k.val,by omega⟩ := Fin.ext ea
          have je : (⟨localIndex.val,by scalar_tac⟩ : Fin (16#usize).val)=(semBGroupKey ⟨start.val+k.val,by omega⟩).2 := by
            apply Fin.ext
            change localIndex.val=_
            rw [el,ec]
          change absQM31 (arrayAt s.low ⟨localIndex.val,by scalar_tac⟩)=_
          rw [je]
      · refine ⟨aspis_core.field.QM31.ZERO,?_,qm31_zero_canon,?_⟩
        · simp! only [finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            show ¬k<count from h,ite_false]
        · simp only [model,dif_neg h,absQM31_zero])
  exact ⟨out,ho,co,eo⟩

#check semB_scratch_abs
#print axioms semB_scratch_abs
#check semB_tensor_tags
#print axioms semB_tensor_tags
#check semB_tensor_weights
#print axioms semB_tensor_weights
#check semB_tensor_lows
#print axioms semB_tensor_lows
end AspisRefine.Semantic

import AspisSemanticCompositionRead
import AspisSemanticFinishArithmeticSource
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Actual finish openings projection, with exact physical row-zero addresses. -/
theorem finish_openings_read (H : Oracle)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize (r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨0+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<16 then
    arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨0+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=16#usize)
    (r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims value (by
    intro i hi
    simp only [r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok,
      array_index_at claims 0#usize (by scalar_tac)]
    rw [array_index_at _ i (by scalar_tac)]
    simp only [show (0#usize).val=0 from rfl,bind_ok,value,dif_pos (show i.val<16 from hi),Nat.zero_add])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<16 from j.isLt)] using he j
#print axioms finish_openings_read

/-- Actual finish mask projection, with exact physical row-zero addresses. -/
theorem finish_mask_read (H : Oracle)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ out : Array aspis_core.field.QM31 10#usize,
      core.array.from_fn 10#usize (r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨16+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<10 then
    arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨16+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=10#usize)
    (r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims value (by
    intro i hi
    have e : (Usize.wrapping_add 16#usize i).val=16+i.val := by
      rw [Usize.wrapping_add_val_eq]
      simp only [show (16#usize).val=16 from by scalar_tac]
      apply Nat.mod_eq_of_lt
      rw [UScalar.size_def]
      change 16+i.val < 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> scalar_tac
    simp only [r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok,
      array_index_at claims 0#usize (by scalar_tac)]
    rw [array_index_at _ (Usize.wrapping_add 16#usize i) (by rw [e]; scalar_tac)]
    simp only [show (0#usize).val=0 from rfl,bind_ok,e,value,dif_pos (show i.val<10 from hi),Nat.zero_add])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<10 from j.isLt)] using he j
#print axioms finish_mask_read
end AspisRefine.Semantic

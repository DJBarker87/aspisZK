import AspisSemBResultSuccess
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Allocation and all 272 endpoint updates from the source's zero scratch. -/
theorem SemBFact_copy_tensor_build (selectors : Selectors) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1)
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) :
    ∃ out, (do
      let v ← alloc.vec.from_elem aspis_core.field.QM31.Insts.CoreCloneClone
        aspis_core.field.QM31.ZERO COPY_SELECTOR_TENSOR_SCRATCH
      evaluate_with_selectors_loop selectors index variant v 0#usize)=.ok out ∧
      ∃ hl : out.val.length=103,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin 103,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          semBTensorSuffix selectors index.val (semBCopyVariant variant) 0 j.val := by
  have spec := alloc.vec.from_elem_spec aspis_core.field.QM31.Insts.CoreCloneClone
    aspis_core.field.QM31.ZERO COPY_SELECTOR_TENSOR_SCRATCH (by rfl)
  obtain ⟨v,hv,ev⟩ := semB_result_success spec
  have len : v.val.length=103 := by rw [ev.1,List.length_replicate,COPY_SELECTOR_TENSOR_SCRATCH]; scalar_tac
  have cv : ∀ j : Fin v.val.length, CanonQM31 v.val[j.val] := by
    intro j
    have h : v.val[j.val]=aspis_core.field.QM31.ZERO := by
      simp only [ev.1,List.getElem_replicate]
    rw [h]; exact qm31_zero_canon
  obtain ⟨out,ho,hlo,co,eo⟩ := SemBFact_copy_tensor_loop selectors index variant v 0#usize (by omega) cv ch
  refine ⟨out,?_,hlo.trans len,co,?_⟩
  · simp only [hv,bind_tc_eq,bind_ok,ho]
  · intro j
    have h : v.val[j.val]'(by rw [len]; exact j.isLt)=aspis_core.field.QM31.ZERO := by
      simp only [ev.1,List.getElem_replicate]
    simpa only [h,absQM31_zero,zero_add,show (0#usize).val=0 from by scalar_tac] using eo ⟨j.val,by rw [len]; exact j.isLt⟩

#check SemBFact_copy_tensor_build
#print axioms SemBFact_copy_tensor_build
end AspisRefine.Semantic

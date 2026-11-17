import AspisSemBFinishRow
import AspisSemBTensorBuild
import AspisSamplerCanonical
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTensorSuffix semBTensorValueGroup semBTensorWeightGroup semBTensorPatternGroup semBModelCopyRow

/-- The literal allocate/build/finish fragment in evaluate_with_selectors. -/
def semBCopyTensorSource (patterns : Array aspis_core.field.QM31 14#usize) (s : Selectors)
    (index : U64) (variant : PoolV1PairForestCompiledVariantV1) := do
  let scratch ← alloc.vec.from_elem aspis_core.field.QM31.Insts.CoreCloneClone aspis_core.field.QM31.ZERO COPY_SELECTOR_TENSOR_SCRATCH
  let scratch ← evaluate_with_selectors_loop s index variant scratch 0#usize
  finish_selector_tensor_basis (alloc.vec.Vec.deref scratch) patterns s

/-- Complete emitted tensor fragment and equality with the unchanged link fold.
No source-success, coordinate-invariant or model-equality premise remains. -/
theorem SemBFact_copy_tensor (patterns : Array aspis_core.field.QM31 14#usize) (s : Selectors)
    (index : U64) (variant : PoolV1PairForestCompiledVariantV1)
    (cp : ∀ j, CanonQM31 (arrayAt patterns j))
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ values weights, semBCopyTensorSource patterns s index variant=.ok (values,weights) ∧
      (∀ j, CanonQM31 (arrayAt values j)) ∧ (∀ j, CanonQM31 (arrayAt weights j)) ∧
      semBCopyRow (semBFinishRow values weights)=
        semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index.val (semBCopyVariant variant) := by
  obtain ⟨scratch,hbuild,hlen,cs,es⟩ := SemBFact_copy_tensor_build s index variant ch
  obtain ⟨⟨values,weights⟩,hf,cv,cw,ev,ew⟩ := SemBFact_finish_selector_tensor_basis scratch.slice patterns s (by change 103≤scratch.val.length; omega) cs cp ch cl
  have hs : ∀ j : Fin 103, semBScratchAbs scratch.slice j.val=semBTensorSuffix s index.val (semBCopyVariant variant) 0 j.val := by
    intro j
    rw [semB_scratch_abs scratch.slice j.val (by change j.val<scratch.val.length; rw [hlen]; exact j.isLt)]
    exact es j
  refine ⟨values,weights,?_,cv,cw,semB_finish_row_model scratch.slice s patterns index.val (semBCopyVariant variant) values weights ev ew hs⟩
  obtain ⟨initial,hi,hloop⟩ := Relation.bind_ok_inv _ _ _ hbuild
  have hd : alloc.vec.Vec.deref scratch=scratch.slice := by
    apply Slice.ext
    simp only [alloc.vec.Vec.deref,Slice.from_val]
    rfl
  simp only [semBCopyTensorSource,hi,hloop,hd,hf,bind_tc_eq,bind_ok]

#check SemBFact_copy_tensor
#print axioms SemBFact_copy_tensor
end AspisRefine.Semantic

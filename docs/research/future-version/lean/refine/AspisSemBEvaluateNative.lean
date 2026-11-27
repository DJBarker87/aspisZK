import AspisSemBTensor
import AspisSemBInterfaces
import AspisSemBActive
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTensorSuffix semBTensorValueGroup semBTensorWeightGroup semBTensorPatternGroup
  semBModelCopyRow R0P.copyLinks R0P.copyEvaluateWithSelectors R0P.copyActiveLiteral R0P.copyResidual

/-- Full emitted copy evaluator on its canonical field-input domain, with
arbitrary native append index and either compiled variant. -/
theorem SemBFact_evaluate_with_selectors_native
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors)
    (lambda chi : aspis_core.field.QM31) (index : U64) (variant : PoolV1PairForestCompiledVariantV1)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (ch1 : CanonQM31 h1)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (clam : CanonQM31 lambda) (cchi : CanonQM31 chi) :
    ∃ out, evaluate_with_selectors a h1 s lambda chi index variant=.ok out ∧
      CanonQM31 out.residual ∧ CanonQM31 out.active ∧
      absQM31 out.residual=(R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j)) (absQM31 h1)
        (absSelectors s) (absQM31 lambda) (absQM31 chi) index.val (semBCopyVariant variant)).1 ∧
      absQM31 out.active=R0P.copyActiveLiteral (absSelectors s) := by
  obtain ⟨patterns,hp,cp,ep⟩ := SemBFact_pattern_values ContractMap a lambda ca clam
  obtain ⟨values,weights,ht,cv,cw,rowEq⟩ := SemBFact_copy_tensor patterns s index variant cp ch cl
  unfold semBCopyTensorSource at ht
  obtain ⟨initial,hi,hnext⟩ := Relation.bind_ok_inv _ _ _ ht
  obtain ⟨scratch,hloop,hf⟩ := Relation.bind_ok_inv _ _ _ hnext
  let row := semBFinishRow values weights
  have cpv : ∀ j, CanonQM31 (arrayAt row.producer_values j) := by
    intro j; fin_cases j <;> first | exact cv ⟨0,by scalar_tac⟩ | exact cv ⟨1,by scalar_tac⟩
  have cpw : ∀ j, CanonQM31 (arrayAt row.producer_weights j) := by
    intro j; fin_cases j <;> first | exact cw ⟨0,by scalar_tac⟩ | exact cw ⟨1,by scalar_tac⟩
  have ccv : ∀ j, CanonQM31 (arrayAt row.consumer_values j) := by
    intro j; fin_cases j <;> first | exact cv ⟨2,by scalar_tac⟩ | exact cv ⟨3,by scalar_tac⟩
  have ccw : ∀ j, CanonQM31 (arrayAt row.consumer_weights j) := by
    intro j; fin_cases j <;> first | exact cw ⟨2,by scalar_tac⟩ | exact cw ⟨3,by scalar_tac⟩
  obtain ⟨active,ha,cactive,ea⟩ := SemBFact_Selectors_active s ch cl
  obtain ⟨residual,hr,cresidual,er⟩ := SemBFact_copy_residual row h1 chi cpv cpw ccv ccw ch1 cchi
  obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines active residual cactive cresidual
  refine ⟨⟨out,active⟩,?_,co,cactive,?_,ea⟩
  · simp only [evaluate_with_selectors,hp,hi,hloop,hf,bind_tc_eq,bind_ok,ha]
    change (do
      let q0 ← Array.index_usize values 0#usize
      let q1 ← Array.index_usize values 1#usize
      let q2 ← Array.index_usize values 2#usize
      let q3 ← Array.index_usize values 3#usize
      let w0 ← Array.index_usize weights 0#usize
      let w1 ← Array.index_usize weights 1#usize
      let w2 ← Array.index_usize weights 2#usize
      let w3 ← Array.index_usize weights 3#usize
      let r ← copy_residual
        { producer_values := Array.make 2#usize [q0,q1]
          producer_weights := Array.make 2#usize [w0,w1]
          consumer_values := Array.make 2#usize [q2,q3]
          consumer_weights := Array.make 2#usize [w2,w3] } h1 chi
      let v ← aspis_core.field.QM31.mul active r
      .ok (⟨v,active⟩ : PoolV1PairForestCompiledCopyTerminalV1))=.ok ⟨out,active⟩
    simp only [array_index_at values 0#usize (by scalar_tac),array_index_at values 1#usize (by scalar_tac),
      array_index_at values 2#usize (by scalar_tac),array_index_at values 3#usize (by scalar_tac),
      array_index_at weights 0#usize (by scalar_tac),array_index_at weights 1#usize (by scalar_tac),
      array_index_at weights 2#usize (by scalar_tac),array_index_at weights 3#usize (by scalar_tac),bind_tc_eq,bind_ok]
    change (do let r ← copy_residual row h1 chi
               let v ← aspis_core.field.QM31.mul active r
               .ok (⟨v,active⟩ : PoolV1PairForestCompiledCopyTerminalV1))=.ok ⟨out,active⟩
    simp only [hr,ho,bind_tc_eq,bind_ok]
  · rw [eo,er,ea]
    change R0P.copyActiveLiteral (absSelectors s)*R0P.copyResidual (semBCopyRow (semBFinishRow values weights)) (absQM31 h1) (absQM31 chi)=_
    rw [rowEq]
    have pe : (fun j => absQM31 (arrayAt patterns j))=R0P.copyPatternValuesLiteral (fun j => absQM31 (arrayAt a j)) (absQM31 lambda) := funext ep
    calc
      _=R0P.copyActiveLiteral (absSelectors s)*R0P.copyResidual
          (semBModelCopyRow (R0P.copyPatternValuesLiteral (fun j => absQM31 (arrayAt a j)) (absQM31 lambda))
            (absSelectors s) index.val (semBCopyVariant variant)) (absQM31 h1) (absQM31 chi) :=
        congrArg (fun patterns : Fin 14 → QM31Exact => R0P.copyActiveLiteral (absSelectors s)*
          R0P.copyResidual (semBModelCopyRow patterns (absSelectors s) index.val (semBCopyVariant variant)) (absQM31 h1) (absQM31 chi)) pe
      _=_ := by
        unfold R0P.copyEvaluateWithSelectors semBModelCopyRow semBModelCopyStep
        rfl

#check SemBFact_evaluate_with_selectors_native
#print axioms SemBFact_evaluate_with_selectors_native
end AspisRefine.Semantic

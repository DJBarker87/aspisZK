import AspisSemBArraySmall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBCopyRow (row : CopyRowExtension) : R0P.CopyRowExtension QM31Exact :=
  ⟨fun j => absQM31 (arrayAt row.producer_values j),fun j => absQM31 (arrayAt row.producer_weights j),
    fun j => absQM31 (arrayAt row.consumer_values j),fun j => absQM31 (arrayAt row.consumer_weights j)⟩

/-- The complete emitted polynomial residual; it has no inverse/nonzero domain. -/
theorem SemBFact_copy_residual (row : CopyRowExtension) (helper chi : aspis_core.field.QM31)
    (cpv : ∀ j, CanonQM31 (arrayAt row.producer_values j))
    (cpw : ∀ j, CanonQM31 (arrayAt row.producer_weights j))
    (ccv : ∀ j, CanonQM31 (arrayAt row.consumer_values j))
    (ccw : ∀ j, CanonQM31 (arrayAt row.consumer_weights j))
    (ch : CanonQM31 helper) (cc : CanonQM31 chi) :
    ∃ out, copy_residual row helper chi=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyResidual (semBCopyRow row) (absQM31 helper) (absQM31 chi) := by
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_sub_refines chi (arrayAt row.producer_values ⟨0,by scalar_tac⟩) cc (cpv _)
  obtain ⟨q3,hq3,cq3,eq3⟩ := qm31_sub_refines chi (arrayAt row.producer_values ⟨1,by scalar_tac⟩) cc (cpv _)
  obtain ⟨q5,hq5,cq5,eq5⟩ := qm31_sub_refines chi (arrayAt row.consumer_values ⟨0,by scalar_tac⟩) cc (ccv _)
  obtain ⟨q7,hq7,cq7,eq7⟩ := qm31_sub_refines chi (arrayAt row.consumer_values ⟨1,by scalar_tac⟩) cc (ccv _)
  obtain ⟨producer_denominator,hproducer_denominator,cproducer_denominator,eproducer_denominator⟩ := qm31_mul_refines q1 q3 cq1 cq3
  obtain ⟨consumer_denominator,hconsumer_denominator,cconsumer_denominator,econsumer_denominator⟩ := qm31_mul_refines q5 q7 cq5 cq7
  obtain ⟨q13,hq13,cq13,eq13⟩ := qm31_mul_refines (arrayAt row.producer_weights ⟨0,by scalar_tac⟩) q3 (cpw _) cq3
  obtain ⟨q15,hq15,cq15,eq15⟩ := qm31_mul_refines (arrayAt row.producer_weights ⟨1,by scalar_tac⟩) q1 (cpw _) cq1
  obtain ⟨producer_numerator,hproducer_numerator,cproducer_numerator,eproducer_numerator⟩ := qm31_add_refines q13 q15 cq13 cq15
  obtain ⟨q17,hq17,cq17,eq17⟩ := qm31_mul_refines (arrayAt row.consumer_weights ⟨0,by scalar_tac⟩) q7 (ccw _) cq7
  obtain ⟨q19,hq19,cq19,eq19⟩ := qm31_mul_refines (arrayAt row.consumer_weights ⟨1,by scalar_tac⟩) q5 (ccw _) cq5
  obtain ⟨consumer_numerator,hconsumer_numerator,cconsumer_numerator,econsumer_numerator⟩ := qm31_add_refines q17 q19 cq17 cq19
  obtain ⟨q20,hq20,cq20,eq20⟩ := qm31_mul_refines helper consumer_denominator ch cconsumer_denominator
  obtain ⟨q21,hq21,cq21,eq21⟩ := qm31_add_refines q20 consumer_numerator cq20 cconsumer_numerator
  obtain ⟨q22,hq22,cq22,eq22⟩ := qm31_mul_refines producer_denominator q21 cproducer_denominator cq21
  obtain ⟨q23,hq23,cq23,eq23⟩ := qm31_mul_refines consumer_denominator producer_numerator cconsumer_denominator cproducer_numerator
  obtain ⟨unmuted,hunmuted,cunmuted,eunmuted⟩ := qm31_sub_refines q22 q23 cq22 cq23
  obtain ⟨q24,hq24,cq24,eq24⟩ := qm31_mul_refines producer_denominator consumer_denominator cproducer_denominator cconsumer_denominator
  obtain ⟨out,hout,cout,eout⟩ := qm31_mul_refines q24 unmuted cq24 cunmuted
  refine ⟨out,?_,cout,?_⟩
  · simp only [copy_residual,semB_read2_0,semB_read2_1]
    simp only [array_index_at row.producer_values 0#usize (by scalar_tac),
      hq1,
      array_index_at row.producer_values 1#usize (by scalar_tac),
      hq3,
      array_index_at row.consumer_values 0#usize (by scalar_tac),
      hq5,
      array_index_at row.consumer_values 1#usize (by scalar_tac),
      hq7,
      hproducer_denominator,
      hconsumer_denominator,
      array_index_at row.producer_weights 0#usize (by scalar_tac),
      hq13,
      array_index_at row.producer_weights 1#usize (by scalar_tac),
      hq15,
      hproducer_numerator,
      array_index_at row.consumer_weights 0#usize (by scalar_tac),
      hq17,
      array_index_at row.consumer_weights 1#usize (by scalar_tac),
      hq19,
      hconsumer_numerator,
      hq20,
      hq21,
      hq22,
      hq23,
      hunmuted,
      hq24,
      hout,
      Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,
      show (0#usize).val=0 from by scalar_tac,
      show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,
      List.getElem?_cons_zero,List.getElem?_cons_succ,bind_tc_eq,bind_ok]
  · rw [eout,eq24,eunmuted,eq23,eq22,eq21,eq20,econsumer_numerator,eq19,eq17,eproducer_numerator,eq15,eq13,econsumer_denominator,eproducer_denominator,eq7,eq5,eq3,eq1]
    unfold R0P.copyResidual R0P.copyDenomProd R0P.copyResidualUnmuted semBCopyRow
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
    congr 1

#check SemBFact_copy_residual
#print axioms SemBFact_copy_residual
end AspisRefine.Semantic

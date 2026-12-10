import I3CopyPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_residual_readback
    (row : aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension)
    (helper chi out : aspis_core.field.QM31)
    (hpv : ∀ y ∈ row.producer_values.val, CanonQM31 y)
    (hpw : ∀ y ∈ row.producer_weights.val, CanonQM31 y)
    (hcv : ∀ y ∈ row.consumer_values.val, CanonQM31 y)
    (hcw : ∀ y ∈ row.consumer_weights.val, CanonQM31 y)
    (c_helper : CanonQM31 helper) (c_chi : CanonQM31 chi)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual row helper chi=ok out) :
    CanonQM31 out ∧ absQM31 out=copyResidualFormula (absQM31 chi) (absQM31 helper)
      (absQM31 row.producer_values[0]!) (absQM31 row.producer_values[1]!)
      (absQM31 row.consumer_values[0]!) (absQM31 row.consumer_values[1]!)
      (absQM31 row.producer_weights[0]!) (absQM31 row.producer_weights[1]!)
      (absQM31 row.consumer_weights[0]!) (absQM31 row.consumer_weights[1]!) := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual at success
  obtain ⟨q0,h_q0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h_q1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h_q2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h_q3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,h_q4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,h_q5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,h_q6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,h_q7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q8,h_q8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q9,h_q9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pd,h_pd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q10,h_q10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q11,h_q11,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cd,h_cd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q12,h_q12,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q13,h_q13,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q14,h_q14,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q15,h_q15,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pn,h_pn,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q16,h_q16,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q17,h_q17,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q18,h_q18,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q19,h_q19,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cn,h_cn,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q20,h_q20,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q21,h_q21,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q22,h_q22,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q23,h_q23,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨unmuted,h_unmuted,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q24,h_q24,success⟩ := I1.bind_returns _ _ _ success
  have e_q0 := I2.index_read row.producer_values 0#usize q0 h_q0
  have c_q0 := I1.array_index_preserves CanonQM31 row.producer_values hpv 0#usize q0 h_q0
  obtain ⟨c_q1,e_q1⟩ := returned_total (qm31_sub_refines chi q0 c_chi c_q0) h_q1
  have e_q2 := I2.index_read row.producer_values 1#usize q2 h_q2
  have c_q2 := I1.array_index_preserves CanonQM31 row.producer_values hpv 1#usize q2 h_q2
  obtain ⟨c_q3,e_q3⟩ := returned_total (qm31_sub_refines chi q2 c_chi c_q2) h_q3
  have e_q4 := I2.index_read row.consumer_values 0#usize q4 h_q4
  have c_q4 := I1.array_index_preserves CanonQM31 row.consumer_values hcv 0#usize q4 h_q4
  obtain ⟨c_q5,e_q5⟩ := returned_total (qm31_sub_refines chi q4 c_chi c_q4) h_q5
  have e_q6 := I2.index_read row.consumer_values 1#usize q6 h_q6
  have c_q6 := I1.array_index_preserves CanonQM31 row.consumer_values hcv 1#usize q6 h_q6
  obtain ⟨c_q7,e_q7⟩ := returned_total (qm31_sub_refines chi q6 c_chi c_q6) h_q7
  have e_q8 : q8=q1 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q1,q3,q5,q7]) 0#usize q8 h_q8
  have c_q8 : CanonQM31 q8 := by rw [e_q8]; exact c_q1
  have e_q9 : q9=q3 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q1,q3,q5,q7]) 1#usize q9 h_q9
  have c_q9 : CanonQM31 q9 := by rw [e_q9]; exact c_q3
  obtain ⟨c_pd,e_pd⟩ := returned_total (qm31_mul_refines q8 q9 c_q8 c_q9) h_pd
  have e_q10 : q10=q5 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q1,q3,q5,q7]) 2#usize q10 h_q10
  have c_q10 : CanonQM31 q10 := by rw [e_q10]; exact c_q5
  have e_q11 : q11=q7 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q1,q3,q5,q7]) 3#usize q11 h_q11
  have c_q11 : CanonQM31 q11 := by rw [e_q11]; exact c_q7
  obtain ⟨c_cd,e_cd⟩ := returned_total (qm31_mul_refines q10 q11 c_q10 c_q11) h_cd
  have e_q12 := I2.index_read row.producer_weights 0#usize q12 h_q12
  have c_q12 := I1.array_index_preserves CanonQM31 row.producer_weights hpw 0#usize q12 h_q12
  obtain ⟨c_q13,e_q13⟩ := returned_total (qm31_mul_refines q12 q9 c_q12 c_q9) h_q13
  have e_q14 := I2.index_read row.producer_weights 1#usize q14 h_q14
  have c_q14 := I1.array_index_preserves CanonQM31 row.producer_weights hpw 1#usize q14 h_q14
  obtain ⟨c_q15,e_q15⟩ := returned_total (qm31_mul_refines q14 q8 c_q14 c_q8) h_q15
  obtain ⟨c_pn,e_pn⟩ := returned_total (qm31_add_refines q13 q15 c_q13 c_q15) h_pn
  have e_q16 := I2.index_read row.consumer_weights 0#usize q16 h_q16
  have c_q16 := I1.array_index_preserves CanonQM31 row.consumer_weights hcw 0#usize q16 h_q16
  obtain ⟨c_q17,e_q17⟩ := returned_total (qm31_mul_refines q16 q11 c_q16 c_q11) h_q17
  have e_q18 := I2.index_read row.consumer_weights 1#usize q18 h_q18
  have c_q18 := I1.array_index_preserves CanonQM31 row.consumer_weights hcw 1#usize q18 h_q18
  obtain ⟨c_q19,e_q19⟩ := returned_total (qm31_mul_refines q18 q10 c_q18 c_q10) h_q19
  obtain ⟨c_cn,e_cn⟩ := returned_total (qm31_add_refines q17 q19 c_q17 c_q19) h_cn
  obtain ⟨c_q20,e_q20⟩ := returned_total (qm31_mul_refines helper cd c_helper c_cd) h_q20
  obtain ⟨c_q21,e_q21⟩ := returned_total (qm31_add_refines q20 cn c_q20 c_cn) h_q21
  obtain ⟨c_q22,e_q22⟩ := returned_total (qm31_mul_refines pd q21 c_pd c_q21) h_q22
  obtain ⟨c_q23,e_q23⟩ := returned_total (qm31_mul_refines cd pn c_cd c_pn) h_q23
  obtain ⟨c_unmuted,e_unmuted⟩ := returned_total (qm31_sub_refines q22 q23 c_q22 c_q23) h_unmuted
  obtain ⟨c_q24,e_q24⟩ := returned_total (qm31_mul_refines pd cd c_pd c_cd) h_q24
  obtain ⟨co,eo⟩ := returned_total (qm31_mul_refines q24 unmuted c_q24 c_unmuted) success
  refine ⟨co,?_⟩
  rw [eo]
  simp only [e_q24,e_unmuted,e_q23,e_q22,e_q21,e_q20,e_cn,e_q19,e_q18,e_q17,e_q16,e_pn,e_q15,e_q14,e_q13,e_q12,e_cd,e_q11,e_q10,e_pd,e_q9,e_q8,e_q7,e_q6,e_q5,e_q4,e_q3,e_q2,e_q1,e_q0,copyResidualFormula,show (0#usize).val=0 from rfl,show (1#usize).val=1 from rfl]

#print axioms copy_residual_readback
end I3

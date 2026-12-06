import I3SemanticScheduleModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem semanticSchedulePolynomial_degree (variant : SemanticVariant) (high low opening : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (opening j).natDegree ≤ 1) : ∀ j,
    ((semanticSchedulePolynomial variant high low opening).1 j).natDegree ≤ 3 ∧
    ((semanticSchedulePolynomial variant high low opening).2 j).natDegree ≤ 3 := by
  let p_nodes := highRangePolynomial high 4 21+highRangePolynomial high 33 24
  let p_q := high 0
  let p_q1 := high 1
  let p_q2 := p_q+p_q1
  let p_q3 := high 25
  let p_q4 := p_q2+p_q3
  let p_q5 := high 30
  let p_first_common := p_q4+p_q5
  let p_q6 := high 27
  let p_q7 := high 28
  let p_q8 := high 29
  let p_transfer_first := initialVariantPolynomial variant p_q6 p_q7 p_q8 0
  let p_fixed := initialVariantPolynomial variant p_q6 p_q7 p_q8 1
  let p_private_chunk_eight := initialVariantPolynomial variant p_q6 p_q7 p_q8 2
  let p_private_chunk_two := initialVariantPolynomial variant p_q6 p_q7 p_q8 3
  let p_q9 := low 0
  let p_q10 := p_first_common+p_transfer_first
  let p_q11 := p_q10+p_fixed
  let p_full_initial_selector := p_q9*p_q11
  let p_rate_initial_selector := p_q9*p_nodes
  let p_q12 := p_full_initial_selector+p_rate_initial_selector
  let p_initial := initialLanePolynomial p_q12 p_full_initial_selector opening
  let p_q13 := p_q1+p_q5
  let p_note_first := p_q13+p_transfer_first
  let p_q14 := p_q*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_OWNER_KEY))
  let p_q15 := p_note_first*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_NOTE))
  let p_q16 := p_q14+p_q15
  let p_q17 := p_q3*C (baseToQ (absM31 aspis_statement.spend.DOMAIN_NULLIFIER))
  let p_domain := p_q16+p_q17
  let p_q18 := p_q*C (baseToQ (absM31 8#u32))
  let p_q19 := p_note_first*C (baseToQ (absM31 18#u32))
  let p_q20 := p_q18+p_q19
  let p_q21 := p_q3*C (baseToQ (absM31 16#u32))
  let p_length := p_q20+p_q21
  let p_q22 := p_initial 8
  let p_q23 := p_q9*p_domain
  let p_q24 := p_q22-p_q23
  let p_initial1 := updatePolynomial p_initial 8 p_q24
  let p_q25 := p_initial1 9
  let p_q26 := p_q9*p_length
  let p_q27 := p_q25-p_q26
  let p_initial2 := updatePolynomial p_initial1 9 p_q27
  let p_q28 := p_q+p_q1
  let p_q29 := high 2
  let p_q30 := p_q28+p_q29
  let p_q31 := p_q30+p_q3
  let p_q32 := high 26
  let p_q33 := p_q31+p_q32
  let p_q34 := p_q33+p_q5
  let p_q35 := high 31
  let p_chunk_eight := p_q34+p_q35
  let p_q36 := high 3
  let p_q37 := high 32
  let p_chunk_two := p_q36+p_q37
  let p_chunk_eight1 := p_chunk_eight+p_private_chunk_eight
  let p_chunk_two1 := p_chunk_two+p_private_chunk_two
  let p_q38 := low 12
  let p_absorption := absorptionLanePolynomial p_q38 p_fixed p_chunk_two1 p_chunk_eight1 p_nodes opening
  have d_nodes : p_nodes.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (highRangePolynomial_degree high 4 21 1 hh) (highRangePolynomial_degree high 33 24 1 hh))
  have d_q : p_q.natDegree ≤ 1 := hh 0
  have d_q1 : p_q1.natDegree ≤ 1 := hh 1
  have d_q2 : p_q2.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q3 : p_q3.natDegree ≤ 1 := hh 25
  have d_q4 : p_q4.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q5 : p_q5.natDegree ≤ 1 := hh 30
  have d_first_common : p_first_common.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q6 : p_q6.natDegree ≤ 1 := hh 27
  have d_q7 : p_q7.natDegree ≤ 1 := hh 28
  have d_q8 : p_q8.natDegree ≤ 1 := hh 29
  have d_transfer_first : p_transfer_first.natDegree ≤ 1 := initialVariantPolynomial_degree variant p_q6 p_q7 p_q8 0 1 d_q6 d_q7 d_q8
  have d_fixed : p_fixed.natDegree ≤ 1 := initialVariantPolynomial_degree variant p_q6 p_q7 p_q8 1 1 d_q6 d_q7 d_q8
  have d_private_chunk_eight : p_private_chunk_eight.natDegree ≤ 1 := initialVariantPolynomial_degree variant p_q6 p_q7 p_q8 2 1 d_q6 d_q7 d_q8
  have d_private_chunk_two : p_private_chunk_two.natDegree ≤ 1 := initialVariantPolynomial_degree variant p_q6 p_q7 p_q8 3 1 d_q6 d_q7 d_q8
  have d_q9 : p_q9.natDegree ≤ 1 := hl 0
  have d_q10 : p_q10.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q11 : p_q11.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_full_initial_selector : p_full_initial_selector.natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
  have d_rate_initial_selector : p_rate_initial_selector.natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
  have d_q12 : p_q12.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_initial : ∀ j, (p_initial j).natDegree ≤ 3 := fun j => initialLanePolynomial_degree p_q12 p_full_initial_selector opening j 2 1 d_q12 d_full_initial_selector (hz j)
  have d_q13 : p_q13.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_note_first : p_note_first.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q14 : p_q14.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_q)
  have d_q15 : p_q15.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_note_first)
  have d_q16 : p_q16.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q17 : p_q17.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_q3)
  have d_domain : p_domain.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q18 : p_q18.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_q)
  have d_q19 : p_q19.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_note_first)
  have d_q20 : p_q20.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q21 : p_q21.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using d_q3)
  have d_length : p_length.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q22 : p_q22.natDegree ≤ 3 := d_initial 8
  have d_q23 : p_q23.natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
  have d_q24 : p_q24.natDegree ≤ 3 := (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have d_initial1 : ∀ j, (p_initial1 j).natDegree ≤ 3 := fun j => updatePolynomial_degree p_initial 8 p_q24 j 3 (d_initial j) d_q24
  have d_q25 : p_q25.natDegree ≤ 3 := d_initial1 9
  have d_q26 : p_q26.natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
  have d_q27 : p_q27.natDegree ≤ 3 := (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have d_initial2 : ∀ j, (p_initial2 j).natDegree ≤ 3 := fun j => updatePolynomial_degree p_initial1 9 p_q27 j 3 (d_initial1 j) d_q27
  have d_q28 : p_q28.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q29 : p_q29.natDegree ≤ 1 := hh 2
  have d_q30 : p_q30.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q31 : p_q31.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q32 : p_q32.natDegree ≤ 1 := hh 26
  have d_q33 : p_q33.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q34 : p_q34.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q35 : p_q35.natDegree ≤ 1 := hh 31
  have d_chunk_eight : p_chunk_eight.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q36 : p_q36.natDegree ≤ 1 := hh 3
  have d_q37 : p_q37.natDegree ≤ 1 := hh 32
  have d_chunk_two : p_chunk_two.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_chunk_eight1 : p_chunk_eight1.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_chunk_two1 : p_chunk_two1.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by omega)
  have d_q38 : p_q38.natDegree ≤ 1 := hl 12
  have d_absorption : ∀ j, (p_absorption j).natDegree ≤ 3 := fun j => absorptionLanePolynomial_degree p_q38 p_fixed p_chunk_two1 p_chunk_eight1 p_nodes opening j 1 1 1 d_q38 d_fixed d_chunk_two1 d_chunk_eight1 d_nodes (hz j)
  intro j
  exact ⟨d_initial2 j,d_absorption j⟩

#print axioms semanticSchedulePolynomial_degree
end I3

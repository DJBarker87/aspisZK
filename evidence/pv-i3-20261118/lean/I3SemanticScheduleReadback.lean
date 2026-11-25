import I3SemanticScheduleModel
import I3InitialLanesReadback
import I3AbsorptionReadback
import I3ArrayIndexPolynomial
import I3HighRangesReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem semantic_schedule_polynomial (platform : I1.PlatformWord64) (cloneRow : StdRangeCloneUsize19)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (initialOut absorptionOut : SixteenQ)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q)
    (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, j < 16 → (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (opening j).eval x=absQM31 openings.z[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption sp openings selectors=ok (initialOut,absorptionOut)) :
    (∀ q ∈ initialOut.val, CanonQM31 q) ∧ (∀ q ∈ absorptionOut.val, CanonQM31 q) ∧
    (∀ j, j < 16 → ((semanticSchedulePolynomial sp.variant high low opening).1 j).eval x=absQM31 initialOut[j]!) ∧
    (∀ j, j < 16 → ((semanticSchedulePolynomial sp.variant high low opening).2 j).eval x=absQM31 absorptionOut[j]!) := by
  have e9 : Usize.wrapping_add 8#usize 1#usize=9#usize := by
    apply UScalar.eq_of_val_eq
    simpa using I2.wrap_add_small platform 8#usize 1#usize (by simp)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption at success
  simp only [lift,bind_ok,aspis_statement.poseidon2.RATE,e9] at success
  obtain ⟨nodes,h_nodes,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,h_q,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h_q1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h_q2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h_q3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,h_q4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,h_q5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨first_common,h_first_common,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,h_q6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,h_q7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q8,h_q8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨transfer_first,fixed,private_chunk_eight,private_chunk_two⟩,h_variant,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q9,h_q9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q10,h_q10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q11,h_q11,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨full_initial_selector,h_full_initial_selector,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨rate_initial_selector,h_rate_initial_selector,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨full,h_full,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q12,h_q12,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨full_or_rate,h_full_or_rate,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨initial,h_initial,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q13,h_q13,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨note_first,h_note_first,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q14,h_q14,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q15,h_q15,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q16,h_q16,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q17,h_q17,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨domain,h_domain,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q18,h_q18,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q19,h_q19,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q20,h_q20,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q21,h_q21,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨length,h_length,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q22,h_q22,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q23,h_q23,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q24,h_q24,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨initial1,h_initial1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q25,h_q25,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q26,h_q26,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q27,h_q27,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨initial2,h_initial2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q28,h_q28,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q29,h_q29,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q30,h_q30,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q31,h_q31,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q32,h_q32,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q33,h_q33,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q34,h_q34,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q35,h_q35,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨chunk_eight,h_chunk_eight,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q36,h_q36,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q37,h_q37,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨chunk_two,h_chunk_two,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨chunk_eight1,h_chunk_eight1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨chunk_two1,h_chunk_two1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q38,h_q38,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨absorption,h_absorption,success⟩ := I1.bind_returns _ _ _ success
  have hOutPair := Result.ok_injective success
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
  let p_transfer_first := initialVariantPolynomial sp.variant p_q6 p_q7 p_q8 0
  let p_fixed := initialVariantPolynomial sp.variant p_q6 p_q7 p_q8 1
  let p_private_chunk_eight := initialVariantPolynomial sp.variant p_q6 p_q7 p_q8 2
  let p_private_chunk_two := initialVariantPolynomial sp.variant p_q6 p_q7 p_q8 3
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
  obtain ⟨c_nodes,e_nodes0⟩ := sum_high_polynomial cloneRow selectors _ nodes ch (by
    intro r hr
    simp only [Array.to_slice,Slice.from_val,Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> decide +kernel) high x eh h_nodes
  have e_nodes : absQM31 nodes=p_nodes.eval x := by
    simpa [p_nodes,highRangesPolynomial,rangeAt,Array.to_slice,Slice.from_val,Finset.sum_range_succ] using e_nodes0
  obtain ⟨c_q,e_q⟩ := array_index_polynomial selectors.high ch high x eh 0#usize (by decide) q h_q
  obtain ⟨c_q1,e_q1⟩ := array_index_polynomial selectors.high ch high x eh 1#usize (by decide) q1 h_q1
  obtain ⟨c_q2,e_q2⟩ := qm31_add_polynomial q q1 q2 c_q c_q1 p_q p_q1 x e_q e_q1 h_q2
  obtain ⟨c_q3,e_q3⟩ := array_index_polynomial selectors.high ch high x eh 25#usize (by decide) q3 h_q3
  obtain ⟨c_q4,e_q4⟩ := qm31_add_polynomial q2 q3 q4 c_q2 c_q3 p_q2 p_q3 x e_q2 e_q3 h_q4
  obtain ⟨c_q5,e_q5⟩ := array_index_polynomial selectors.high ch high x eh 30#usize (by decide) q5 h_q5
  obtain ⟨c_first_common,e_first_common⟩ := qm31_add_polynomial q4 q5 first_common c_q4 c_q5 p_q4 p_q5 x e_q4 e_q5 h_first_common
  obtain ⟨c_q6,e_q6⟩ := array_index_polynomial selectors.high ch high x eh 27#usize (by decide) q6 h_q6
  obtain ⟨c_q7,e_q7⟩ := array_index_polynomial selectors.high ch high x eh 28#usize (by decide) q7 h_q7
  obtain ⟨c_q8,e_q8⟩ := array_index_polynomial selectors.high ch high x eh 29#usize (by decide) q8 h_q8
  have hv := initial_variant_polynomial sp.variant q6 q7 q8 c_q6 c_q7 c_q8 p_q6 p_q7 p_q8 x e_q6 e_q7 e_q8 _ h_variant
  have c_transfer_first : CanonQM31 transfer_first := (hv 0).1
  have e_transfer_first : absQM31 transfer_first=p_transfer_first.eval x := (hv 0).2
  have c_fixed : CanonQM31 fixed := (hv 1).1
  have e_fixed : absQM31 fixed=p_fixed.eval x := (hv 1).2
  have c_private_chunk_eight : CanonQM31 private_chunk_eight := (hv 2).1
  have e_private_chunk_eight : absQM31 private_chunk_eight=p_private_chunk_eight.eval x := (hv 2).2
  have c_private_chunk_two : CanonQM31 private_chunk_two := (hv 3).1
  have e_private_chunk_two : absQM31 private_chunk_two=p_private_chunk_two.eval x := (hv 3).2
  obtain ⟨c_q9,e_q9⟩ := array_index_polynomial selectors.low cl low x el 0#usize (by decide) q9 h_q9
  obtain ⟨c_q10,e_q10⟩ := qm31_add_polynomial first_common transfer_first q10 c_first_common c_transfer_first p_first_common p_transfer_first x e_first_common e_transfer_first h_q10
  obtain ⟨c_q11,e_q11⟩ := qm31_add_polynomial q10 fixed q11 c_q10 c_fixed p_q10 p_fixed x e_q10 e_fixed h_q11
  obtain ⟨c_full_initial_selector,e_full_initial_selector⟩ := qm31_mul_polynomial q9 q11 full_initial_selector c_q9 c_q11 p_q9 p_q11 x e_q9 e_q11 h_full_initial_selector
  obtain ⟨c_rate_initial_selector,e_rate_initial_selector⟩ := qm31_mul_polynomial q9 nodes rate_initial_selector c_q9 c_nodes p_q9 p_nodes x e_q9 e_nodes h_rate_initial_selector
  have prep_full := returned_total (prepare_qm31 full_initial_selector c_full_initial_selector) h_full
  rw [e_full_initial_selector] at prep_full
  obtain ⟨c_q12,e_q12⟩ := qm31_add_polynomial full_initial_selector rate_initial_selector q12 c_full_initial_selector c_rate_initial_selector p_full_initial_selector p_rate_initial_selector x e_full_initial_selector e_rate_initial_selector h_q12
  have prep_full_or_rate := returned_total (prepare_qm31 q12 c_q12) h_full_or_rate
  rw [e_q12] at prep_full_or_rate
  obtain ⟨c_initial,e_initial⟩ := initial_lanes_polynomial full_or_rate full openings initial cz p_q12 p_full_initial_selector opening x prep_full_or_rate prep_full ez h_initial
  obtain ⟨c_q13,e_q13⟩ := qm31_add_polynomial q1 q5 q13 c_q1 c_q5 p_q1 p_q5 x e_q1 e_q5 h_q13
  obtain ⟨c_note_first,e_note_first⟩ := qm31_add_polynomial q13 transfer_first note_first c_q13 c_transfer_first p_q13 p_transfer_first x e_q13 e_transfer_first h_note_first
  obtain ⟨c_q14,e_q14⟩ := qm31_scalar_polynomial q q14 aspis_statement.spend.DOMAIN_OWNER_KEY c_q (by simp [aspis_statement.spend.DOMAIN_OWNER_KEY,CanonM31,P]) p_q x e_q h_q14
  obtain ⟨c_q15,e_q15⟩ := qm31_scalar_polynomial note_first q15 aspis_statement.spend.DOMAIN_NOTE c_note_first (by simp [aspis_statement.spend.DOMAIN_NOTE,CanonM31,P]) p_note_first x e_note_first h_q15
  obtain ⟨c_q16,e_q16⟩ := qm31_add_polynomial q14 q15 q16 c_q14 c_q15 p_q14 p_q15 x e_q14 e_q15 h_q16
  obtain ⟨c_q17,e_q17⟩ := qm31_scalar_polynomial q3 q17 aspis_statement.spend.DOMAIN_NULLIFIER c_q3 (by simp [aspis_statement.spend.DOMAIN_NULLIFIER,CanonM31,P]) p_q3 x e_q3 h_q17
  obtain ⟨c_domain,e_domain⟩ := qm31_add_polynomial q16 q17 domain c_q16 c_q17 p_q16 p_q17 x e_q16 e_q17 h_domain
  obtain ⟨c_q18,e_q18⟩ := qm31_scalar_polynomial q q18 8#u32 c_q (by simp [CanonM31,P]) p_q x e_q h_q18
  obtain ⟨c_q19,e_q19⟩ := qm31_scalar_polynomial note_first q19 18#u32 c_note_first (by simp [CanonM31,P]) p_note_first x e_note_first h_q19
  obtain ⟨c_q20,e_q20⟩ := qm31_add_polynomial q18 q19 q20 c_q18 c_q19 p_q18 p_q19 x e_q18 e_q19 h_q20
  obtain ⟨c_q21,e_q21⟩ := qm31_scalar_polynomial q3 q21 16#u32 c_q3 (by simp [CanonM31,P]) p_q3 x e_q3 h_q21
  obtain ⟨c_length,e_length⟩ := qm31_add_polynomial q20 q21 length c_q20 c_q21 p_q20 p_q21 x e_q20 e_q21 h_length
  obtain ⟨c_q22,e_q22⟩ := array_index_polynomial initial c_initial p_initial x e_initial 8#usize (by decide) q22 h_q22
  obtain ⟨c_q23,e_q23⟩ := qm31_mul_polynomial q9 domain q23 c_q9 c_domain p_q9 p_domain x e_q9 e_domain h_q23
  obtain ⟨c_q24,e_q24⟩ := qm31_sub_polynomial q22 q23 q24 c_q22 c_q23 p_q22 p_q23 x e_q22 e_q23 h_q24
  obtain ⟨c_initial1,e_initial1⟩ := array_update_polynomial initial initial1 8#usize (by decide) q24 c_initial c_q24 p_initial p_q24 x e_initial e_q24.symm h_initial1
  obtain ⟨c_q25,e_q25⟩ := array_index_polynomial initial1 c_initial1 p_initial1 x e_initial1 9#usize (by decide) q25 h_q25
  obtain ⟨c_q26,e_q26⟩ := qm31_mul_polynomial q9 length q26 c_q9 c_length p_q9 p_length x e_q9 e_length h_q26
  obtain ⟨c_q27,e_q27⟩ := qm31_sub_polynomial q25 q26 q27 c_q25 c_q26 p_q25 p_q26 x e_q25 e_q26 h_q27
  obtain ⟨c_initial2,e_initial2⟩ := array_update_polynomial initial1 initial2 9#usize (by decide) q27 c_initial1 c_q27 p_initial1 p_q27 x e_initial1 e_q27.symm h_initial2
  obtain ⟨c_q28,e_q28⟩ := qm31_add_polynomial q q1 q28 c_q c_q1 p_q p_q1 x e_q e_q1 h_q28
  obtain ⟨c_q29,e_q29⟩ := array_index_polynomial selectors.high ch high x eh 2#usize (by decide) q29 h_q29
  obtain ⟨c_q30,e_q30⟩ := qm31_add_polynomial q28 q29 q30 c_q28 c_q29 p_q28 p_q29 x e_q28 e_q29 h_q30
  obtain ⟨c_q31,e_q31⟩ := qm31_add_polynomial q30 q3 q31 c_q30 c_q3 p_q30 p_q3 x e_q30 e_q3 h_q31
  obtain ⟨c_q32,e_q32⟩ := array_index_polynomial selectors.high ch high x eh 26#usize (by decide) q32 h_q32
  obtain ⟨c_q33,e_q33⟩ := qm31_add_polynomial q31 q32 q33 c_q31 c_q32 p_q31 p_q32 x e_q31 e_q32 h_q33
  obtain ⟨c_q34,e_q34⟩ := qm31_add_polynomial q33 q5 q34 c_q33 c_q5 p_q33 p_q5 x e_q33 e_q5 h_q34
  obtain ⟨c_q35,e_q35⟩ := array_index_polynomial selectors.high ch high x eh 31#usize (by decide) q35 h_q35
  obtain ⟨c_chunk_eight,e_chunk_eight⟩ := qm31_add_polynomial q34 q35 chunk_eight c_q34 c_q35 p_q34 p_q35 x e_q34 e_q35 h_chunk_eight
  obtain ⟨c_q36,e_q36⟩ := array_index_polynomial selectors.high ch high x eh 3#usize (by decide) q36 h_q36
  obtain ⟨c_q37,e_q37⟩ := array_index_polynomial selectors.high ch high x eh 32#usize (by decide) q37 h_q37
  obtain ⟨c_chunk_two,e_chunk_two⟩ := qm31_add_polynomial q36 q37 chunk_two c_q36 c_q37 p_q36 p_q37 x e_q36 e_q37 h_chunk_two
  obtain ⟨c_chunk_eight1,e_chunk_eight1⟩ := qm31_add_polynomial chunk_eight private_chunk_eight chunk_eight1 c_chunk_eight c_private_chunk_eight p_chunk_eight p_private_chunk_eight x e_chunk_eight e_private_chunk_eight h_chunk_eight1
  obtain ⟨c_chunk_two1,e_chunk_two1⟩ := qm31_add_polynomial chunk_two private_chunk_two chunk_two1 c_chunk_two c_private_chunk_two p_chunk_two p_private_chunk_two x e_chunk_two e_private_chunk_two h_chunk_two1
  obtain ⟨c_q38,e_q38⟩ := array_index_polynomial selectors.low cl low x el 12#usize (by decide) q38 h_q38
  obtain ⟨c_absorption,e_absorption⟩ := absorption_lanes_polynomial q38 fixed chunk_two1 chunk_eight1 nodes openings.z absorption c_q38 c_fixed c_chunk_two1 c_chunk_eight1 c_nodes cz p_q38 p_fixed p_chunk_two1 p_chunk_eight1 p_nodes opening x e_q38 e_fixed e_chunk_two1 e_chunk_eight1 e_nodes ez h_absorption
  have eInitial := congrArg Prod.fst hOutPair
  have eAbsorption := congrArg Prod.snd hOutPair
  dsimp only at eInitial eAbsorption
  rw [←eInitial,←eAbsorption]
  refine ⟨c_initial2,c_absorption,?_,?_⟩
  · intro j hj
    exact e_initial2 j hj
  · intro j hj
    exact (e_absorption ⟨j,hj⟩).symm

#print axioms semantic_schedule_polynomial
end I3

import I3ValueBooleans
import I3ValueReconstruction
import I3ValueRawUpdates
import I3ValueConservation
import I3ScaleArray
import I3PartialRangePolynomialS7
import I3PartialScaleMapS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] UScalar.cMax

theorem value_packed_polynomial (platform : I1.PlatformWord64)
    (fee_amount : U32)
    (feeWord : aspis_core.field.QM31) (fee : Polynomial QM31Exact)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (before out : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (high low z succ xor old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (feeCanon : CanonQM31 feeWord) (feeEval : fee.eval x=absQM31 feeWord)
    (feeSuccess : aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 fee_amount=ok feeWord)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes fee_amount before openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (valuePackedPolynomial fee high low z succ xor old j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes at success
  simp only [lift,bind_ok] at success
  obtain ⟨vs0,hvs0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨vs1,hvs1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨vs2,hvs2,success⟩ := I1.bind_returns _ _ _ success
  let vs : Array aspis_core.field.QM31 3#usize := Array.make 3#usize [vs0, vs1, vs2]
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨range_selector,hrange_selector,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨openings1,range1⟩,hloop0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨openings2,range2⟩,hloop1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨openings3,range3⟩,hloop2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,hq6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,hq7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q8,hq8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q9,hq9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q10,hq10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨reconstructed,hreconstructed,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q11,hq11,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q12,hq12,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨range4,hrange4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q13,hq13,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨range5,hrange5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q14,hq14,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨range6,hrange6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨iter,into_iter_back⟩,hiter,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨im,back⟩,hscale,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed1,hpacked1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨conservation_selector,hconservation_selector,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨partialValues,hpartial,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨partialScaled,hpartialScaled,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed2,hpacked2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q15,hq15,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q16,hq16,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q17,hq17,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q18,hq18,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q19,hq19,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q20,hq20,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q21,hq21,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q22,hq22,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q23,hq23,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q24,hq24,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q25,hq25,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q26,hq26,success⟩ := I1.bind_returns _ _ _ success
  have hvs : ∀ k : Fin 3,
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors valueRowIndices[k.val]! = ok vs[k.val]! := by
    have hidx0 : Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK = valueRowIndices[0]! := by
      apply UScalar.eq_of_val_eq
      rcases platform with hbits | hbits <;> simp [valueRowIndices, aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK, Array.getElem!_Nat_eq, Array.make_val, Usize.size, Usize.numBits, hbits]
    have hidx1 : Usize.wrapping_add (Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 2#usize = valueRowIndices[1]! := by
      apply UScalar.eq_of_val_eq
      rcases platform with hbits | hbits <;> simp [valueRowIndices, aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK, Array.getElem!_Nat_eq, Array.make_val, Usize.size, Usize.numBits, hbits]
    have hidx2 : Usize.wrapping_add (Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 4#usize = valueRowIndices[2]! := by
      apply UScalar.eq_of_val_eq
      rcases platform with hbits | hbits <;> simp [valueRowIndices, aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK, Array.getElem!_Nat_eq, Array.make_val, Usize.size, Usize.numBits, hbits]
    intro k
    fin_cases k
    · rw [← hidx0]; simpa [vs, Array.getElem!_Nat_eq] using hvs0
    · rw [← hidx1]; simpa [vs, Array.getElem!_Nat_eq] using hvs1
    · rw [← hidx2]; simpa [vs, Array.getElem!_Nat_eq] using hvs2
  obtain ⟨cvs,evs⟩ := value_selector_map_polynomial selectors vs ch cl high low x eh el hvs
  obtain ⟨cq,eq⟩ := array_index_polynomial vs cvs (valueSelectorPolynomial high low) x evs 0#usize (by decide) q hq
  obtain ⟨cq1,eq1⟩ := qm31_add_polynomial aspis_core.field.QM31.ZERO q q1 qm31_zero_canon cq 0
    (valueSelectorPolynomial high low 0) x (by simp [absQM31_zero]) eq hq1
  obtain ⟨cq2,eq2⟩ := array_index_polynomial vs cvs (valueSelectorPolynomial high low) x evs 1#usize (by decide) q2 hq2
  obtain ⟨cq3,eq3⟩ := qm31_add_polynomial q1 q2 q3 cq1 cq2 (0+valueSelectorPolynomial high low 0)
    (valueSelectorPolynomial high low 1) x eq1 eq2 hq3
  obtain ⟨cq4,eq4⟩ := array_index_polynomial vs cvs (valueSelectorPolynomial high low) x evs 2#usize (by decide) q4 hq4
  obtain ⟨crange,erange⟩ := qm31_add_polynomial q3 q4 range_selector cq3 cq4
    ((0+valueSelectorPolynomial high low 0)+valueSelectorPolynomial high low 1)
    (valueSelectorPolynomial high low 2) x eq3 eq4 hrange_selector
  have hbool : nativeValueBooleans openings=ok (openings3,range3) := by
    simp only [nativeValueBooleans,hloop0,Bind.bind,bind_ok,hloop1,hloop2]
  obtain ⟨eopen,cbool,ebool⟩ := value_booleans_polynomial platform openings openings3 cz cs cx z succ xor x ez es ex range3 hbool
  have cz3 : ∀ q ∈ openings3.z.val, CanonQM31 q := by rw [eopen]; exact cz
  have cs3 : ∀ q ∈ openings3.succ_z.val, CanonQM31 q := by rw [eopen]; exact cs
  have cx3 : ∀ q ∈ openings3.xor12_z.val, CanonQM31 q := by rw [eopen]; exact cx
  have ez3 : ∀ j, j < 16 → (z j).eval x=absQM31 openings3.z[j]! := by rw [eopen]; exact ez
  have es3 : ∀ j, j < 16 → (succ j).eval x=absQM31 openings3.succ_z[j]! := by rw [eopen]; exact es
  have ex3 : ∀ j, j < 16 → (xor j).eval x=absQM31 openings3.xor12_z[j]! := by rw [eopen]; exact ex
  obtain ⟨crec,erec⟩ := value_reconstruction_polynomial platform openings3 cz3 cs3 cx3 z succ xor x ez3 es3 ex3
    q5 q6 q7 q8 q9 q10 reconstructed hq5 hq6 hq7 hq8 hq9 hq10 hreconstructed
  obtain ⟨craw,eraw⟩ := value_raw_updates_polynomial openings3 cz3 cs3 cx3 z succ xor x ez3 es3 ex3
    range3 range4 range5 range6 cbool ebool reconstructed q11 q12 q13 q14 crec erec hq11 hq12 hrange4 hq13 hrange5 hq14 hrange6
  have hscaled : nativeScaleArray range_selector range6=ok (into_iter_back (back im)) := by
    simp only [nativeScaleArray,hiter,bind_tc_eq,bind_ok,hscale]
  obtain ⟨cscaled,escaled⟩ := scale_array_polynomial range_selector range6 (into_iter_back (back im))
    crange craw (valueRawPolynomial z succ xor) (valueRangeSelectorPolynomial high low) x erange eraw hscaled
  obtain ⟨cp,ep⟩ := add_preweighted_polynomial platform before packed1 49#usize (into_iter_back (back im)) (by decide) (by decide)
    cscaled cb (fun j => valueRangeSelectorPolynomial high low*valueRawPolynomial z succ xor j) old x escaled eo hpacked1
  obtain ⟨cc,ec⟩ := selector_row_polynomial selectors _ conservation_selector ch cl high low x eh el hconservation_selector
  obtain ⟨cpart,epart⟩ := partial_range_polynomialS7 openings3 cz3 cs3 cx3 z succ xor x ez3 es3 ex3 partialValues hpartial
  have hps_pw : ∀ i : Fin 31, aspis_core.field.QM31.mul conservation_selector partialValues[i.val]! = ok partialScaled[i.val]! := by
    have h := I2.from_fn_indexed 31#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (fun j q => aspis_core.field.QM31.mul conservation_selector partialValues[j]! = ok q)
      (fun c => c = (conservation_selector, partialValues))
      (conservation_selector, partialValues) partialScaled rfl
      (by
        rintro c i y c' rfl hi hcall
        dsimp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31] at hcall
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at hcall
        obtain ⟨q1, hq1, hcall⟩ := I1.bind_returns _ _ _ hcall
        obtain ⟨q2, hq2, hcall⟩ := I1.bind_returns _ _ _ hcall
        cases Result.ok_injective hcall
        have eq1 := I2.index_read partialValues i q1 hq1
        rw [eq1] at hq2
        exact ⟨hq2, rfl⟩)
      hpartialScaled
    intro i; exact h i.val i.isLt
  obtain ⟨cscaledPart,escaledPart⟩ := partial_scale_polynomialS7 conservation_selector partialValues partialScaled
    cc cpart (valueConservationSelector high low) (partialRangePolynomial z succ xor) x ec epart hps_pw
  obtain ⟨cp2,ep2⟩ := add_preweighted_polynomial platform packed1 packed2 49#usize partialScaled (by decide) (by decide)
    cscaledPart cp (fun j => valueConservationSelector high low*partialRangePolynomial z succ xor j)
    (preweightedPolynomial old (fun j => valueRangeSelectorPolynomial high low*valueRawPolynomial z succ xor j) 49 33)
    x escaledPart ep hpacked2
  have eqFee : q24=feeWord := Result.ok_injective (hq24.symm.trans feeSuccess)
  have cq24 : CanonQM31 q24 := by rw [eqFee]; exact feeCanon
  have eq24 : fee.eval x=absQM31 q24 := by rw [eqFee]; exact feeEval
  obtain ⟨ccons,econs⟩ := value_conservation_polynomial openings3 cz3 cs3 fee z succ (valueConservationSelector high low) x ez3 es3
    conservation_selector cc ec q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26
    hq15 hq16 hq17 hq18 hq19 hq20 hq21 hq22 hq23 cq24 eq24 hq25 hq26
  exact add_preweighted_polynomial platform packed2 out 82#usize (Array.make 2#usize [q20,q26]) (by decide) (by decide)
    ccons cp2 (valueConservationPolynomial fee high low z succ)
    (preweightedPolynomial
      (preweightedPolynomial old (fun j => valueRangeSelectorPolynomial high low*valueRawPolynomial z succ xor j) 49 33)
      (fun j => valueConservationSelector high low*partialRangePolynomial z succ xor j) 49 31)
    x econs ep2 success

#print axioms value_packed_polynomial
end I3

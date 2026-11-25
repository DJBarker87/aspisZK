import I3EndpointPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem endpoint_polynomial
    (values weights values' weights' : Array aspis_core.field.QM31 2#usize)
    (endpoint : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestEndpoint)
    (tag : U32) (weight : aspis_core.field.M31) (patterns : Array aspis_core.field.QM31 14#usize)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (cw : ∀ q ∈ weights.val, CanonQM31 q)
    (cp : ∀ q ∈ patterns.val, CanonQM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (ctag : CanonM31 tag) (cweight : CanonM31 weight)
    (hslot : (core.convert.num.FromUsizeU8.from endpoint.slot).val<2)
    (pv pw pp high low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ev : ∀ i, (pv i).eval x=absQM31 values[i]!) (ew : ∀ i, (pw i).eval x=absQM31 weights[i]!)
    (ep : ∀ i, (pp i).eval x=absQM31 patterns[i]!)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!) (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint values weights endpoint tag weight patterns selectors=
      ok (values',weights')) :
    (∀ q ∈ values'.val, CanonQM31 q) ∧ (∀ q ∈ weights'.val, CanonQM31 q) ∧
    (∀ j : Fin 2, absQM31 values'[j.val]! =(endpointValuePolynomial pv
      (rowSelectorPolynomial high low (core.convert.num.FromUsizeU16.from endpoint.row))
      (pp (core.convert.num.FromUsizeU8.from endpoint.pattern).val) (baseToQ (absM31 tag))
      (core.convert.num.FromUsizeU8.from endpoint.slot).val j.val).eval x) ∧
    (∀ j : Fin 2, absQM31 weights'[j.val]! =(endpointWeightPolynomial pw
      (rowSelectorPolynomial high low (core.convert.num.FromUsizeU16.from endpoint.row)) (baseToQ (absM31 weight))
      (core.convert.num.FromUsizeU8.from endpoint.slot).val j.val).eval x) := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint at success
  simp only [lift,bind_ok] at success
  obtain ⟨sel,hsel,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨w0,hw0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨wadd,hwadd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨w1,hw1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨newweights,hnewweights,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨lifted,hlifted,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pat,hpat,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨compressed,hcompressed,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v0,hv0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨vadd,hvadd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,hv1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨newvalues,hnewvalues,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨csel,esel⟩ := selector_row_polynomial selectors _ sel ch cl high low x eh el hsel
  have cw0 := I1.array_index_preserves CanonQM31 weights cw _ w0 hw0
  obtain ⟨cwadd,ewadd⟩ := returned_total (qm31_scalar sel weight csel cweight) hwadd
  obtain ⟨cw1,ew1⟩ := returned_total (qm31_add_refines w0 wadd cw0 cwadd) hw1
  have elifted : lifted=nativeLiftM31 tag := Result.ok_injective (hlifted.symm.trans (copy_lift_m31 tag))
  have clifted : CanonQM31 lifted := by rw [elifted]; exact nativeLiftM31_canonical tag ctag
  have cpat := I1.array_index_preserves CanonQM31 patterns cp _ pat hpat
  obtain ⟨ccompressed,ecompressed⟩ := returned_total (qm31_add_refines lifted pat clifted cpat) hcompressed
  have cv0 := I1.array_index_preserves CanonQM31 values cv _ v0 hv0
  obtain ⟨cvadd,evadd⟩ := returned_total (qm31_mul_refines sel compressed csel ccompressed) hvadd
  obtain ⟨cv1,ev1⟩ := returned_total (qm31_add_refines v0 vadd cv0 cvadd) hv1
  refine ⟨array_update_predicate CanonQM31 values values' _ v1 cv cv1 hnewvalues,
    array_update_predicate CanonQM31 weights weights' _ w1 cw cw1 hnewweights,?_,?_⟩
  · intro j
    rw [array_update_decode_i3 values values' _ v1 hslot hnewvalues j.val]
    unfold endpointValuePolynomial
    split_ifs with hj
    · rw [ev1,evadd,ecompressed,elifted,nativeLiftM31_decode,I2.index_read patterns _ pat hpat,I2.index_read values _ v0 hv0]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ev,ep,←esel,hj]
    · simp only [ev]
  · intro j
    rw [array_update_decode_i3 weights weights' _ w1 hslot hnewweights j.val]
    unfold endpointWeightPolynomial
    split_ifs with hj
    · rw [ew1,ewadd,I2.index_read weights _ w0 hw0]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ew,←esel,hj]
    · simp only [ew]

#print axioms endpoint_polynomial
end I3

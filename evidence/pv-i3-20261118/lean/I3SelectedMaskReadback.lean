import I3SelectedMaskPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selected_mask_polynomial (platform : I1.PlatformWord64)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (g : aspis_core.field.QM31) (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ y ∈ c1.val, CanonQM31 y) (hm : ∀ y ∈ mask.val, CanonQM31 y)
    (hg : CanonQM31 g) (hp : ∀ y ∈ point.val, CanonQM31 y)
    (pc pm pp : Nat → Polynomial QM31Exact) (pg : Polynomial QM31Exact) (x : QM31Exact)
    (ec : ∀ i, i<16 → (pc i).eval x=absQM31 c1[i]!)
    (em : ∀ i, i<10 → (pm i).eval x=absQM31 mask[i]!)
    (ep : ∀ i, i<10 → (pp i).eval x=absQM31 point[i]!) (eg : pg.eval x=absQM31 g)
    (out : aspis_core.field.QM31)
    (success : aspis_core.state_only_hiding.state_only_selected_mask_value c1 mask g point=ok out) :
    CanonQM31 out ∧ absQM31 out=(selectedMaskPolynomial pc pm pg pp).eval x := by
  unfold aspis_core.state_only_hiding.state_only_selected_mask_value at success
  obtain ⟨⟨linear,explicitValue⟩,hl,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨prepared,hprep,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨shared,hindex,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨shared1,hhorner,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨power,hpower,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cl,ce,el,ee⟩ := selected_linears_polynomial platform point linear explicitValue hp pp x ep hl
  unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS at h1
  unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS at h2
  obtain ⟨cb,eb⟩ := native_mask_coefficient_polynomial c1 mask b1 b2 hc hm pc pm x ec em h1 h2
  have prep := returned_total (prepare_qm31 linear cl) hprep
  unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE at hindex hhorner
  have sharedRead : shared=b2[26]! := I2.index_read b2 26#usize shared hindex
  rw [sharedRead] at hhorner
  obtain ⟨cs,es⟩ := returned_total (mask_horner_refines platform b2 cb prepared (absQM31 linear) prep) hhorner
  obtain ⟨cp,epower⟩ := returned_total (mask_power26_refines explicitValue ce) hpower
  obtain ⟨cq1,eq1⟩ := returned_total (qm31_add_refines _ _ qm31_one_canon cp) hq1
  obtain ⟨cq2,eq2⟩ := returned_total (qm31_mul_refines _ _ cq1 hg) hq2
  obtain ⟨co,eo⟩ := returned_total (qm31_add_refines _ _ cs cq2) success
  have hs : absQM31 shared1=(maskHornerPolynomial (fun i => maskCoefficientPolynomial pc pm i.val)
      (linearFormPolynomial 3 22 pp)).eval x := by
    rw [es,el]
    unfold maskHornerPolynomial
    rw [Polynomial.eval_finsetSum,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,eb i.val i.isLt]
  refine ⟨co,?_⟩
  rw [eo,eq2,eq1,epower,ee,absQM31_one,hs]
  simp only [selectedMaskPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_pow,eg]

#print axioms selected_mask_polynomial
end I3

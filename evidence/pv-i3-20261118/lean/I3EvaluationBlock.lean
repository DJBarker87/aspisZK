import I3SumProductsFullCorrespondence
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def evaluationBlock (poly : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) (k : Nat) : QM31Exact :=
  absQM31 poly[4*k]!+absQM31 poly[4*k+1]!*x+
    absQM31 poly[4*k+2]!*x^2+absQM31 poly[4*k+3]!*x^3

theorem evaluation_block_readback (platform : I1.PlatformWord64)
    (poly : Array aspis_core.field.QM31 28#usize) (powers : Array aspis_core.field.QM31 3#usize)
    (x : QM31Exact) (k : Usize) (out : aspis_core.field.QM31)
    (hc : ∀ y ∈ poly.val, CanonQM31 y) (hp : ∀ y ∈ powers.val, CanonQM31 y)
    (ep : ∀ i : Fin 3, absQM31 powers[i.val]! =x^(i.val+1)) (hk : k.val<7)
    (success : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial.closure.Insts.CoreOpsFunctionFnTupleUsizeQM31.call
      (poly,powers) k=ok out) : CanonQM31 out ∧ absQM31 out=evaluationBlock poly x k.val := by
  unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial.closure.Insts.CoreOpsFunctionFnTupleUsizeQM31.call at success
  simp only [lift,bind_ok] at success
  obtain ⟨q0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨dot,hdot,success⟩ := I1.bind_returns _ _ _ success
  let start := Usize.wrapping_mul 4#usize k
  have hs : start.val=4*k.val := by
    simpa only [start,show (4#usize).val=4 from rfl] using
      I2.wrap_mul_small platform 4#usize k (by simp; omega)
  have hadd : ∀ (d : Usize), d.val≤3 → (Usize.wrapping_add start d).val=4*k.val+d.val := by
    intro d hd
    rw [I2.wrap_add_small platform start d (by rw [hs]; omega),hs]
  have e0 := I2.index_read poly start q0 h0
  have e1 := I2.index_read poly (Usize.wrapping_add start 1#usize) q1 h1
  have e2 := I2.index_read poly (Usize.wrapping_add start 2#usize) q2 h2
  have e3 := I2.index_read poly (Usize.wrapping_add start 3#usize) q3 h3
  rw [hs] at e0
  rw [hadd 1#usize (by decide)] at e1
  rw [hadd 2#usize (by decide)] at e2
  rw [hadd 3#usize (by decide)] at e3
  have c0 := I1.array_index_preserves CanonQM31 poly hc _ q0 h0
  have c1 := I1.array_index_preserves CanonQM31 poly hc _ q1 h1
  have c2 := I1.array_index_preserves CanonQM31 poly hc _ q2 h2
  have c3 := I1.array_index_preserves CanonQM31 poly hc _ q3 h3
  have hleft : I3SumProducts.CanonicalQM31Array powers := by
    intro i hi
    exact list_get_preserves CanonQM31 powers.val hp i (by rw [powers.property]; exact hi)
  have hright : I3SumProducts.CanonicalQM31Array (Array.make 3#usize [q1,q2,q3]) := by
    intro i hi
    change i<3 at hi
    interval_cases i
    · exact c1
    · exact c2
    · exact c3
  obtain ⟨cd,ed⟩ := returned_total (I3SumProducts.extracted_qm31_sum_products3_corresponds
    powers (Array.make 3#usize [q1,q2,q3]) hleft hright) hdot
  obtain ⟨co,eo⟩ := returned_total (qm31_add_refines q0 dot c0 cd) success
  have ep0 := ep ⟨0,by decide⟩
  have ep1 := ep ⟨1,by decide⟩
  have ep2 := ep ⟨2,by decide⟩
  simp only [Fin.val_mk,pow_one] at ep0 ep1 ep2
  refine ⟨co,?_⟩
  rw [eo,ed]
  simp only [I3SumProducts.exactProductDot,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,Array.make_val,show (3#usize).val=3 from rfl]
  simp only [←Array.getElem!_Nat_eq,ep0,ep1,ep2]
  simp only [show (1#usize).val=1 from rfl] at e1
  simp only [show (2#usize).val=2 from rfl] at e2
  simp only [show (3#usize).val=3 from rfl] at e3
  simp [e0,e1,e2,e3,evaluationBlock]
  ring

#print axioms evaluation_block_readback
end I3

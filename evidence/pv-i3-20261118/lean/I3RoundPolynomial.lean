import I3BoundaryExact
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Composition for one returned coefficient array. The fixed polynomial and
its sample equations must still be supplied by the emitted oracle readback. -/
theorem interpolated_round_readback (platform : I1.PlatformWord64)
    (samples coefficients : Array aspis_core.field.QM31 28#usize)
    (hs : ∀ y ∈ samples.val, CanonQM31 y)
    (interpolate : host_sumcheck.interpolate samples=ok coefficients)
    (p : Polynomial QM31Exact) (degree : p.natDegree<28)
    (sample : ∀ i : Fin 28, absQM31 samples[i.val]! =p.eval (i.val : QM31Exact))
    (challenge boundary evaluated : aspis_core.field.QM31) (hc : CanonQM31 challenge)
    (boundaryRun : aspis_core.state_only_sumcheck.state_only_boundary_sum coefficients=ok boundary)
    (evaluationRun : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial coefficients challenge=ok evaluated) :
    qpoly coefficients=p ∧ CanonQM31 boundary ∧ CanonQM31 evaluated ∧
    absQM31 boundary=p.eval 0+p.eval 1 ∧ absQM31 evaluated=p.eval (absQM31 challenge) := by
  have cp := (interpolate_lagrange platform samples coefficients hs interpolate).1
  have ep := interpolate_exact platform samples coefficients hs interpolate p degree (by
    intro i
    have hb : i.val<samples.val.length := by rw [samples.property]; exact i.isLt
    simpa only [Array.getElem!_Nat_eq,getElem!_pos,hb] using sample i)
  obtain ⟨cb,eb⟩ := boundary_sum_exact coefficients boundary boundaryRun
  obtain ⟨ce,ee⟩ := evaluate_polynomial_exact platform coefficients challenge evaluated cp hc evaluationRun
  rw [ep] at eb ee
  exact ⟨ep,cb,ce,eb,ee⟩

#print axioms interpolated_round_readback
end I3

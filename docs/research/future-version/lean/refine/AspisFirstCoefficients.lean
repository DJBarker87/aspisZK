import AspisFirstCoefficientsLoop
import AspisFirstHeap
import AspisGeometryRangeDomain

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Local accepted-run decomposition of the actual allocation/loop body. -/
theorem first_coefficients_inputs (rho : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (out : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (h : aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho g = Result.ok (.Ok out)) :
    ∃ l c p l1 c1 p1,
      aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 6#usize
        aspis_core.field.QM31.Insts.CoreMarkerCopy) aspis_r1_cost_probe.compact.QUERIES
        (Array.repeat 6#usize aspis_core.field.QM31.ZERO) = Result.ok (.Ok l) ∧
      aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 4#usize
        aspis_core.field.QM31.Insts.CoreMarkerCopy) aspis_r1_cost_probe.compact.QUERIES
        (Array.repeat 4#usize aspis_core.field.QM31.ZERO) = Result.ok (.Ok c) ∧
      aspis_core.r0.heap.filled aspis_core.field.QM31.Insts.CoreMarkerCopy
        aspis_r1_cost_probe.compact.QUERIES aspis_core.field.QM31.ZERO = Result.ok (.Ok p) ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop
        ⟨0#usize,aspis_r1_cost_probe.compact.QUERIES⟩ rho g l c p aspis_core.field.QM31.ONE =
        Result.ok (l1,c1,p1) ∧ out = ⟨c1,l1,p1⟩ := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients at h
  obtain ⟨r,hr,h⟩ := (first_bind_return _ _ _).mp h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok l =>
    simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨r1,hr1,h⟩ := (first_bind_return _ _ _).mp h
    cases r1 with
    | Err e =>
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok c =>
      simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨r2,hr2,h⟩ := (first_bind_return _ _ _).mp h
      cases r2 with
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok p =>
        simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨⟨l1,c1,p1⟩,hloop,h⟩ := (first_bind_return _ _ _).mp h
        exact ⟨l,c,p,l1,c1,p1,hr,hr1,hr2,hloop,by simpa using h.symm⟩

/-- Coefficients of every successful emitted call using geometry constructed
from these queries. Allocation failure/abort cannot satisfy the antecedent.
The geometry domain and all loop invariants are derived, not assumed. -/
theorem first_coefficients_refines
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (SamplerFact_rho : CanonQM31 rho)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (out : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize =
      Result.ok (.Ok g))
    (ho : aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho g = Result.ok (.Ok out)) :
    ∃ (lc : out.circle.val.length = 22) (lp : out.rho.val.length = 22),
    ∀ j (hj : j < 22),
      CanonQM31 (out.rho.val[j]'(by omega)) ∧
      absQM31 (out.rho.val[j]'(by omega)) = absQM31 rho ^ j ∧
      ∀ k : Fin 4, CanonQM31 ((out.circle.val[j]'(by omega)).val[k.val]'(by simp)) ∧
        absQM31 ((out.circle.val[j]'(by omega)).val[k.val]'(by simp)) =
          firstCircle (absQM31 rho ^ j)
            ((geometryQueryModel (queries.val.getD j 0#u32) ⟨0,by decide⟩)⁻¹)
            ((geometryQueryModel (queries.val.getD j 0#u32) ⟨1,by decide⟩)⁻¹) k := by
  have domain := (geometry_for_range_success_iff queries 0#usize 22#usize).mp ⟨g,hg⟩
  obtain ⟨g',hg',gs,lg,lz,eg,ez⟩ := geometry_for_range_refines queries 0#usize 22#usize
    (by decide) (by decide) domain.2.2
  have heq : g' = g := by simpa only [hg,Result.ok.injEq,core.result.Result.Ok.injEq] using hg'.symm
  subst g'
  have hs : g.start.val = 0 := by rw [gs]; rfl
  have lg' : g.inverses.val.length = 22 := by simpa using lg
  have eg' : ∀ j (hj : j < 22) (k : Fin 5),
      CanonM31 ((g.inverses.val[j]'(by omega)).val[k.val]'(by simp)) ∧
      absM31 ((g.inverses.val[j]'(by omega)).val[k.val]'(by simp)) =
        (geometryQueryModel (queries.val.getD j 0#u32) k)⁻¹ := by
    intro j hj k
    simpa [List.slice,List.take_of_length_le (show queries.val.length ≤ 22 by simp)] using eg j hj k
  obtain ⟨l,c,p,l1,c1,p1,hl,hc,hp,hloop,hout⟩ := first_coefficients_inputs rho g out ho
  have ll := first_heap_filled_length reserve _ _ _ _ hl
  have lc := first_heap_filled_length reserve _ _ _ _ hc
  have lp := first_heap_filled_length reserve _ _ _ _ hp
  simp only [aspis_r1_cost_probe.compact.QUERIES,UScalar.ofNatCore_val_eq] at ll lc lp hloop
  obtain ⟨lf,cf,pf,hf,llf,lcf,lpf,pre⟩ := first_coefficients_loop rho aspis_core.field.QM31.ONE
    g 0#usize l c p SamplerFact_rho qm31_one_canon (by decide) hs lg' ll lc lp
    (by intro j hj k; exact (eg' j hj k).1)
    (by simpa only [UScalar.ofNatCore_val_eq,pow_zero] using absQM31_one)
    (by intro j hj; change j < 0 at hj; omega)
  have ee : (lf,cf,pf) = (l1,c1,p1) := by simpa only [hloop,Result.ok.injEq] using hf.symm
  cases ee
  subst out
  refine ⟨lcf,lpf,?_⟩
  intro j hj
  obtain ⟨_,_,_,cp,ep,erow⟩ := pre j hj
  refine ⟨cp,ep,?_⟩
  intro k
  obtain ⟨ck,ek⟩ := erow k
  exact ⟨ck,by rw [ek,(eg' j hj ⟨0,by decide⟩).2,(eg' j hj ⟨1,by decide⟩).2]⟩

#print axioms first_coefficients_inputs
#print axioms first_coefficients_refines
end AspisRefine

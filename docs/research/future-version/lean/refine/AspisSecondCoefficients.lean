import AspisSecondCoefficientAllocation

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Invariant of the actual returned coefficient constructor, conditional only
on source success, canonical rho and the independently proved geometry domain.
Allocation failure is retained, not postulated away. -/
theorem second_coefficients_refines (rho : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (iz : Nat → QM31Exact)
    (cr : CanonQM31 rho)
    (hg : ∀ i : Usize, i.val < 22 → ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      (∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp))) ∧
      algebraMap M31Exact QM31Exact (absM31 (a.val[4]'(by simp))) = iz i.val)
    (c : Coefficients) (hc : coefficients rho g = .ok (.Ok c)) :
    ∃ (ll : c.line.val.length = 22) (lp : c.rho.val.length = 22),
      ∀ j (hj : j < 22), secondCoefficientRow
        (c.line.val[j]'(by omega)) (c.rho.val[j]'(by omega)) (absQM31 rho ^ j) (iz j) := by
  unfold coefficients at hc
  rw [second_bind_eq_ok_iff] at hc
  obtain ⟨r,hr,hc⟩ := hc
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hc
  | Ok line =>
    simp only [core.result.Result.map_err,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at hc
    rw [second_bind_eq_ok_iff] at hc
    obtain ⟨r,hr1,hc⟩ := hc
    cases r with
    | Err e =>
      simp [core.result.Result.map_err,coefficients.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        coefficients.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hc
    | Ok circle =>
      simp only [core.result.Result.map_err,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at hc
      rw [second_bind_eq_ok_iff] at hc
      obtain ⟨r,hr2,hc⟩ := hc
      cases r with
      | Err e =>
        simp [core.result.Result.map_err,coefficients.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError,
          coefficients.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hc
      | Ok powers =>
        simp only [core.result.Result.map_err,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at hc
        have cloneQ : ∀ x : aspis_core.field.QM31,
            aspis_core.field.QM31.Insts.CoreMarkerCopy.cloneInst.clone x = .ok x := by intro x; rfl
        have cloneL : ∀ x : CoeffLine,
            (Array.Insts.CoreMarkerCopy 6#usize aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone x = .ok x := by
          intro x
          obtain ⟨y,hy,ey⟩ := Final.result_of_spec _ _ (Array.clone_spec (s := x) (by intro a ha; exact cloneQ a))
          subst y
          exact hy
        have cloneC : ∀ x : CoeffCircle,
            (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone x = .ok x := by
          intro x
          obtain ⟨y,hy,ey⟩ := Final.result_of_spec _ _ (Array.clone_spec (s := x) (by intro a ha; exact cloneQ a))
          subst y
          exact hy
        have ll := second_filled_length _ cloneL _ _ _ hr
        have lc := second_filled_length _ cloneC _ _ _ hr1
        have lp := second_filled_length _ cloneQ _ _ _ hr2
        simp only [aspis_r1_cost_probe.compact.QUERIES,UScalar.ofNatCore_val_eq] at ll lc lp hc
        obtain ⟨lf,cf,pf,hf,llf,lcf,lpf,ef⟩ := second_coefficients_loop rho g iz cr hg
          ⟨0#usize,22#usize⟩ line circle powers aspis_core.field.QM31.ONE rfl (by simp)
          ll lc lp qm31_one_canon (by simp [absQM31_one]) (by intro j hj; simp at hj)
        rw [hf] at hc
        simp only [bind_ok] at hc
        have ec : ({circle := cf,line := lf,rho := pf} : Coefficients) = c :=
          core.result.Result.Ok.inj (Result.ok.injEq.mp hc)
        subst c
        exact ⟨llf,lpf,ef⟩

#print axioms second_coefficients_refines
end AspisRefine

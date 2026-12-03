import AspisBlitzRustConvW4Clone

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase

/-- Construct coefficient success; allocation success is the explicit proposed
library row. Geometry and canonicality are the forward representation domain. -/
theorem coefficients_success (N : Nat) (success : TryReserveExactSucceedsUpTo N)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (bound : 2112 ≤ N) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (hs : g.start.val = 0) (lg : g.inverses.val.length = 22)
    (cg : ∀ j (hj : j < 22) (k : Fin 5), CanonM31
      ((g.inverses.val[j]'(by omega)).val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho g = .ok (.Ok out) := by
  obtain ⟨l,hl,ll⟩ := filled_success N success reserve .qm31x6
    (Array.Insts.CoreMarkerCopy 6#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    22#usize (Array.repeat 6#usize aspis_core.field.QM31.ZERO)
    (qm31_array_clone 6#usize _) (by change 2112 ≤ N; exact bound)
  obtain ⟨c,hc,lc⟩ := filled_success N success reserve .qm31x4
    (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    22#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO)
    (qm31_array_clone 4#usize _) (by change 1408 ≤ N; omega)
  obtain ⟨p,hp,lp⟩ := filled_success N success reserve .qm31
    aspis_core.field.QM31.Insts.CoreMarkerCopy
    22#usize aspis_core.field.QM31.ZERO (by rfl) (by change 352 ≤ N; omega)
  dsimp only [ReservationElement.carrier] at *
  change l.val.length = 22 at ll
  change c.val.length = 22 at lc
  change p.val.length = 22 at lp
  obtain ⟨l1,c1,p1,hloop,_,_,_,_⟩ := first_coefficients_loop rho aspis_core.field.QM31.ONE
    g 0#usize l c p cr qm31_one_canon (by decide) hs lg ll lc lp cg
    (by simpa only [UScalar.ofNatCore_val_eq,pow_zero] using absQM31_one)
    (by intro j hj; change j < 0 at hj; omega)
  refine ⟨⟨c1,l1,p1⟩,?_⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients
  try dsimp only
  simp only [aspis_r1_cost_probe.compact.QUERIES]
  refine (first_bind_return _ _ _).2 ⟨.Ok l,hl,?_⟩
  simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  try dsimp only
  refine (first_bind_return _ _ _).2 ⟨.Ok c,hc,?_⟩
  simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  try dsimp only
  refine (first_bind_return _ _ _).2 ⟨.Ok p,hp,?_⟩
  simp! only [
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,hloop]

#check coefficients_success
#print axioms coefficients_success
end AspisBlitzRustConvW4

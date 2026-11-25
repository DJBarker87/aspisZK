import I3BoundaryPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem boundary_sum_exact (poly : Array aspis_core.field.QM31 28#usize) (out : aspis_core.field.QM31)
    (success : aspis_core.state_only_sumcheck.state_only_boundary_sum poly=ok out) :
    CanonQM31 out ∧ absQM31 out=(qpoly poly).eval 0+(qpoly poly).eval 1 := by
  obtain ⟨co,eo⟩ := boundary_raw_readback poly out success
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=
      limbProjection l ((qpoly poly).eval 0+(qpoly poly).eval 1) := by
    intro l
    rw [limbProjection_native,eo l,boundaryNat_projection]
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols ⟨0,by decide⟩
    · exact cols ⟨1,by decide⟩
  · apply QuadraticAlgebra.ext
    · exact cols ⟨2,by decide⟩
    · exact cols ⟨3,by decide⟩

#print axioms boundary_sum_exact
end I3

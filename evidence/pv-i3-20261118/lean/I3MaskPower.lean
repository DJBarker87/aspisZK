import I3PreparedQM
import ClientQM31SquareRefine
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

theorem mask_power26_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ out, aspis_core.state_only_hiding.mask_power_26 x=ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x^26 := by
  obtain ⟨x2,h2,c2,e2⟩ := qm31_square_refines x hx
  obtain ⟨x4,h4,c4,e4⟩ := qm31_square_refines x2 c2
  obtain ⟨x8,h8,c8,e8⟩ := qm31_square_refines x4 c4
  obtain ⟨x16,h16,c16,e16⟩ := qm31_square_refines x8 c8
  obtain ⟨t,ht,ct,et⟩ := qm31_mul_refines x16 x8 c16 c8
  obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines t x2 ct c2
  refine ⟨out,?_,co,?_⟩
  · simp only [aspis_core.state_only_hiding.mask_power_26,h2,h4,h8,h16,ht,ho,bind_ok]
  · rw [eo,et,e16,e8,e4,e2]
    ring

#print axioms mask_power26_refines
end I3

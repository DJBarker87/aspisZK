import GuardModelNonVacuityGamma

/-! The gamma determinant is a norm times the second coordinate. This
symbolic identity avoids concrete power reduction for any gamma candidate. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

theorem quadratic_consecutive_det {F : Type*} [CommRing F] (u : F)
    (z : QuadraticAlgebra F u 0) (n : Nat) :
    (z^n).re*(z^(n+1)).im - (z^n).im*(z^(n+1)).re =
      (QuadraticAlgebra.norm z)^n*z.im := by
  calc
    _ = QuadraticAlgebra.norm (z^n)*z.im := by
      rw [pow_succ]
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        QuadraticAlgebra.norm_def]
      ring
    _ = _ := by rw [map_pow]

theorem gammaDet_norm {Ch : Type} (c : Public Ch) :
    gammaDet c = (QuadraticAlgebra.norm c.gamma)^27*c.gamma.im := by
  unfold gammaDet
  rw [show (28:Nat)=27+1 by rfl,quadratic_consecutive_det]

theorem gammaDet_nonzero_iff {Ch : Type} (c : Public Ch) :
    gammaDet c ≠ 0 ↔ c.gamma.im ≠ 0 := by
  rw [gammaDet_norm,mul_ne_zero_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨pow_ne_zero _ ?_,h⟩
    intro hz
    have hg : c.gamma=0 := QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hz
    exact h (congrArg QuadraticAlgebra.im hg)

theorem gamma_gate_iff {Ch : Type} (c : Public Ch) :
    PTOP.EndLink.G4c (matricesFixed c) ↔ c.gamma.im ≠ 0 := by
  change gammaDet c ≠ 0 ↔ c.gamma.im ≠ 0
  exact gammaDet_nonzero_iff c

#print axioms quadratic_consecutive_det
#print axioms gammaDet_nonzero_iff
#print axioms gamma_gate_iff
end PTOP.GuardModel

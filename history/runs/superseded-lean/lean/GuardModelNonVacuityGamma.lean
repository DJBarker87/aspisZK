import GuardModelCorrectedDefs

/-! A symbolic small-field certificate for the gamma gate. Powers are
handled by an even/odd identity before specialization to the concrete tower.
This is one gate, not a passing-guards non-vacuity assertion. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

theorem quadratic_generator_powers {F : Type*} [CommRing F] (u : F) (n : Nat) :
    (⟨0,1⟩ : QuadraticAlgebra F u 0)^(2*n) = ⟨u^n,0⟩ ∧
    (⟨0,1⟩ : QuadraticAlgebra F u 0)^(2*n+1) = ⟨0,u^n⟩ := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih =>
    have he : 2*(n+1) = (2*n+1)+1 := by omega
    have ho : 2*(n+1)+1 = (2*(n+1))+1 := rfl
    constructor
    · rw [he,pow_succ,ih.2]
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ] <;> ring
    · rw [ho,pow_succ,he,pow_succ,ih.2]
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ] <;> ring

def witnessGamma : WideE := ⟨0,1⟩

theorem witnessGamma_det :
    (witnessGamma^27).re*(witnessGamma^28).im -
      (witnessGamma^27).im*(witnessGamma^28).re = -wideU^27 := by
  have ho := (quadratic_generator_powers wideU 13).2
  have he := (quadratic_generator_powers wideU 14).1
  change witnessGamma^27 = _ at ho
  change witnessGamma^28 = _ at he
  rw [ho,he]
  change 0*0-wideU^13*wideU^14 = -wideU^27
  simp only [mul_zero,zero_sub]
  rw [←pow_add]

theorem witnessGamma_det_ne_zero :
    (witnessGamma^27).re*(witnessGamma^28).im -
      (witnessGamma^27).im*(witnessGamma^28).re ≠ 0 := by
  rw [witnessGamma_det]
  apply neg_ne_zero.mpr
  apply pow_ne_zero
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  exact one_ne_zero hi

attribute [local irreducible] witnessGamma

theorem gammaDet_congr {Ch : Type} (c : Public Ch) (z : WideE) (h : c.gamma=z) :
    gammaDet c = (z^27).re*(z^28).im - (z^27).im*(z^28).re := by
  unfold gammaDet
  rw [h]

#print axioms quadratic_generator_powers
#print axioms witnessGamma_det_ne_zero
#print axioms gammaDet_congr
end PTOP.GuardModel

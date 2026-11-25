import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem m31_decode_injective (a b : aspis_core.field.M31) (ca : CanonM31 a) (cb : CanonM31 b)
    (he : absM31 a=absM31 b) : a=b := by
  have h := congrArg ZMod.val he
  simp only [absM31,ZMod.val_natCast] at h
  rw [Nat.mod_eq_of_lt ca,Nat.mod_eq_of_lt cb] at h
  exact UScalar.eq_of_val_eq h

theorem cm31_decode_injective (a b : aspis_core.field.CM31) (ca : CanonCM31 a) (cb : CanonCM31 b)
    (he : absCM31 a=absCM31 b) : a=b := by
  have h0 : a.a=b.a := m31_decode_injective _ _ ca.1 cb.1 (congrArg QuadraticAlgebra.re he)
  have h1 : a.b=b.b := m31_decode_injective _ _ ca.2 cb.2 (congrArg QuadraticAlgebra.im he)
  cases a
  cases b
  exact congrArg₂ aspis_core.field.CM31.mk h0 h1

theorem qm31_decode_injective (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b)
    (he : absQM31 a=absQM31 b) : a=b := by
  have h0 : a.c0=b.c0 := cm31_decode_injective _ _ ca.1 cb.1 (congrArg QuadraticAlgebra.re he)
  have h1 : a.c1=b.c1 := cm31_decode_injective _ _ ca.2 cb.2 (congrArg QuadraticAlgebra.im he)
  cases a
  cases b
  exact congrArg₂ aspis_core.field.QM31.mk h0 h1

#print axioms m31_decode_injective
#print axioms cm31_decode_injective
#print axioms qm31_decode_injective
end I3

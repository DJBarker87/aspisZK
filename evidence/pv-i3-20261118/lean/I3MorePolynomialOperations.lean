import I3PolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem qm31_sub_polynomial (a b out : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b)
    (pa pb : Polynomial QM31Exact) (x : QM31Exact) (ea : absQM31 a=pa.eval x) (eb : absQM31 b=pb.eval x)
    (success : aspis_core.field.QM31.sub a b=ok out) : CanonQM31 out ∧ absQM31 out=(pa-pb).eval x := by
  obtain ⟨co,eo⟩ := returned_total (qm31_sub_refines a b ca cb) success
  exact ⟨co,by rw [eo,Polynomial.eval_sub,ea,eb]⟩

theorem qm31_mul_polynomial (a b out : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b)
    (pa pb : Polynomial QM31Exact) (x : QM31Exact) (ea : absQM31 a=pa.eval x) (eb : absQM31 b=pb.eval x)
    (success : aspis_core.field.QM31.mul a b=ok out) : CanonQM31 out ∧ absQM31 out=(pa*pb).eval x := by
  obtain ⟨co,eo⟩ := returned_total (qm31_mul_refines a b ca cb) success
  exact ⟨co,by rw [eo,Polynomial.eval_mul,ea,eb]⟩

theorem qm31_square_polynomial (a out : aspis_core.field.QM31) (ca : CanonQM31 a)
    (pa : Polynomial QM31Exact) (x : QM31Exact) (ea : absQM31 a=pa.eval x)
    (success : aspis_core.field.QM31.square a=ok out) : CanonQM31 out ∧ absQM31 out=(pa^2).eval x := by
  obtain ⟨co,eo⟩ := returned_total (qm31_square_refines a ca) success
  exact ⟨co,by rw [eo,Polynomial.eval_pow,ea]⟩

theorem qm31_scalar_polynomial (a out : aspis_core.field.QM31) (m : U32) (ca : CanonQM31 a) (cm : CanonM31 m)
    (pa : Polynomial QM31Exact) (x : QM31Exact) (ea : absQM31 a=pa.eval x)
    (success : aspis_core.field.QM31.mul_m31 a m=ok out) :
    CanonQM31 out ∧ absQM31 out=(pa*C (baseToQ (absM31 m))).eval x := by
  obtain ⟨co,eo⟩ := returned_total (qm31_scalar a m ca cm) success
  exact ⟨co,by rw [eo,Polynomial.eval_mul,Polynomial.eval_C,ea]⟩

#print axioms qm31_sub_polynomial
#print axioms qm31_mul_polynomial
#print axioms qm31_square_polynomial
#print axioms qm31_scalar_polynomial
end I3

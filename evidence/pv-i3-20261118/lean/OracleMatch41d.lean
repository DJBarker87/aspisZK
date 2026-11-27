import OracleExtraAlgebra41c
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ProtocolRecords
set_option maxHeartbeats 300000

/-- ADDED: coefficient array represents the model's 56 extracted values. -/
def ExtraCoefficients41 (dc : Column QM31Exact 10 →ₗ[QM31Exact] Vec QM31Exact 56)
    (column : Column QM31Exact 10)
    (coefficients : Array aspis_core.field.QM31 1024#usize) : Prop :=
  ∀ i : Fin 56, absQM31 coefficients.val[i.val]! = dc column i

theorem extra_match41
    (dc : Column QM31Exact 10 →ₗ[QM31Exact] Vec QM31Exact 56)
    (column : Column QM31Exact 10)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (x : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (added_coefficients : ExtraCoefficients41 dc column coefficients)
    (added_coord8 : (coord 8).eval z = x.getD 8 0)
    (added_coord9 : (coord 9).eval z = x.getD 9 0) :
    extraL dc (x.getD 8 0) (x.getD 9 0) column =
      (actualExtraPolynomial coefficients coord).eval z := by
  calc
    extraL dc (x.getD 8 0) (x.getD 9 0) column =
        (∑ i : Fin 28, Polynomial.monomial i.val (absQM31 coefficients.val[i.val]!)).eval (x.getD 8 0) +
        (∑ i : Fin 28, Polynomial.monomial i.val (absQM31 coefficients.val[28+i.val]!)).eval (x.getD 9 0) :=
      extraL_polynomial41 dc column (fun i => absQM31 coefficients.val[i]!) _ _ added_coefficients
    _ = (actualExtraPolynomial coefficients coord).eval z := by
      simp only [actualExtraPolynomial, extraPolynomial, Polynomial.eval_add, Polynomial.eval_comp,
        added_coord8, added_coord9, extraSide0_match41, extraSide1_match41]

#print axioms extra_match41
end I3

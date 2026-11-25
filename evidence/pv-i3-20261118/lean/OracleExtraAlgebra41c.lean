import OracleExtraAlgebra41b
import I3DefaultCoherence
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem extraSide0_match41 (coefficients : Array aspis_core.field.QM31 1024#usize) :
    extraSidePolynomial coefficients 0 =
      ∑ i : Fin 28, Polynomial.monomial i.val (absQM31 coefficients.val[i.val]!) := by
  unfold extraSidePolynomial
  rw [qm31_inhabited_coherent]
  simp only [Nat.zero_mul, Nat.zero_add]

theorem extraSide1_match41 (coefficients : Array aspis_core.field.QM31 1024#usize) :
    extraSidePolynomial coefficients 1 =
      ∑ i : Fin 28, Polynomial.monomial i.val (absQM31 coefficients.val[28+i.val]!) := by
  unfold extraSidePolynomial
  rw [qm31_inhabited_coherent]

#print axioms extraSide0_match41
#print axioms extraSide1_match41
end I3

import I3OracleTerms
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem actual_extra_degree (coefficients : Array aspis_core.field.QM31 1024#usize)
    (base : Nat → QM31Exact) (j : Fin 10) :
    (actualExtraPolynomial coefficients (selectorLine base j.val)).natDegree ≤ 27 := by
  apply extraPolynomial_degree
  all_goals unfold selectorLine; split_ifs <;> simp

#print axioms actual_extra_degree
end I3

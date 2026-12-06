import I3OracleSumDegree
noncomputable section
namespace I3
set_option backward.isDefEq.respectTransparency false
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem complete_oracle_degree (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact) (j : Fin 10) :
    (actualMaskPolynomial columns (selectorLine base j.val)+
      C (absQM31 eta)*actualTerminalPolynomial sp columns c (selectorLine base j.val)+
      actualExtraPolynomial coefficients (selectorLine base j.val)).natDegree ≤ 27 :=
  oracle_sum_degree sp columns c eta coefficients base j

#print axioms complete_oracle_degree
end I3

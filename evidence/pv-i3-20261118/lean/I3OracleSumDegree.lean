import I3ThreeTermDegree
import I3OracleMaskDegree
import I3OracleTerminalDegree
import I3OracleExtraDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem oracle_sum_degree (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact) (j : Fin 10) :
    (actualMaskPolynomial columns (selectorLine base j.val)+
      C (absQM31 eta)*actualTerminalPolynomial sp columns c (selectorLine base j.val)+
      actualExtraPolynomial coefficients (selectorLine base j.val)).natDegree ≤ 27 :=
  three_term_degree _ _ _ 27 (actual_mask_degree columns base j)
    (actual_scaled_terminal_degree sp columns c eta base j) (actual_extra_degree coefficients base j)

#print axioms oracle_sum_degree
end I3

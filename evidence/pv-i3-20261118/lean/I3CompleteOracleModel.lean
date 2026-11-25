import I3OracleTerms
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def completeOraclePolynomial (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (coord : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  actualMaskPolynomial columns coord+C (absQM31 eta)*actualTerminalPolynomial sp columns c coord+
    actualExtraPolynomial coefficients coord

end I3

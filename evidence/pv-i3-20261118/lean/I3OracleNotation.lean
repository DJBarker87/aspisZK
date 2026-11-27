import I3OracleTerms
namespace I3
/-- Syntax only: keeps the complete sum explicit in checked theorem types. -/
macro "oracleTerm(" sp:term "," columns:term "," challenges:term "," eta:term "," coefficients:term "," coord:term ")" : term =>
  `(actualMaskPolynomial $columns $coord + Polynomial.C (PVQM31.absQM31 $eta) *
    actualTerminalPolynomial $sp $columns $challenges $coord + actualExtraPolynomial $coefficients $coord)
end I3

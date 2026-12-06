import I3OracleTerms
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem actual_scaled_terminal_degree (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (base : Nat → QM31Exact) (j : Fin 10) :
    (C (absQM31 eta)*actualTerminalPolynomial sp columns c (selectorLine base j.val)).natDegree ≤ 27 := by
  have ht : (actualTerminalPolynomial sp columns c (selectorLine base j.val)).natDegree ≤ 27 := by
    unfold actualTerminalPolynomial
    rw [selectorLine_coordinate]
    exact actual_terminal_degree sp c.lambda (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
      (fun i => absQM31 c.zc[i.val]!) columns base j
  exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using ht)

#print axioms actual_scaled_terminal_degree
end I3

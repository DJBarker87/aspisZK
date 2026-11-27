import ValidJoin45d
import ValidJoin45e2

noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial encodeColumns42 maskLine45 extraLine45

theorem scaled_polynomial_degree45 {F : Type} [Field F] (eta : F)
    (p : Polynomial F) (hp : p.natDegree ≤ 27) : (C eta * p).natDegree ≤ 27 :=
  Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using hp)

theorem terminal_line_degree45 (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (b : Nat → QM31Exact) (j : Fin 10) :
    (actualTerminalPolynomial sp columns c (selectorLine b j.val)).natDegree ≤ 27 := by
  unfold actualTerminalPolynomial
  rw [selectorLine_coordinate]
  exact actual_terminal_degree sp c.lambda (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
    (fun i => absQM31 c.zc[i.val]!) columns b j

#print axioms scaled_polynomial_degree45
#print axioms terminal_line_degree45
end I3

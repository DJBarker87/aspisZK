import I3ActualTerminalDegree
import I3Extra
import I3SelectedMaskReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
def actualMaskPolynomial (columns : QColumns) (coord : Nat → Polynomial QM31Exact) :=
  let lanes := claimAtPolynomial columns (fun i : Fin 10 => coord i.val)
  selectedMaskPolynomial (lanes 0) (fun i => lanes 0 (16+i)) (lanes 0 27) coord

def actualTerminalPolynomial (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (coord : Nat → Polynomial QM31Exact) :=
  completeTerminalPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
    (fun i => absQM31 c.zc[i.val]!) (actualSelectedPolynomial columns (fun i => coord i.val)) coord

def actualExtraPolynomial (coefficients : Array aspis_core.field.QM31 1024#usize)
    (coord : Nat → Polynomial QM31Exact) := extraPolynomial coefficients (coord 8) (coord 9)

end I3

import I3FlattenPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def actualSelectedPolynomial (columns : QColumns) (point : Fin 10 → Polynomial QM31Exact) :=
  flattenPolynomial (claimAtPolynomial columns point)

theorem actualSelectedPolynomial_degree (columns : QColumns) (base : Fin 10 → QM31Exact) (j : Fin 10)
    (w l : Nat) (hw : w < 3) (hl : l < 28) :
    (actualSelectedPolynomial columns (coordinatePolynomial base j) (w*28+l)).natDegree ≤
      if w=1 then j.val+1 else 1 := by
  unfold actualSelectedPolynomial
  rw [flattenPolynomial_cell _ w l hw hl]
  exact claimAtPolynomial_degree columns base j w l hw (by omega)

#print axioms actualSelectedPolynomial_degree
end I3

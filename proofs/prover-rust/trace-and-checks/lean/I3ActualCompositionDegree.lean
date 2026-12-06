import I3ActualSelectedPolynomial
import I3SelectorCoordinateLine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem actual_composition_degree (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta : QM31Exact)
    (columns : QColumns) (base : Nat → QM31Exact) (j : Fin 10) :
    (completeCompositionPolynomial sp lambda chi theta
      (actualSelectedPolynomial columns (coordinatePolynomial (fun i => base i.val) j))
      (selectorLine base j.val)).natDegree ≤ 26 := by
  apply completeCompositionPolynomial_degree sp lambda chi theta _ _
    (if j.val < 6 then 1 else 0) (if j.val < 6 then 0 else 1)
    (by split_ifs <;> decide)
    (highSelectorPolynomial_degree base j.val) (fun i => lowSelectorPolynomial_degree base j.val i j.isLt)
  · intro l hl
    simpa using actualSelectedPolynomial_degree columns (fun i => base i.val) j 0 l (by decide) hl
  · intro l hl
    have h := actualSelectedPolynomial_degree columns (fun i => base i.val) j 1 l (by decide) (by omega)
    simp only [show (1 : Nat)=1 from rfl,ite_true,one_mul] at h
    have hj := j.isLt
    exact h.trans (by omega)
  · intro l hl
    simpa using actualSelectedPolynomial_degree columns (fun i => base i.val) j 2 l (by decide) (by omega)

#print axioms actual_composition_degree
end I3

import I3ActualCompositionDegree
import I3CompleteTerminalReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem actual_terminal_degree (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta mu : QM31Exact)
    (zc : Fin 10 → QM31Exact) (columns : QColumns) (base : Nat → QM31Exact) (j : Fin 10) :
    (completeTerminalPolynomial sp lambda chi theta mu zc
      (actualSelectedPolynomial columns (coordinatePolynomial (fun i => base i.val) j))
      (selectorLine base j.val)).natDegree ≤ 27 := by
  have hh := highSelectorPolynomial_degree base j.val
  have hl := fun i => lowSelectorPolynomial_degree base j.val i j.isLt
  have ha : (activePrefixPolynomial (pointHighPolynomial (selectorLine base j.val))
      (pointLowPolynomial (selectorLine base j.val)) 64).natDegree ≤ 1 := by
    have h := activePrefixPolynomial_degree _ _ (if j.val < 6 then 1 else 0) (if j.val < 6 then 0 else 1) 64 hh hl
    split_ifs at h <;> exact h
  have he : (equalityPolynomial zc (fun i : Fin 10 => selectorLine base j.val i.val)).natDegree ≤ 1 := by
    rw [selectorLine_coordinate]
    exact equality_line_degree zc (fun i => base i.val) j
  have hhelper : (actualSelectedPolynomial columns (coordinatePolynomial (fun i => base i.val) j) 26).natDegree ≤ 1 := by
    simpa using actualSelectedPolynomial_degree columns (fun i => base i.val) j 0 26 (by decide) (by decide)
  exact terminalPartsPolynomial_degree mu _ _ _ _ he
    (actual_composition_degree sp lambda chi theta columns base j) hhelper ha

#print axioms actual_terminal_degree
end I3

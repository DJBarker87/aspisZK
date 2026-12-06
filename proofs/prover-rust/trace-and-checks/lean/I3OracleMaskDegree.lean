import I3OracleTerms
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem actual_mask_degree (columns : QColumns) (base : Nat → QM31Exact) (j : Fin 10) :
    (actualMaskPolynomial columns (selectorLine base j.val)).natDegree ≤ 27 := by
  have hd : ∀ i, (selectorLine base j.val i).natDegree ≤ 1 := by
    intro i
    unfold selectorLine
    split_ifs <;> simp
  have hl : ∀ l, l < 29 →
      (claimAtPolynomial columns (coordinatePolynomial (fun i => base i.val) j) 0 l).natDegree ≤ 1 := by
    intro l hl
    simpa using claimAtPolynomial_degree columns (fun i => base i.val) j 0 l (by decide) hl
  unfold actualMaskPolynomial
  rw [selectorLine_coordinate]
  exact selectedMaskPolynomial_degree _ _ _ _ (fun i hi => hl i (by omega))
    (fun i hi => hl (16+i) (by omega)) (hl 27 (by decide)) (fun i _ => hd i)

#print axioms actual_mask_degree
end I3

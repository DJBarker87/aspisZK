import I3ValueMapReadback
import I3ValueRangeModel
import I3PreweightedReadback
import I3PartialRangeS7Core
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def valueRangeSelectorPolynomial (high low : Nat → Polynomial QM31Exact) :=
  ((0+valueSelectorPolynomial high low 0)+valueSelectorPolynomial high low 1)+valueSelectorPolynomial high low 2

def valueConservationSelector (high low : Nat → Polynomial QM31Exact) :=
  rowSelectorPolynomial high low (Usize.wrapping_add (Usize.wrapping_mul 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 6#usize)

def valueConservationPolynomial (fee : Polynomial QM31Exact) (high low z succ : Nat → Polynomial QM31Exact) (j : Nat) :=
  valueConservationSelector high low*(if j=0 then z 0-z 1-z 2 else succ 0-succ 1-fee)

def valuePackedPolynomial (fee : Polynomial QM31Exact) (high low z succ xor old : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial (preweightedPolynomial (preweightedPolynomial old (fun j => valueRangeSelectorPolynomial high low*valueRawPolynomial z succ xor j) 49 33)
      (fun j => valueConservationSelector high low*partialRangePolynomial z succ xor j) 49 31)
    (valueConservationPolynomial fee high low z succ) 82 2

theorem valueRangeSelectorPolynomial_degree (high low : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1) :
    (valueRangeSelectorPolynomial high low).natDegree ≤ 2 := by
  have h := valueSelectorPolynomial_degree high low hh hl
  unfold valueRangeSelectorPolynomial
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ (h 2)
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ (h 1)
  simpa using h 0

#print axioms valueRangeSelectorPolynomial_degree
end I3

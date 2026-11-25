import I3MorePolynomialOperations
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def initialLanePolynomial (rate full : Polynomial QM31Exact) (opening : Nat → Polynomial QM31Exact) (lane : Nat) :=
  (if lane < 8 then rate else full)*opening lane

theorem initialLanePolynomial_degree (rate full : Polynomial QM31Exact) (opening : Nat → Polynomial QM31Exact)
    (lane ds dz : Nat) (hr : rate.natDegree ≤ ds) (hf : full.natDegree ≤ ds)
    (hz : (opening lane).natDegree ≤ dz) : (initialLanePolynomial rate full opening lane).natDegree ≤ ds+dz := by
  have hs : (if lane < 8 then rate else full).natDegree ≤ ds := by split_ifs <;> assumption
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms initialLanePolynomial_degree
end I3

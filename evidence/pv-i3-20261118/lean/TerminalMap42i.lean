import TerminalMap42c
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem digestAppendPolynomial_map42 (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact) (n : Nat) (j42 : Nat) :
    H (digestAppendPolynomial source high low z old n j42) = digestAppendPolynomial source (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (old i)) n j42 := by
  classical
  simp only [digestAppendPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), (digestPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestAppendPolynomial_map42


theorem digestWalkPolynomial_map42 (source : DigestSource) (high low z old : Nat → Polynomial QM31Exact) (k j : Nat) :
    H (digestWalkPolynomial source high low z old k j) =
    digestWalkPolynomial source (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (old i)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [digestWalkPolynomial, digestAppendPolynomial_map42 H hC, ih]

#print axioms digestWalkPolynomial_map42
end I3

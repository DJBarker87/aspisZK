import TerminalMap42b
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

theorem maskPathPolynomial_map42 (p : Nat → Polynomial QM31Exact) (complement : Bool) (mask : U16) :
    H (maskPathPolynomial p complement mask) = maskPathPolynomial (fun i => H (p i)) complement mask := by
  induction mask using (measure (fun m : U16 => m.val)).wf.induction with
  | h mask ih =>
    conv_lhs => rw [maskPathPolynomial]
    conv_rhs => rw [maskPathPolynomial]
    by_cases hm : mask = 0#u16
    · simp only [dif_pos hm, map_zero]
    · simp only [dif_neg hm, map_add, ih (maskTail mask) (maskTail_decreases mask hm)]
      cases complement <;> simp only [Bool.false_eq_true, reduceIte, map_neg]

theorem booleanPrefixPolynomial_map42 (old p : Nat → Polynomial QM31Exact) (offset k j : Nat) :
    H (booleanPrefixPolynomial old p offset k j) =
    booleanPrefixPolynomial (fun i => H (old i)) (fun i => H (p i)) offset k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [booleanPrefixPolynomial, updatePolynomial_map42 H hC, booleanPolynomial, map_sub, map_mul]
    congr 1
    funext i
    exact ih i

theorem occupancyPrefixPolynomial_map42 (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (k j : Nat) :
    H (occupancyPrefixPolynomial old p m b k j) =
    occupancyPrefixPolynomial (fun i => H (old i)) (fun i => H (p i)) (H m) (H b) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [occupancyPrefixPolynomial, updatePolynomial_map42 H hC, map_mul]
    congr 1
    funext i
    exact ih i

theorem pathPrefixPolynomial_map42 (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (k j : Nat) :
    H (pathPrefixPolynomial s bit p ps k j) =
    pathPrefixPolynomial (H s) (H bit) (fun i => H (p i)) (fun i => H (ps i)) k j := by
  induction k generalizing j with
  | zero => simp only [pathPrefixPolynomial, updatePolynomial_map42 H hC, map_zero, map_mul, map_sub, map_one]
  | succ k ih =>
    simp only [pathPrefixPolynomial, updatePolynomial_map42 H hC, pathLeftPolynomial, pathRightPolynomial,
      map_mul, map_sub, map_one, ih]

theorem digestPrefixPolynomial_map42 (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact)
    (start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (k j : Nat) :
    H (digestPrefixPolynomial old p s start expected tweak k j) =
    digestPrefixPolynomial (fun i => H (old i)) (fun i => H (p i)) (H s) start expected tweak k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [digestPrefixPolynomial, updatePolynomial_map42 H hC, map_add, map_mul, map_sub, hC]
    congr 1
    funext i
    exact ih i

#print axioms maskPathPolynomial_map42
#print axioms booleanPrefixPolynomial_map42
#print axioms occupancyPrefixPolynomial_map42
#print axioms pathPrefixPolynomial_map42
#print axioms digestPrefixPolynomial_map42
end I3

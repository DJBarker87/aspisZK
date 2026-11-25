import I3PatternTableLoop
import I3ResultValue
import I3ArrayDefault
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def patternPowerTable (lambda : aspis_core.field.QM31) :=
  (successfulValue (aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0 lambda
    (Array.repeat 16#usize aspis_core.field.QM31.ZERO) lambda 0#usize)).1

def compressedPatternPolynomial (lambda : aspis_core.field.QM31)
    (opening : Nat → Polynomial QM31Exact) (j : Nat) : Polynomial QM31Exact :=
  if j<14 then patternPrefixPolynomial opening (patternPowerTable lambda) copyPatterns[j]! 16 else 0

theorem compressedPatternPolynomial_degree (lambda : aspis_core.field.QM31)
    (opening : Nat → Polynomial QM31Exact) (d j : Nat) (ho : ∀ i, (opening i).natDegree≤d) :
    (compressedPatternPolynomial lambda opening j).natDegree≤d := by
  unfold compressedPatternPolynomial
  split_ifs
  · exact patternPrefixPolynomial_degree opening _ _ d 16 ho
  · simp

theorem pattern_values_polynomial (platform : I1.PlatformWord64)
    (openings : Array aspis_core.field.QM31 16#usize) (lambda : aspis_core.field.QM31)
    (out : Array aspis_core.field.QM31 14#usize)
    (co : ∀ q ∈ openings.val, CanonQM31 q) (cl : CanonQM31 lambda)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (ep : ∀ j, (p j).eval x=absQM31 openings[j]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values openings lambda=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j,
      absQM31 out[j]! =(compressedPatternPolynomial lambda p j).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values
    aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal at success
  obtain ⟨⟨powers,limb⟩,hpowers,success⟩ := I1.bind_returns _ _ _ success
  have cp := pattern_power_table_canonical lambda lambda _ powers 0#usize limb cl cl
    (I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon) hpowers
  obtain ⟨cout,eout⟩ := pattern_table_loop platform openings powers out limb co cp p x ep success
  have epowers : patternPowerTable lambda=powers := by
    unfold patternPowerTable
    rw [successfulValue_eq _ (powers,limb) hpowers]
  refine ⟨cout,?_⟩
  intro j
  unfold compressedPatternPolynomial
  by_cases hj : j<14
  · rw [if_pos hj,epowers]
    exact eout ⟨j,hj⟩
  · rw [if_neg hj,Polynomial.eval_zero,array_default_ge out j (by change 14≤j; omega),absQM31_default]

#print axioms compressedPatternPolynomial_degree
#print axioms pattern_values_polynomial
end I3

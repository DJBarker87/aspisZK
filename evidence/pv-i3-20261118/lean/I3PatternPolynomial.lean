import I3PatternPowers
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def patternCellPolynomial (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern) (i : Nat) :=
  if pattern.kinds[i]! =1#u8 then C (absQM31 powers[i]!)*
    (opening (core.convert.num.FromUsizeU8.from pattern.columns[i]!).val+C (baseToQ (absM31 pattern.offsets[i]!))) else 0

def patternPrefixPolynomial (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern) (k : Nat) :=
  ∑ i ∈ Finset.range k, patternCellPolynomial opening powers pattern i

theorem patternCellPolynomial_degree (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (d i : Nat) (ho : ∀ j, (opening j).natDegree≤d) :
    (patternCellPolynomial opening powers pattern i).natDegree≤d := by
  unfold patternCellPolynomial
  split_ifs
  · have ha : (opening (core.convert.num.FromUsizeU8.from pattern.columns[i]!).val+
        C (baseToQ (absM31 pattern.offsets[i]!))).natDegree≤d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (ho _) (by simp))
    exact Polynomial.natDegree_mul_le.trans (by simpa using ha)
  · simp

theorem patternPrefixPolynomial_degree (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (d k : Nat) (ho : ∀ j, (opening j).natDegree≤d) :
    (patternPrefixPolynomial opening powers pattern k).natDegree≤d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact patternCellPolynomial_degree opening powers pattern d i ho

#print axioms patternCellPolynomial_degree
#print axioms patternPrefixPolynomial_degree
end I3

import ValidJoin48c
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyPatterns patternPowerTable

/-- The lambda-compression readback is symbolic in all sixteen openings.
ADDED opening_eval48 names the local polynomial evaluation antecedent. -/
theorem pattern_eval48 (platform : I1.PlatformWord64)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (opening : Nat → Polynomial QM31Exact) (o : Fin 16 → QM31Exact) (x : QM31Exact)
    (added_opening_eval48 : ∀ i : Fin 16, (opening i.val).eval x = o i) (p : Fin 14) :
    (compressedPatternPolynomial lambda opening p.val).eval x =
      R0P.copyPatternValuesLiteral o (absQM31 lambda) p := by
  rw [R0P.copy_pattern_values_eq]
  unfold compressedPatternPolynomial
  rw [if_pos p.isLt]
  unfold patternPrefixPolynomial
  rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hk,hc,hoff⟩ := pattern_descriptors48 p i
  unfold patternCellPolynomial
  by_cases hkind : (R0P.copyPatterns p).kinds i = 1
  · have hekind : (copyPatterns[p.val]!).kinds[i.val]! = 1#u8 :=
      UScalar.eq_of_val_eq (hk.symm.trans hkind)
    rw [if_pos hekind, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_C, pattern_power_table25 platform lambda hlam i.val i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq, ← hc, added_opening_eval48,
      base_word_nat44, ← hoff]
    simp only [R0P.copyPatternTuple, if_pos hkind]
  · have hekind : (copyPatterns[p.val]!).kinds[i.val]! ≠ 1#u8 := by
      intro he
      apply hkind
      exact hk.trans (congrArg UScalar.val he)
    rw [if_neg hekind, Polynomial.eval_zero]
    simp only [R0P.copyPatternTuple, if_neg hkind, mul_zero]

#print axioms pattern_eval48
end I3

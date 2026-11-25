import I3Polynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem root_coeffs_polynomial (old out : Array aspis_core.field.M31 28#usize)
    (root : aspis_core.field.M31)
    (hc : ∀ j, j<28 → absM31 out[j]! = rootCoeff old root j)
    (htop : absM31 old[27]! = 0) :
    mpoly out = mpoly old * (X - C (absM31 root)) := by
  ext j
  cases j with
  | zero =>
    rw [mpoly_coeff_lt out 0 (by omega), hc 0 (by omega)]
    simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_mul_C, mpoly_coeff_lt old 0 (by omega),
      rootCoeff, shiftedCoeff, ↓reduceIte, zero_sub]
  | succ j =>
    rw [Polynomial.coeff_mul_X_sub_C]
    by_cases hj : j+1<28
    · rw [mpoly_coeff_lt out _ hj, hc _ hj,
        mpoly_coeff_lt old j (by omega), mpoly_coeff_lt old (j+1) hj]
      simp only [rootCoeff, shiftedCoeff, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    · rw [mpoly_coeff_ge out (j+1) (by omega), mpoly_coeff_ge old (j+1) (by omega)]
      by_cases he : j=27
      · subst j
        rw [mpoly_coeff_lt old 27 (by omega), htop, zero_mul, sub_zero]
      · rw [mpoly_coeff_ge old j (by omega), zero_mul, sub_zero]

/-- The emitted descending loop, with the pre-existing zero tail made explicit. -/
theorem multiply_root_loop_polynomial (platform : I1.PlatformWord64)
    (old out : Array aspis_core.field.M31 28#usize) (root : aspis_core.field.M31)
    (K : Usize) (hK : 1 ≤ K.val ∧ K.val ≤ 28)
    (hb : ∀ x ∈ old.val, CanonM31 x) (hr : CanonM31 root)
    (htail : ∀ j, K.val-1 ≤ j → j<28 → absM31 old[j]! = 0)
    (success : host_sumcheck.multiply_by_root_loop old root K = ok out) :
    (∀ x ∈ out.val, CanonM31 x) ∧
      mpoly out = mpoly old * (X-C (absM31 root)) := by
  obtain ⟨canon,hchanged,hframe⟩ := multiply_root_loop_refines platform old out root K hK.2 hb hr success
  refine ⟨canon, root_coeffs_polynomial old out root ?_ (htail 27 (by omega) (by omega))⟩
  intro j hj
  by_cases hjK : j<K.val
  · exact hchanged j hjK
  · rw [hframe j (by omega), htail j (by omega) hj]
    have hz : j≠0 := by omega
    simp only [rootCoeff, shiftedCoeff, ite_eq_right hz]
    rw [htail (j-1) (by omega) (by omega), htail j (by omega) hj, zero_mul, sub_zero]

#print axioms root_coeffs_polynomial
#print axioms multiply_root_loop_polynomial
end I3

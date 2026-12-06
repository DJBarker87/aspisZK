import I3RootPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem small_root (j : Usize) (hj : j.val<28) :
    CanonM31 (UScalar.cast .U32 j) ∧ absM31 (UScalar.cast .U32 j) = (j.val : M31Exact) := by
  have hc : (UScalar.cast .U32 j).val = j.val := by
    rw [UScalar.cast_val_eq]
    change j.val % 4294967296 = j.val
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · unfold CanonM31
    rw [hc]
    change j.val<2147483647
    omega
  · unfold absM31
    rw [hc]

theorem multiply_root_refines (platform : I1.PlatformWord64)
    (old out : Array aspis_core.field.M31 28#usize) (degree j : Usize)
    (hd : degree.val≤26) (hj : j.val<28)
    (hb : ∀ x ∈ old.val, CanonM31 x) (hdeg : (mpoly old).natDegree ≤ degree.val)
    (success : host_sumcheck.multiply_by_root old degree j = ok out) :
    (∀ x ∈ out.val, CanonM31 x) ∧
      mpoly out = mpoly old * (X-C (j.val : M31Exact)) := by
  unfold host_sumcheck.multiply_by_root at success
  simp only [lift, bind_ok] at success
  have hv : (Usize.wrapping_add degree 2#usize).val = degree.val+2 := by
    simpa only [show (2#usize).val = 2 from rfl] using
      I2.wrap_add_small platform degree 2#usize (by simp; omega)
  obtain ⟨hr,he⟩ := small_root j hj
  obtain ⟨canon,poly⟩ := multiply_root_loop_polynomial platform old out _ _
    (by rw [hv]; omega) hb hr (by
      intro k hk hlt
      rw [←mpoly_coeff_lt old k hlt]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hv] at hk
      omega) success
  exact ⟨canon, by simpa only [he] using poly⟩

#print axioms small_root
#print axioms multiply_root_refines
end I3

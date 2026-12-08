import R2LAttemptExtraField

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The source suffix normalization is a full elementary scaling on a row
whose earlier coordinates are zero. The inverse is guarded by actual raw nonzero.
No unguarded inverse-at-zero equation is used. -/
theorem extra_mask_normalize_elementary (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (col : Usize) (hc : col.val < 5)
    (canonical : ∀ k : Nat, k < 5 → CanonM31 row[k]!)
    (nonzero : row[col.val]! ≠ aspis_core.field.M31.ZERO)
    (prefixZero : ∀ k : Nat, k < col.val → absM31 row[k]! = 0) :
    ∃ inverse out,
      prover.extra_mask_pivot_inverse row col = ok inverse ∧
      prover.extra_mask_normalize_row row inverse col = ok out ∧
      CanonM31 inverse ∧ out[col.val]! = aspis_core.field.M31.ONE ∧
      ∀ k : Nat, k < 5 → CanonM31 out[k]! ∧
        absM31 out[k]! = absM31 row[k]! * (absM31 row[col.val]!)⁻¹ := by
  obtain ⟨inverse, hinv, ci, einv⟩ :=
    extra_mask_pivot_inverse_nonzero row col hc (canonical _ hc) nonzero
  obtain ⟨out, hout, post⟩ := extra_mask_normalize_row_field platform row inverse col canonical ci
  have nonzeroField : absM31 row[col.val]! ≠ 0 := by
    intro h
    exact nonzero (absM31_injective_on _ _ (canonical _ hc) m31_zero_canon
      (h.trans absM31_zero.symm))
  have pivotOne : out[col.val]! = aspis_core.field.M31.ONE := by
    apply absM31_injective_on _ _ (post _ hc).1 m31_one_canon
    have field := (post _ hc).2
    simpa only [le_refl, ite_true, einv, mul_inv_cancel₀ nonzeroField, absM31_one] using field
  refine ⟨inverse, out, hinv, hout, ci, pivotOne, ?_⟩
  intro k hk
  refine ⟨(post k hk).1, ?_⟩
  by_cases inside : col.val ≤ k
  · simpa only [inside, ite_true, einv] using (post k hk).2
  · have hz := prefixZero k (by omega)
    simpa only [inside, ite_false, hz, zero_mul] using (post k hk).2

/-- The exact source suffix elimination is a full elementary subtraction when
the pivot row is zero before the pivot column. Earlier target entries are kept. -/
theorem extra_mask_eliminate_elementary (platform : I1.PlatformWord64)
    (row pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31)
    (col : Usize)
    (cr : ∀ k : Nat, k < 5 → CanonM31 row[k]!)
    (cp : ∀ k : Nat, k < 5 → CanonM31 pivot[k]!) (cf : CanonM31 factor)
    (prefixZero : ∀ k : Nat, k < col.val → absM31 pivot[k]! = 0) :
    ∃ out, prover.extra_mask_eliminate_row row pivot factor col = ok out ∧
      ∀ k : Nat, k < 5 → CanonM31 out[k]! ∧
        absM31 out[k]! = absM31 row[k]! - absM31 factor * absM31 pivot[k]! := by
  obtain ⟨out, hout, post⟩ := extra_mask_eliminate_row_field platform row pivot factor col cr cp cf
  refine ⟨out, hout, ?_⟩
  intro k hk
  refine ⟨(post k hk).1, ?_⟩
  by_cases inside : col.val ≤ k
  · simpa only [inside, ite_true] using (post k hk).2
  · have hz := prefixZero k (by omega)
    simpa only [inside, ite_false, hz, mul_zero, sub_zero] using (post k hk).2

/-- A normalized pivot eliminates the selected target coordinate to literal
canonical zero, with no successful-run assumption. -/
theorem extra_mask_eliminate_pivot_zero (platform : I1.PlatformWord64)
    (row pivot : Array aspis_core.field.M31 5#usize) (col : Usize) (hc : col.val < 5)
    (cr : ∀ k : Nat, k < 5 → CanonM31 row[k]!)
    (cp : ∀ k : Nat, k < 5 → CanonM31 pivot[k]!)
    (pivotOne : pivot[col.val]! = aspis_core.field.M31.ONE) :
    ∃ out, prover.extra_mask_eliminate_row row pivot row[col.val]! col = ok out ∧
      out[col.val]! = aspis_core.field.M31.ZERO := by
  obtain ⟨out, hout, post⟩ := extra_mask_eliminate_row_field platform row pivot row[col.val]! col cr cp (cr _ hc)
  refine ⟨out, hout, ?_⟩
  apply absM31_injective_on _ _ (post _ hc).1 m31_zero_canon
  simpa only [le_refl, ite_true, pivotOne, absM31_one, mul_one, sub_self, absM31_zero]
    using (post _ hc).2

#print axioms extra_mask_normalize_elementary
#print axioms extra_mask_eliminate_elementary
#print axioms extra_mask_eliminate_pivot_zero
end PTOP.R2L
end

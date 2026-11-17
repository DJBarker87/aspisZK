import AspisNumeric

/-! Arithmetic only. No probability bound for an adaptive campaign is asserted.
The first inequality in the CAMPAIGN brief remains a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Numeric
open AspisR1 AspisPerStep.RowStarts AspisRowStarts40

/-- The proposed campaign expression, not a proved failure probability. -/
def rhs (Q k : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q + 1111*k) + (Q : ℚ)*capMax +
    (k : ℚ)*(verifierCharge40 + 1/(2:ℚ)^126 + 1/(2:ℚ)^454)

theorem range_core (q k : ℚ) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (ht : q + k ≤ 2^132) :
    6*(q+1111*k)^2/(256^32 : ℚ) + q*capMax +
      k*(verifierCharge40 + 1/(2:ℚ)^126 + 1/(2:ℚ)^454) ≤
        (q+k)/2^100 := by
  have hb0 : 0 ≤ q+1111*k := by positivity
  have hb : q+1111*k ≤ 1111*(q+k) := by linarith
  have hs : (q+1111*k)^2 ≤ 1111^2*(q+k)^2 := by nlinarith
  have htt : (q+k)^2 ≤ 2^132*(q+k) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hq hk)]
  have hcoll : 6*(q+1111*k)^2/(256^32 : ℚ) ≤
      (6*1111^2*2^132/(2:ℚ)^256)*(q+k) := by
    have he : (256^32 : ℚ) = 2^256 := by norm_num
    rw [he]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^256)).mpr
    nlinarith
  have hc := mul_le_mul_of_nonneg_left AspisNumeric.capMax_le hq
  have hv := mul_le_mul_of_nonneg_left AspisNumeric.verifierCharge40_le hk
  have hscan := mul_le_mul_of_nonneg_left AspisNumeric.scan_le hk
  generalize 1/(2:ℚ)^454 = scan at hscan ⊢
  norm_num at hcoll hc hv hscan ⊢
  linarith

/-- A sufficient exact range for the proposed expression. Not claimed maximal. -/
theorem rhs_le_work (Q k : Nat) (h : Q+k ≤ 2^132) :
    rhs Q k ≤ ((Q : ℚ)+(k : ℚ))/2^100 := by
  have ht : (Q : ℚ)+(k : ℚ) ≤ 2^132 := by exact_mod_cast h
  unfold rhs BinCombinedMerkleCollision.kappa
  push_cast
  exact range_core Q k (Nat.cast_nonneg _) (Nat.cast_nonneg _) ht

/-- The old single-proof range cannot be reused for this *expression*.
This says nothing about the actual probability (which is at most one). -/
theorem old_range_expression_violator :
    ¬ rhs 0 (2^134) ≤ ((0 : ℚ)+((2^134 : Nat) : ℚ))/2^100 := by
  have hc : ((2^134 : Nat) : ℚ)*
      (verifierCharge40 + 1/(2:ℚ)^126 + 1/(2:ℚ)^454) ≥ 0 := by
    have hv := AspisNumeric.verifierCharge40_ge
    positivity
  unfold rhs BinCombinedMerkleCollision.kappa
  norm_num at hc ⊢
  linarith

#check @rhs_le_work
#print axioms rhs_le_work
#check @range_core
#print axioms range_core
#check @old_range_expression_violator
#print axioms old_range_expression_violator
end AspisCampaign.Numeric
end

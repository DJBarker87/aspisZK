import F2AverageSiteCharge

/-! Preserve the entire small-budget floor and the original collision allowance. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open WitnessHardnessN1 UtxoConservation

theorem site_capacity (N t b : Nat) (hb : b ≤ 2^100) (ht : 33*t ≤ N) :
    min 8000 (N+1) + t*b ≤ 2^95*N + 2^11 := by
  have h := Nat.mul_le_mul_left t hb
  omega

theorem site_budget (N t b : Nat) (hn : N ≤ 2^113+2^33)
    (c d : ℚ) (hc : c ≤ 2^20 * ((min 8000 (N+1):Nat)/p8))
    (hd : d ≤ 2^20 * (((t*b:Nat):ℚ)/p8))
    (h : min 8000 (N+1) + t*b ≤ 2^95*N + 2^11) :
    epsP2Coll N + c + d ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hz : 0 ≤ epsB4 (2^20) N :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) p8_pos.le)
  rw [add_assoc]
  apply le_trans _ (full_capacity N (2^20) (2^95*N + 2^11) hn (by norm_num) (schedule_capacity N))
  apply add_le_add (le_add_of_nonneg_left hz)
  apply (add_le_add hc hd).trans
  rw [← mul_add,← add_div,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ p8_pos.le
  exact_mod_cast h

#print axioms site_capacity
#print axioms site_budget
end AspisE2E.F2Average

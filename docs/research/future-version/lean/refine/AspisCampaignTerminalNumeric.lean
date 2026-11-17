import AspisCampaignTerminalDensity
import AspisCampaignNumeric

/-! Round 6 arithmetic for the candidate terminal envelope. No probability
inequality for this expression is assumed or asserted in this module. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open AspisR1

/-- An independent-row envelope, NOT the maximum decoded-start mass capTerm. -/
def terminalEnvelope : ℚ := 21*circleCeiling

def submissionCoefficient : ℚ := (2:ℚ)^100 *
  (AspisRowStarts40.verifierCharge40 + 975*terminalEnvelope +
    1/(2:ℚ)^126 + 1/(2:ℚ)^454)

def candidateRhs (Q k : Nat) : ℚ := Numeric.rhs Q k + (k:ℚ)*975*terminalEnvelope

theorem terminalEnvelope_nonneg : 0 ≤ terminalEnvelope := by
  unfold terminalEnvelope
  positivity

theorem terminalEnvelope_eq : terminalEnvelope = AspisRowDensity.QM31.capPair :=
  capPair_eq_ceiling.symm

theorem coefficient_le : submissionCoefficient ≤ 152/1000 := by
  have hv := AspisNumeric.verifierCharge40_le_tight
  have hs := AspisNumeric.scan_le
  unfold submissionCoefficient terminalEnvelope
  rw [circleCeiling_eq]
  generalize 1/(2:ℚ)^454 = scan at hs ⊢
  norm_num at hv hs ⊢
  linarith

theorem candidate_range_core (q k : ℚ) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (ht : q+k ≤ 2^100) :
    6*(q+1111*k)^2/(256^32:ℚ) + q*AspisPerStep.RowStarts.capMax +
      k*(AspisRowStarts40.verifierCharge40 + 975*terminalEnvelope +
        1/(2:ℚ)^126 + 1/(2:ℚ)^454) ≤ (q+k)/2^100 := by
  have hb : q+1111*k ≤ 1111*(q+k) := by linarith
  have hs : (q+1111*k)^2 ≤ 1111^2*(q+k)^2 := by nlinarith
  have htt : (q+k)^2 ≤ 2^100*(q+k) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hq hk)]
  have hc : 6*(q+1111*k)^2/(256^32:ℚ) ≤
      (6*1111^2*2^100/(2:ℚ)^256)*(q+k) := by
    rw [show (256^32:ℚ) = 2^256 by norm_num]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^256)).mpr
    nlinarith
  have hqcap := mul_le_mul_of_nonneg_left AspisNumeric.capMax_le hq
  have hcoef := coefficient_le
  unfold submissionCoefficient at hcoef
  have hsub := mul_le_mul_of_nonneg_left hcoef (by positivity : (0:ℚ) ≤ k/2^100)
  have he : (k/(2:ℚ)^100)*((2:ℚ)^100 *
      (AspisRowStarts40.verifierCharge40 + 975*terminalEnvelope +
        1/(2:ℚ)^126 + 1/(2:ℚ)^454)) =
      k*(AspisRowStarts40.verifierCharge40 + 975*terminalEnvelope +
        1/(2:ℚ)^126 + 1/(2:ℚ)^454) := by ring
  rw [he] at hsub
  norm_num at hc hqcap hsub ⊢
  linarith

theorem candidate_le_work_small (Q k : Nat) (ht : Q+k ≤ 2^100) :
    candidateRhs Q k ≤ ((Q:ℚ)+(k:ℚ))/2^100 := by
  have hh : (Q:ℚ)+(k:ℚ) ≤ 2^100 := by exact_mod_cast ht
  have h := candidate_range_core Q k (Nat.cast_nonneg _) (Nat.cast_nonneg _) hh
  unfold candidateRhs Numeric.rhs BinCombinedMerkleCollision.kappa
  push_cast
  linarith

/-- The normalized candidate expression has no failing work range once
capped by one. This is arithmetic, not a bound on campaign failure. -/
theorem candidate_capped_le_work (Q k : Nat) :
    min 1 (candidateRhs Q k) ≤ ((Q:ℚ)+(k:ℚ))/2^100 := by
  by_cases ht : Q+k ≤ 2^100
  · exact (min_le_right _ _).trans (candidate_le_work_small Q k ht)
  · apply (min_le_left _ _).trans
    apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^100)).mpr
    norm_num only [one_mul]
    exact_mod_cast (by omega : 2^100 ≤ Q+k)

theorem candidate_failure_range_empty (t : Nat) :
    ¬ (t:ℚ)/(2:ℚ)^100 < min 1 (candidateRhs 0 t) := by
  have h := candidate_capped_le_work 0 t
  simp only [Nat.cast_zero, zero_add] at h
  exact not_lt.mpr h

#print axioms terminalEnvelope_eq
#print axioms coefficient_le
#print axioms candidate_range_core
#print axioms candidate_le_work_small
#print axioms candidate_capped_le_work
#print axioms candidate_failure_range_empty
end AspisCampaign.Terminal
end

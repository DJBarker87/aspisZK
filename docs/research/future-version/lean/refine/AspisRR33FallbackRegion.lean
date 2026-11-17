import AspisRR32CoreRegion
import AspisNumeric

/-! Arithmetic of fallback (c), with every unfinished error kept explicit.
These are inequalities between rational expressions, NOT an RR endpoint. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round33
open AspisR1 AspisRR.Round32

/-- The residuals are separate inputs: no value is asserted for any of them. -/
def residual (reuse wh sim erase aliasError : ℚ) : ℚ := reuse + wh + sim + erase + aliasError

def fixedTerms (Q_H Q_P c_sample : Nat) : ℚ :=
  coreTerms Q_H + 975 * AspisPerStep.RowStarts.capMax +
    ((c_sample*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax

def workBound (Q_H Q_P c_P c_sample : Nat) : Nat :=
  Q_H + c_P*Q_P + c_sample*Q_P + 1111

def fallbackBound (Q_H Q_P c_P c_sample poleCap : Nat)
    (reuse wh sim erase aliasError : ℚ) : ℚ :=
  campaignPoleFactor poleCap Q_P *
    (fixedTerms Q_H Q_P c_sample +
      BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) +
      residual reuse wh sim erase aliasError)

def remainingMargin (Q_H Q_P c_sample poleCap : Nat)
    (reuse wh sim erase aliasError : ℚ) : ℚ :=
  (((Q_H : ℚ)+1)/(2:ℚ)^100) / campaignPoleFactor poleCap Q_P -
    fixedTerms Q_H Q_P c_sample - residual reuse wh sim erase aliasError

/-- Exact all-term rational test, after subtracting ALL five residuals and
both verifier charges. It becomes a four-parameter region only after the
residual functions and sampler cost have been established. -/
theorem fallback_region_iff (Q_H Q_P c_P c_sample poleCap : Nat)
    (reuse wh sim erase aliasError : ℚ)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
    fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError ≤
        ((Q_H : ℚ)+1)/(2:ℚ)^100 ↔
      6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 ≤
        (2:ℚ)^256 * remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError := by
  have positive := campaignPoleFactor_positive poleCap Q_P range
  have collision : BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) =
      6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 / (2:ℚ)^256 := by
    unfold BinCombinedMerkleCollision.kappa
    norm_num
  have scaled : BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) ≤
      remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError ↔
      6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 ≤
        (2:ℚ)^256 * remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError := by
    rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
    simp only [mul_comm]
  rw [← scaled]
  unfold fallbackBound remainingMargin
  rw [le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ positive]
  constructor <;> intro h <;> nlinarith only [h]

theorem fallback_normalised_iff (Q_H Q_P c_P c_sample poleCap : Nat)
    (reuse wh sim erase aliasError : ℚ) :
    fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError / ((Q_H : ℚ)+1) ≤
        1/(2:ℚ)^100 ↔
      fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError ≤
        ((Q_H : ℚ)+1)/(2:ℚ)^100 := by
  rw [div_le_iff₀ (show (0:ℚ) < (Q_H:ℚ)+1 by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

/-- Optimistic baseline: no observed calls and zero residuals. Retains the
full kappa(Q_H+1111), 975 capMax, verifierCharge40 and both constants. -/
def baseline (Q_H : Nat) : ℚ :=
  coreTerms Q_H + 975 * AspisPerStep.RowStarts.capMax +
    BinCombinedMerkleCollision.kappa (Q_H+1111)

theorem baseline_fails_through_27 (Q_H : Nat) (small : Q_H ≤ 27) :
    ((Q_H : ℚ)+1)/(2:ℚ)^100 < baseline Q_H := by
  have cap := AspisNumeric.capMax_ge
  have ver := AspisNumeric.verifierCharge40_ge
  have qbound : (Q_H : ℚ) ≤ 27 := by exact_mod_cast small
  have qpos : (0:ℚ) ≤ Q_H := Nat.cast_nonneg _
  have multiplied := mul_le_mul_of_nonneg_left cap (show (0:ℚ) ≤ (Q_H:ℚ)+975 by positivity)
  have kpos : 0 ≤ BinCombinedMerkleCollision.kappa (Q_H+1111) := by
    unfold BinCombinedMerkleCollision.kappa; positivity
  have constants : (0:ℚ) < 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by positivity
  unfold baseline coreTerms
  nlinarith only [multiplied, ver, qbound, kpos, constants]

theorem baseline_passes_28 : baseline 28 ≤ (29:ℚ)/(2:ℚ)^100 := by
  have cap := AspisNumeric.capMax_le_tight
  have ver := AspisNumeric.verifierCharge40_le_tight
  have scan := AspisNumeric.scan_le
  unfold baseline coreTerms BinCombinedMerkleCollision.kappa
  norm_num at cap ver scan ⊢
  linarith

/-- This is the minimum Q_H for the zero-call, zero-residual baseline.
For other costs/errors use fallback_region_iff, not the number 28. -/
theorem baseline_minimum :
    baseline 28 ≤ (29:ℚ)/(2:ℚ)^100 ∧
      ∀ (Q_H : Nat), Q_H < 28 → ((Q_H:ℚ)+1)/(2:ℚ)^100 < baseline Q_H :=
  ⟨baseline_passes_28, fun Q_H h => baseline_fails_through_27 Q_H (by omega)⟩

theorem campaignPoleFactor_ge_one (poleCap Q_P : Nat)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
    1 ≤ campaignPoleFactor poleCap Q_P := by
  have positive : 0 < 1-deltaBar poleCap :=
    sub_pos.mpr ((deltaBar_lt_one_iff poleCap).2 range)
  have inverse := mul_inv_cancel₀ (ne_of_gt positive)
  have inversePositive := inv_pos.mpr positive
  have factor : 1 ≤ AspisRR.poleFactor (deltaBar poleCap) := by
    unfold AspisRR.poleFactor
    nlinarith [deltaBar_nonneg poleCap]
  exact one_le_pow₀ factor

/-- Every nonnegative residual and every observed-call budget only worsens
this small-Q obstruction. It applies in particular at poleCap = 1088. -/
theorem fallback_fails_through_27 (Q_H Q_P c_P c_sample poleCap : Nat)
    (reuse wh sim erase aliasError : ℚ)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount)
    (nonnegative : 0 ≤ residual reuse wh sim erase aliasError)
    (small : Q_H ≤ 27) :
    ((Q_H:ℚ)+1)/(2:ℚ)^100 <
      fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError := by
  have cap := AspisNumeric.capMax_ge
  have ver := AspisNumeric.verifierCharge40_ge
  have qbound : (Q_H:ℚ) ≤ 27 := by exact_mod_cast small
  have capNonnegative := AspisPerStep.RowStarts.capMax_nonneg
  have multiplied := mul_le_mul_of_nonneg_left cap (show (0:ℚ) ≤ (Q_H:ℚ)+975 by positivity)
  have kpos : 0 ≤ BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) := by
    unfold BinCombinedMerkleCollision.kappa; positivity
  have samplerPos : 0 ≤ ((c_sample*Q_P : Nat):ℚ) * AspisPerStep.RowStarts.capMax :=
    mul_nonneg (Nat.cast_nonneg _) capNonnegative
  have constants : (0:ℚ) < 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by positivity
  have fixedPos : 0 ≤ fixedTerms Q_H Q_P c_sample := by
    unfold fixedTerms coreTerms
    have vp : 0 ≤ AspisRowStarts40.verifierCharge40 := le_trans (by positivity) ver
    positivity
  have factor := campaignPoleFactor_ge_one poleCap Q_P range
  have envelope := mul_le_mul_of_nonneg_right factor
    (add_nonneg (add_nonneg fixedPos kpos) nonnegative)
  unfold fallbackBound
  unfold fixedTerms coreTerms at envelope ⊢
  nlinarith only [multiplied, ver, qbound, constants, kpos, samplerPos, nonnegative, envelope]

#print axioms campaignPoleFactor_ge_one
#print axioms fallback_fails_through_27
#check @fallback_fails_through_27
#print axioms fallback_region_iff
#print axioms fallback_normalised_iff
#print axioms baseline_fails_through_27
#print axioms baseline_passes_28
#print axioms baseline_minimum
#check @fallback_region_iff
end AspisRR.Round33
end

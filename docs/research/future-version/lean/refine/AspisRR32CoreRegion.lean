import AspisRR32PoleCap
import AspisRowStarts40
import BinCombinedMerkleCollision

/-! Exact ARITHMETIC domain for the known KS component. This is NOT the
RR_honest region: reuse, WH and hybrid errors must still be subtracted.
No probability/event inequality is a hypothesis or a conclusion here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round32
open AspisR1

def coreTerms (Q_H : Nat) : ℚ :=
  (Q_H : ℚ) * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40 +
    1/(2:ℚ)^126 + 1/(2:ℚ)^454

def coreBound (Q_H Q_P c poleCap : Nat) : ℚ :=
  campaignPoleFactor poleCap Q_P *
    (coreTerms Q_H + BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111))

def coreMargin (Q_H Q_P poleCap : Nat) : ℚ :=
  (((Q_H : ℚ) + 1) / (2:ℚ)^100) / campaignPoleFactor poleCap Q_P - coreTerms Q_H

theorem campaignPoleFactor_positive (poleCap Q_P : Nat)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
    0 < campaignPoleFactor poleCap Q_P := by
  unfold campaignPoleFactor AspisRR.poleFactor
  exact pow_pos (inv_pos.mpr (sub_pos.mpr ((deltaBar_lt_one_iff poleCap).2 range))) _

/-- Every known term is subtracted BEFORE assigning the collision share. -/
theorem core_region_iff (Q_H Q_P c poleCap : Nat)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
    coreBound Q_H Q_P c poleCap ≤ ((Q_H : ℚ)+1)/(2:ℚ)^100 ↔
      BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111) ≤
        coreMargin Q_H Q_P poleCap := by
  have positive := campaignPoleFactor_positive poleCap Q_P range
  unfold coreBound coreMargin
  rw [le_sub_iff_add_le, le_div_iff₀ positive]
  constructor <;> intro h <;> nlinarith only [h]

/-- Exact normalisation, including Q_H = 0. -/
theorem core_normalised_iff (Q_H Q_P c poleCap : Nat) :
    coreBound Q_H Q_P c poleCap / ((Q_H : ℚ)+1) ≤ 1/(2:ℚ)^100 ↔
      coreBound Q_H Q_P c poleCap ≤ ((Q_H : ℚ)+1)/(2:ℚ)^100 := by
  have positive : (0 : ℚ) < (Q_H : ℚ)+1 := by positivity
  rw [div_le_iff₀ positive]
  constructor <;> intro h <;> nlinarith only [h]

/-- No square-root rounding: this integer/rational inequality is the exact
four-parameter test for the KS component, not for the unfinished endpoint. -/
theorem core_collision_iff (Q_H Q_P c poleCap : Nat) :
    BinCombinedMerkleCollision.kappa (Q_H + Q_P*c + 1111) ≤
        coreMargin Q_H Q_P poleCap ↔
      6 * (((Q_H + Q_P*c + 1111 : Nat) : ℚ))^2 ≤
        (2:ℚ)^256 * coreMargin Q_H Q_P poleCap := by
  unfold BinCombinedMerkleCollision.kappa
  have eq : (256:ℚ)^32 = (2:ℚ)^256 := by norm_num
  rw [eq, div_le_iff₀ (by positivity)]
  simp only [mul_comm]

#print axioms campaignPoleFactor_positive
#print axioms core_region_iff
#print axioms core_normalised_iff
#print axioms core_collision_iff
#check @core_region_iff
end AspisRR.Round32
end

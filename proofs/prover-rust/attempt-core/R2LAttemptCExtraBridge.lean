import R2LAttemptExtraCriterion
import AspisCompleteV2GuardExtra

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 4000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The two retained towers have the same literal defining parameters.
This identification preserves all four ordered base-field coordinates. -/
def iota : QM31Exact ≃+* FieldInstance54.QM31 := RingEquiv.refl _

theorem extra_iota_limb (x : QM31Exact) (r : Fin 4) :
    AspisRefine.CompleteV2Guard.limb (iota x) r = extraExactComponent x r.val := by
  fin_cases r <;> rfl

theorem extra_iota_columns (a b : QM31Exact) (k : Fin 5) :
    (![iota a ^ 15, iota b ^ 2, iota b ^ 3, iota b ^ 18, iota b ^ 19] k) =
      iota (extraChallengePower a b k.val) := by
  fin_cases k <;> simp [extraChallengePower, map_pow]

theorem extra_span_eq_model_rank (a b : QM31Exact) :
    Module.finrank M31Exact (extraChallengeSpan a b) =
      (Matrix.of (fun (r : Fin 4) (k : Fin 5) =>
        AspisRefine.CompleteV2Guard.limb
          (![iota a ^ 15, iota b ^ 2, iota b ^ 3, iota b ^ 18, iota b ^ 19] k) r)).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  have rows : (Matrix.of (fun (r : Fin 4) (k : Fin 5) =>
      AspisRefine.CompleteV2Guard.limb
        (![iota a ^ 15, iota b ^ 2, iota b ^ 3, iota b ^ 18, iota b ^ 19] k) r)).row =
      extraChallengeRows a b := by
    funext r k
    change AspisRefine.CompleteV2Guard.limb
      (![iota a ^ 15, iota b ^ 2, iota b ^ 3, iota b ^ 18, iota b ^ 19] k) r =
        extraExactComponent (extraChallengePower a b k.val) r.val
    rw [extra_iota_columns, extra_iota_limb]
  rw [rows]
  rfl

/-- Full emitted result, including both Boolean outcomes. Canonicality and
platform width supply totality internally through the native elimination theorem. -/
theorem B_extra_result (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    prover.extra_mask_full_rank a b = ok (decide
      (AspisRefine.CompleteV2Guard.ExtraFullRank (iota (absQM31 a)) (iota (absQM31 b)))) := by
  rw [extra_mask_full_rank_criterion platform a b ca cb]
  simp only [AspisRefine.CompleteV2Guard.ExtraFullRank, ← extra_span_eq_model_rank]

/-- The lead's B_extra, in the completeness model's exact vocabulary. -/
theorem B_extra (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    prover.extra_mask_full_rank a b = ok true ↔
      AspisRefine.CompleteV2Guard.ExtraFullRank (iota (absQM31 a)) (iota (absQM31 b)) := by
  rw [B_extra_result platform a b ca cb]
  simp only [Result.ok.injEq, decide_eq_true_eq]

theorem B_extra_false (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    prover.extra_mask_full_rank a b = ok false ↔
      ¬ AspisRefine.CompleteV2Guard.ExtraFullRank (iota (absQM31 a)) (iota (absQM31 b)) := by
  rw [B_extra_result platform a b ca cb]
  simp only [Result.ok.injEq, decide_eq_false_iff_not]

#print axioms extra_iota_limb
#print axioms extra_iota_columns
#print axioms extra_span_eq_model_rank
#print axioms B_extra_result
#print axioms B_extra
#print axioms B_extra_false
end PTOP.R2L.C
end

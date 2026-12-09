import AspisRefusalGuard3CloseG36
import AspisRefusalG4dCloseG36

/-!
# G36 Final Unconditional Refusal Bounds & Non-Vacuity

Combines:
- Guard 4 (`earlySearch` / `round_guard3`) concrete point witness
  `AspisG36.Guard3.guard3_witness` (discharging `hGuard3Wit`, giving `≤ 7 / 1000`
  and `≤ 97 / 1000` for all 14 non-`G4d` guards combined), and
- Guard 5 (`G4d`) Schur-complement + Vandermonde + two-block Schwartz-Zippel bound
  `AspisG36.G4d.g4d_real_failFrac_le` (`≤ 384 / 1000`),

to prove unconditionally (retaining only the caller's `hpole` pole-count hypothesis):
1. `real_perAttempt_refusal_bound_g36`:
   `failFrac (Refused fallback badPole) ≤ 481 / 1000` (`< 1 / 2`).
2. `real_eightAttempt_refusal_bound_g36`:
   `failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback badPole (xs k)) ≤ (481 / 1000) ^ 8`.
   (Note: `481^8 / 1000^8 ≈ 0.00287 < 3 / 1000`.)
3. `exists_passing_challenge_g36`:
   `∃ x : AttemptChallenge, ¬ Refused fallback badPole x`.
-/

set_option autoImplicit false

namespace AspisG36.Final

open FieldInstance54
open AspisG33.Generic AspisG34.Generic AspisG34.Pin3 AspisG35.Final
open AspisG36.Guard3 AspisG36.G4d

attribute [local instance] Classical.propDecidable

/-- Unconditional per-attempt refusal bound (`481 / 1000 < 1 / 2`) over `AttemptChallenge`,
with no open algebraic guard hypothesis remaining (only `hpole`). -/
theorem real_perAttempt_refusal_bound_g36
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096) :
    failFrac (Refused fallback badPole) ≤ (481 : NNRat) / 1000 := by
  have h := real_perAttempt_refusal_bound_of_g4d fallback badPole hpole
    ((384 : NNRat) / 1000) (g4d_real_failFrac_le fallback)
  exact h.trans (by rw [← NNRat.coe_le_coe]; push_cast; norm_num)

/-- Unconditional eight-attempt uniform-product refusal bound `≤ (481 / 1000) ^ 8` (`< 3 / 1000`).
Transport from the random oracle to the uniform product law is a separate out-of-scope lane. -/
theorem real_eightAttempt_refusal_bound_g36
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096) :
    failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback badPole (xs k)) ≤
      ((481 : NNRat) / 1000) ^ 8 := by
  have h := real_eightAttempt_refusal_bound_g35 fallback badPole hpole
    guard3A0 (guard3_witness fallback) ((384 : NNRat) / 1000) (g4d_real_failFrac_le fallback)
  exact h.trans (by rw [← NNRat.coe_le_coe]; push_cast; norm_num)

/-- Unconditional algebraic non-vacuity: given `hpole`, some real `AttemptChallenge` passes every
algebraic guard in `Refused`. -/
theorem exists_passing_challenge_g36
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096) :
    ∃ x : AttemptChallenge, ¬ Refused fallback badPole x :=
  exists_passing_challenge_of_failFrac_lt_one fallback badPole
    (lt_of_le_of_lt (real_perAttempt_refusal_bound_g36 fallback badPole hpole)
      (by rw [← NNRat.coe_lt_coe]; push_cast; norm_num))

end AspisG36.Final

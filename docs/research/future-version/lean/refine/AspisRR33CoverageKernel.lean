import AspisRR32ReuseSchedule
import AspisRRRootCoverage

/-! History-dependent Q22 coverage kernels. A chronological source attachment
and the missing-label preimage event remain separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round33
open AspisRR.RootCoverage

/-- Exact coverage probability for one fresh uniform Q22 subset. -/
def coverage88 : ℚ := (Nat.choose 88 22 : ℚ) / Nat.choose 262144 22

theorem coverage88_nonneg : 0 ≤ coverage88 := by unfold coverage88; positivity

/-- A root/tree may be selected from arbitrary prior history. The root's
HISTORICAL union, not just the latest call, must have at most 88 positions. -/
theorem conditional_coverage88 {History Root : Type} [Fintype History]
    (weight : History → ℚ) (nonnegative : ∀ h, 0 ≤ weight h)
    (normalized : ∑ h, weight h = 1)
    (chosen : History → Root) (opened : History → Root → Finset (Fin 262144))
    (cap : ∀ h, (opened h (chosen h)).card ≤ 88) :
    (∑ h, weight h *
      ((covered 22 (opened h (chosen h))).card : ℚ) /
        (choices (Pos := Fin 262144) 22).card) ≤ coverage88 := by
  have pointwise (h : History) :
      ((covered 22 (opened h (chosen h))).card : ℚ) /
        (choices (Pos := Fin 262144) 22).card ≤ coverage88 := by
    rw [reused_root_coverage]
    unfold coverage88
    simp only [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_choose 22 (cap h)
  calc
    _ = ∑ h, weight h *
        (((covered 22 (opened h (chosen h))).card : ℚ) /
          (choices (Pos := Fin 262144) 22).card) := by
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ ∑ h, weight h * coverage88 := Finset.sum_le_sum
      (fun h _ => mul_le_mul_of_nonneg_left (pointwise h) (nonnegative h))
    _ = coverage88 := by rw [← Finset.sum_mul, normalized, one_mul]

/-- Composition of the computed conditional kernels across digest-tested
candidates plus the possibly unqueried final submission. No independence
between histories is required. This is coverage only, not accepted reuse. -/
theorem coverage_campaign {Candidate History Root : Type} [Fintype History]
    (candidates : Finset Candidate) (Q_H : Nat) (count : candidates.card ≤ Q_H+1)
    (weight : Candidate → History → ℚ)
    (nonnegative : ∀ i h, 0 ≤ weight i h)
    (normalized : ∀ i, ∑ h, weight i h = 1)
    (chosen : Candidate → History → Root)
    (opened : Candidate → History → Root → Finset (Fin 262144))
    (cap : ∀ i h, (opened i h (chosen i h)).card ≤ 88) :
    (∑ i ∈ candidates, ∑ h, weight i h *
      ((covered 22 (opened i h (chosen i h))).card : ℚ) /
        (choices (Pos := Fin 262144) 22).card) ≤ ((Q_H:ℚ)+1)*coverage88 := by
  calc
    _ ≤ ∑ _i ∈ candidates, coverage88 := Finset.sum_le_sum (fun i _ =>
      conditional_coverage88 (weight i) (nonnegative i) (normalized i) (chosen i) (opened i) (cap i))
    _ = (candidates.card:ℚ)*coverage88 := by simp
    _ ≤ ((Q_H:ℚ)+1)*coverage88 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast count) coverage88_nonneg

#print axioms coverage88_nonneg
#print axioms conditional_coverage88
#print axioms coverage_campaign
#check @conditional_coverage88
#check @coverage_campaign
end AspisRR.Round33
end

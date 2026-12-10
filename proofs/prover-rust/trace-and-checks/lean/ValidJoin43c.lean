import CompilerRowPole35c

noncomputable section
namespace I3
open Classical
variable {F : Type} [Field F]

/-- The model uses zero for a zero-weight term, including at a pole. -/
def helperTerm43 (chi value weight : F) : F :=
  if weight = 0 then 0 else (chi - value)⁻¹ * weight

theorem helperTerm_mul43 (chi value weight : F)
    (clear : weight ≠ 0 → chi ≠ value) :
    (chi - value) * helperTerm43 chi value weight = weight := by
  by_cases hw : weight = 0
  · simp [helperTerm43, hw]
  · have hd : chi - value ≠ 0 := sub_ne_zero.mpr (clear hw)
    simp [helperTerm43, hw, hd]

/-- Algebraic form that also allows zero denominators with zero weight. -/
theorem copy_factors_zero43 (d0 d1 d2 d3 w0 w1 w2 w3 t0 t1 t2 t3 : F)
    (h0 : d0 * t0 = w0) (h1 : d1 * t1 = w1)
    (h2 : d2 * t2 = w2) (h3 : d3 * t3 = w3) :
    d0 * d1 * ((t0 + t1 - t2 - t3) * (d2 * d3) + (w2 * d3 + w3 * d2)) -
      (d2 * d3) * (w0 * d1 + w1 * d0) = 0 := by
  rw [← h0, ← h1, ← h2, ← h3]
  ring

/-- The copy residual vanishes for every challenge satisfying the actual
weight-sensitive clear condition, including zero-weight poles. -/
theorem residual_zero_clear43 (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F)
    (h0 : pw0 ≠ 0 → chi ≠ pv0) (h1 : pw1 ≠ 0 → chi ≠ pv1)
    (h2 : cw0 ≠ 0 → chi ≠ cv0) (h3 : cw1 ≠ 0 → chi ≠ cv1) :
    I3Pole35.residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
      (helperTerm43 chi pv0 pw0 + helperTerm43 chi pv1 pw1 -
       helperTerm43 chi cv0 cw0 - helperTerm43 chi cv1 cw1) = 0 := by
  unfold I3Pole35.residual
  dsimp only
  rw [copy_factors_zero43 (chi-pv0) (chi-pv1) (chi-cv0) (chi-cv1)
    pw0 pw1 cw0 cw1 _ _ _ _
    (helperTerm_mul43 chi pv0 pw0 h0) (helperTerm_mul43 chi pv1 pw1 h1)
    (helperTerm_mul43 chi cv0 cw0 h2) (helperTerm_mul43 chi cv1 cw1 h3), mul_zero]

/-- The muted copy residual vanishes unconditionally at the total helper row,
with no pole-avoidance hypothesis. -/
theorem residual_zero_total43 (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F) :
    I3Pole35.residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
      (helperTerm43 chi pv0 pw0 + helperTerm43 chi pv1 pw1 -
       helperTerm43 chi cv0 cw0 - helperTerm43 chi cv1 cw1) = 0 := by
  by_cases h0 : chi = pv0
  · exact I3Pole35.residual_zero_at_pole _ _ _ _ _ _ _ _ _ _ (Or.inl h0)
  · by_cases h1 : chi = pv1
    · exact I3Pole35.residual_zero_at_pole _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl h1))
    · by_cases h2 : chi = cv0
      · exact I3Pole35.residual_zero_at_pole _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl h2)))
      · by_cases h3 : chi = cv1
        · exact I3Pole35.residual_zero_at_pole _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr h3)))
        · exact residual_zero_clear43 chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
            (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => h3)

#print axioms helperTerm_mul43
#print axioms copy_factors_zero43
#print axioms residual_zero_clear43
#print axioms residual_zero_total43
end I3

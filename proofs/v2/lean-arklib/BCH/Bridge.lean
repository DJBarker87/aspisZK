import Sound.Query
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveBridge

open Polynomial Finset
open ReedSolomon ReedSolomon.HiddenDerivative ProximityGap
open scoped Classical

noncomputable section
namespace V2.Sound

private lemma degree_lt_succ_iff_natDegree_le {K : Type} [Field K] {f : K[X]} {d : ℕ} :
    f.degree < (d + 1 : ℕ) ↔ f.natDegree ≤ d := by
  by_cases hf : f = 0
  · subst hf
    simp
  · rw [Polynomial.degree_eq_natDegree hf]
    exact_mod_cast Nat.lt_succ_iff

private lemma johnson_spec {n d T : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - 2)
    (hquad : 121 * d * n ≤ 100 * T ^ 2) :
    let eta : ℝ := (1 / 10 : ℝ) * √(johnsonRhoMinus n d)
    0 < eta ∧
    johnsonAgreement n d eta * n ≤ T ∧
    (8 / 3 : ℝ) * n * johnsonT n d eta ^ 3 / johnsonRhoMinus n d =
      (1331 / 3 : ℝ) * (n : ℝ) ^ 2 / d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrho_pos : 0 < johnsonRhoMinus n d := by
    unfold johnsonRhoMinus
    exact div_pos hd_pos hn_pos
  have hsqrt_pos : 0 < √(johnsonRhoMinus n d) := Real.sqrt_pos.mpr hrho_pos
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · have hagree_eq :
        johnsonAgreement n d ((1 / 10 : ℝ) * √(johnsonRhoMinus n d)) * n =
          (11 / 10 : ℝ) * √(johnsonRhoMinus n d) * n := by
      unfold johnsonAgreement
      ring
    rw [hagree_eq]
    have hnonneg : 0 ≤ (11 / 10 : ℝ) * √(johnsonRhoMinus n d) * n := by positivity
    have hsq : ((11 / 10 : ℝ) * √(johnsonRhoMinus n d) * n) ^ 2 ≤ (T : ℝ) ^ 2 := by
      have hsq_eq :
          ((11 / 10 : ℝ) * √(johnsonRhoMinus n d) * n) ^ 2 =
            (121 / 100 : ℝ) * (d : ℝ) * n := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hrho_pos.le]
        unfold johnsonRhoMinus
        field_simp [hn_pos.ne']
        ring
      rw [hsq_eq]
      have hquadR : (121 : ℝ) * d * n ≤ 100 * (T : ℝ) ^ 2 := by exact_mod_cast hquad
      linarith
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg T)
  · have hdiv : √(johnsonRhoMinus n d) / (2 * ((1 / 10 : ℝ) * √(johnsonRhoMinus n d))) = 5 := by
      field_simp [hsqrt_pos.ne']
      norm_num
    have hM : johnsonM n d ((1 / 10 : ℝ) * √(johnsonRhoMinus n d)) = 5 := by
      unfold johnsonM
      rw [hdiv]
      norm_num
    have hT : johnsonT n d ((1 / 10 : ℝ) * √(johnsonRhoMinus n d)) = 11 / 2 := by
      unfold johnsonT
      rw [hM]
      norm_num
    rw [hT]
    unfold johnsonRhoMinus
    field_simp [hd_pos.ne', hn_pos.ne']
    ring

private lemma row_params {n d T D cap : ℕ} (row : Row n d T D cap) :
    1 ≤ d ∧ d ≤ n - 2 ∧ 121 * d * n ≤ 100 * T ^ 2 ∧
      (D : ℝ) * ((1331 / 3 : ℝ) * (n : ℝ) ^ 2 / d) ≤ cap := by
  cases row
  · refine ⟨by decide, by decide, by decide, ?_⟩
    unfold k0
    norm_num
  · refine ⟨by decide, by decide, by decide, ?_⟩
    unfold k1
    norm_num
  · refine ⟨by decide, by decide, by decide, ?_⟩
    unfold k2
    norm_num

/-- Complete proof of `V2.Sound.BCH25_Theorem_4_6 K` for every finite field `K`,
discharging the BCH+25 Theorem 4.6 hypothesis from ArkLib's Johnson curve exact
power agreement theorem (`exists_johnson_curve_exactPowerAgreement_of_fintype`
and `johnsonSuccExceptionCount_lt_closed`). -/
theorem bch25_theorem_4_6_proved (K : Type) [Field K] [Fintype K] :
    BCH25_Theorem_4_6 K := by
  intro I _ n d T D cap row _order hcard x hx u
  obtain ⟨hd, hdn, hquad, hcap⟩ := row_params row
  let eta : ℝ := (1 / 10 : ℝ) * √(johnsonRhoMinus n d)
  obtain ⟨heta, hthresh, hclosed_eq⟩ := johnson_spec hd hdn hquad
  have hthreshI : johnsonAgreement (Fintype.card I) d eta * Fintype.card I ≤ T := by
    rwa [hcard]
  have hdnI : d ≤ Fintype.card I - 2 := by omega
  obtain ⟨ex, hex_card, hex_good⟩ :=
    exists_johnson_curve_exactPowerAgreement_of_fintype ⟨x, hx⟩ u hd hdnI heta hthreshI
  have hclosed_lt := johnsonSuccExceptionCount_lt_closed hd hdn heta hthresh
  have hcard_real : (ex.card : ℝ) ≤ cap := by
    rw [hcard] at hex_card
    calc
      (ex.card : ℝ) ≤ D * johnsonSuccExceptionCount n d T eta := hex_card
      _ ≤ D * ((8 / 3 : ℝ) * n * johnsonT n d eta ^ 3 / johnsonRhoMinus n d) :=
        mul_le_mul_of_nonneg_left hclosed_lt.le (Nat.cast_nonneg D)
      _ = D * ((1331 / 3 : ℝ) * (n : ℝ) ^ 2 / d) := by rw [hclosed_eq]
      _ ≤ cap := hcap
  have hex_nat : ex.card ≤ cap := by exact_mod_cast hcard_real
  refine (Finset.card_le_card ?_).trans hex_nat
  intro z hz
  by_contra hnot
  have hbad : ¬ lifts x d T u z := (Finset.mem_filter.mp hz).2
  apply hbad
  intro A hA ⟨P, hPdeg, hPeval⟩
  have hP' : P.degree < (d + 1 : ℕ) := degree_lt_succ_iff_natDegree_le.mpr hPdeg
  have hsub : A ⊆ polynomialAgreementSet ⟨x, hx⟩ (powerBatchedWord u z) P := by
    intro i hi
    rw [mem_polynomialAgreementSet]
    exact hPeval i hi
  have hagree : T ≤ (polynomialAgreementSet ⟨x, hx⟩ (powerBatchedWord u z) P).card :=
    hA.trans (Finset.card_le_card hsub)
  have hexact := hex_good z hnot P hP' hagree
  obtain ⟨Q, hQdeg, _, hset⟩ := (hasExactPowerAgreement_id_iff _ _ _ _ _).mp hexact
  intro j
  refine ⟨Q j, degree_lt_succ_iff_natDegree_le.mp (hQdeg j), fun i hi => ?_⟩
  have hi' : i ∈ commonCurveAgreementSet ⟨x, hx⟩ u Q := hset ▸ hsub hi
  exact (mem_commonCurveAgreementSet _ _ _ _).mp hi' j

#print axioms bch25_theorem_4_6_proved

end V2.Sound

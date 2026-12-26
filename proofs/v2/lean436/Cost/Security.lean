import Cost.Extractor
import Sound.Campaign

/-!
# Concrete security-bound impact of proved extraction cost

Wires the exact proved extractor cost bound from `Cost.Extractor`
(`513 * q + 94,471,424,239` elementary operations per extraction) into the
reduction-budget security bound of `PROOF128.md` (`proof128.py`).

All arithmetic bounds are proved over exact `ℚ` in Lean with zero `sorry`,
zero `native_decide`, and standard axioms only.
-/

namespace V2.Cost.Security

open V2.Sound V2.Cost

/-- Base-field prime `p = 2^31 - 1` as a rational. -/
def pM : ℚ := (2 ^ 31 - 1 : ℕ)

theorem pM_pos : 0 < pM := by unfold pM; norm_num

/-- Proved per-log-entry indexing cost (`indexEntryCost.total = 513`). -/
def C_log : ℕ := indexEntryCost.total

/-- Proved per-acceptance extraction cost (`perAcceptanceCost.total = 94,471,424,239`). -/
def C_acc : ℕ := perAcceptanceCost.total

theorem C_log_eq : C_log = 513 := indexEntryCost_exact.2
theorem C_acc_eq : C_acc = 94471424239 := perAcceptanceCost_exact.2.2

/-- Total SHA-256 oracle calls in a campaign with `Q` prover reads, `A` auxiliary reads,
and `k` verified submissions (`1369` verifier calls per submission, `proof128.py:126`). -/
def totalOracleCalls (Q A k : ℕ) : ℕ := Q + A + 1369 * k

/-- Total proved extractor work when `k` accepted submissions are extracted from
a log of at most `totalOracleCalls Q A k` entries:
`513` steps per oracle entry plus `94,471,424,239` steps per extracted submission. -/
def extractorWork (Q A k : ℕ) : ℕ :=
  C_log * totalOracleCalls Q A k + C_acc * k

/-- Full reduction work `t` combining adversary work `U` with proved `extractorWork`. -/
def reductionWork (Q A k U : ℕ) : ℕ :=
  U + extractorWork Q A k

/-- `PROOF128.md` (`proof128.py:309`) adversary work model: `U = 3840 * S`. -/
def baselineAdversaryWork (Q A k : ℕ) : ℕ :=
  3840 * totalOracleCalls Q A k

/-- Poseidon2-24 collision and zero-output term (`proof128.py:313`):
`(9 * C(t, 2) + 7 * t) * p^14 / (p^24 - t)`. -/
def poseidonCR (t : ℕ) : ℚ :=
  (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - (t : ℚ)))

/-- Poseidon2-24 owner-preimage term (`proof128.py:289`):
`h * t * (1 / (p^10 - t) + 1 / (p^14 - t) + p^14 / (p^24 - t))`. -/
def poseidonPre (t h : ℕ) : ℚ :=
  (h : ℚ) * (t : ℚ) * (1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
    pM ^ 14 / (pM ^ 24 - (t : ℚ)))

/-- Combined Poseidon2-24 fixed-permutation semantic term `P(t, h)` (`PROOF128.md`). -/
def poseidonBound (t h : ℕ) : ℚ := poseidonCR t + poseidonPre t h

/-- Full combined campaign soundness bound (`Sound.Campaign` + `poseidonBound`):
`Q * readLimit + k * submitLimit + J (Q + A + 1369 * k) + P(reductionWork Q A k U, h)`. -/
def combinedBound (Q A k h U : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit +
    J (totalOracleCalls Q A k) + poseidonBound (reductionWork Q A k U) h

/-! ### Clean rational upper bounds avoiding large exact-integer expansions -/

private theorem pM_pow10_lower : (99 / 100 : ℚ) * (2 : ℚ) ^ 310 ≤ pM ^ 10 := by
  have h2 : pM = (2 : ℚ) ^ 31 * (1 - 1 / (2 : ℚ) ^ 31) := by unfold pM; norm_num
  rw [h2, mul_pow, ← pow_mul, mul_comm ((2 : ℚ) ^ (31 * 10))]
  have h3 : (99 / 100 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 31) ^ 10 := by
    have hber := one_add_mul_le_pow (a := -(1 / (2 : ℚ) ^ 31)) (by norm_num) 10
    linarith [hber, (by norm_num : (99 / 100 : ℚ) ≤ 1 + 10 * -(1 / (2 : ℚ) ^ 31))]
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 310)

private theorem pM_pow10_le_pow14 : pM ^ 10 ≤ pM ^ 14 :=
  pow_le_pow_right₀ (by unfold pM; norm_num) (by decide)

private theorem pM_pow24_eq : pM ^ 24 = pM ^ 14 * pM ^ 10 := by
  rw [← pow_add]

theorem poseidonBound_le_simple (t h : ℕ) (ht : (t : ℚ) ≤ (2 : ℚ) ^ 300) :
    poseidonBound t h ≤
      (5 * (t : ℚ) ^ 2 + (7 + 3 * (h : ℚ)) * (t : ℚ)) / ((98 / 100 : ℚ) * (2 : ℚ) ^ 310) := by
  have h10 : (99 / 100 : ℚ) * (2 : ℚ) ^ 310 ≤ pM ^ 10 := pM_pow10_lower
  have ht' : (t : ℚ) ≤ (1 / 100 : ℚ) * (2 : ℚ) ^ 310 := by
    refine ht.trans ?_
    rw [show (310 : ℕ) = 10 + 300 by decide, pow_add, ← mul_assoc]
    have h1 : (1 : ℚ) ≤ (1 / 100 : ℚ) * (2 : ℚ) ^ 10 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 300)
    rwa [one_mul] at h2
  have hB_pos : (0 : ℚ) < (2 : ℚ) ^ 310 := pow_pos (by norm_num) 310
  generalize (2 : ℚ) ^ 310 = B at h10 ht' hB_pos ⊢
  have hden10 : (98 / 100 : ℚ) * B ≤ pM ^ 10 - (t : ℚ) := by linarith
  have hpos_den : (0 : ℚ) < (98 / 100 : ℚ) * B := by linarith
  have hden14 : (98 / 100 : ℚ) * B ≤ pM ^ 14 - (t : ℚ) := by
    linarith [hden10, pM_pow10_le_pow14]
  have hdiv_atom : pM ^ 14 / (pM ^ 24 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) := by
    have hp14 : (0 : ℚ) < pM ^ 14 := pow_pos pM_pos 14
    have hp24 : (0 : ℚ) < pM ^ 24 - (t : ℚ) := by
      have : pM ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by unfold pM; norm_num) (by decide)
      linarith
    rw [div_le_div_iff₀ hp24 hpos_den, one_mul]
    have hmul : pM ^ 14 * ((98 / 100 : ℚ) * B) ≤ pM ^ 14 * (pM ^ 10 - (t : ℚ)) :=
      mul_le_mul_of_nonneg_left hden10 hp14.le
    have hp14_ge1 : (1 : ℚ) ≤ pM ^ 14 := one_le_pow₀ (by unfold pM; norm_num)
    have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have hsub : pM ^ 14 * (pM ^ 10 - (t : ℚ)) ≤ pM ^ 24 - (t : ℚ) := by
      rw [pM_pow24_eq, mul_sub]
      have hmt : (t : ℚ) ≤ pM ^ 14 * (t : ℚ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp14_ge1 ht_nonneg
      linarith
    exact hmul.trans hsub
  have hdiv10 : 1 / (pM ^ 10 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) :=
    one_div_le_one_div_of_le hpos_den hden10
  have hdiv14 : 1 / (pM ^ 14 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) :=
    one_div_le_one_div_of_le hpos_den hden14
  have hchoose : (t.choose 2 : ℚ) ≤ (t : ℚ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (t * (t - 1) / 2) ≤ t * t := by
      have h1 := Nat.mul_div_le (t * (t - 1)) 2
      have h2 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      omega
    have hq : (2 : ℚ) * ((t * (t - 1) / 2 : ℕ) : ℚ) ≤ (t : ℚ) * (t : ℚ) := by exact_mod_cast hnat
    linarith [sq (t : ℚ)]
  have hcr : poseidonCR t ≤ (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by
    unfold poseidonCR
    have hcoef : 9 * (t.choose 2 : ℚ) + 7 * (t : ℚ) ≤ 5 * (t : ℚ) ^ 2 + 7 * (t : ℚ) := by
      nlinarith [sq_nonneg (t : ℚ)]
    have hcoef_nn : (0 : ℚ) ≤ 9 * (t.choose 2 : ℚ) + 7 * (t : ℚ) := by positivity
    calc (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - (t : ℚ)))
        ≤ (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (1 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_left hdiv_atom hcoef_nn
      _ ≤ (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) * (1 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  have hpre : poseidonPre t h ≤ (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by
    unfold poseidonPre
    have hsum : 1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
        pM ^ 14 / (pM ^ 24 - (t : ℚ)) ≤ 3 / ((98 / 100 : ℚ) * B) := by
      have h3 : 1 / ((98 / 100 : ℚ) * B) + 1 / ((98 / 100 : ℚ) * B) +
          1 / ((98 / 100 : ℚ) * B) = 3 / ((98 / 100 : ℚ) * B) := by ring
      linarith
    have hht : (0 : ℚ) ≤ (h : ℚ) * (t : ℚ) := by positivity
    calc (h : ℚ) * (t : ℚ) * (1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
          pM ^ 14 / (pM ^ 24 - (t : ℚ)))
        ≤ (h : ℚ) * (t : ℚ) * (3 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_left hsum hht
      _ = (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  unfold poseidonBound
  have hadd : (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) +
      (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) =
      (5 * (t : ℚ) ^ 2 + (7 + 3 * (h : ℚ)) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  linarith

/-- Scaled helper: if `t ≤ c * 2^e` with `e + 27 ≤ 300`, `10 * c ≤ 2^e`,
and `5 * c^2 + 1 < (98 / 100) * 2^r` where `2 * e + b + r = 310`,
then `poseidonBound t 1 < 1 / 2^b`. -/
theorem poseidonBound_lt_scaled (t c : ℚ) (e b r : ℕ)
    (_ht_nat : ∃ n : ℕ, t = (n : ℚ))
    (hle : t ≤ c * (2 : ℚ) ^ e)
    (_hc : 0 ≤ c)
    (h10 : 10 * c ≤ (2 : ℚ) ^ e)
    (hdom : c * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 300)
    (hcoeff : 5 * c ^ 2 + 1 < (98 / 100 : ℚ) * (2 : ℚ) ^ r)
    (hexp : 2 * e + b + r = 310) :
    ∀ (n : ℕ), (n : ℚ) = t → poseidonBound n 1 < 1 / (2 : ℚ) ^ b := by
  intro n hn
  have hle' : (n : ℚ) ≤ c * (2 : ℚ) ^ e := hn ▸ hle
  have h1 := poseidonBound_le_simple n 1 (hle'.trans hdom)
  refine lt_of_le_of_lt h1 ?_
  have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hsq : (n : ℚ) ^ 2 ≤ c ^ 2 * ((2 : ℚ) ^ e) ^ 2 := by
    have := pow_le_pow_left₀ hn_nn hle' 2
    rwa [mul_pow] at this
  have hlin : (7 + 3 * (1 : ℚ)) * (n : ℚ) ≤ ((2 : ℚ) ^ e) ^ 2 := by
    have h2e : (0 : ℚ) ≤ (2 : ℚ) ^ e := by positivity
    have : 10 * (n : ℚ) ≤ (10 * c) * (2 : ℚ) ^ e := by nlinarith
    have : (10 * c) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ e * (2 : ℚ) ^ e :=
      mul_le_mul_of_nonneg_right h10 h2e
    linarith [sq ((2 : ℚ) ^ e)]
  have hnum : 5 * (n : ℚ) ^ 2 + (7 + 3 * (1 : ℚ)) * (n : ℚ) ≤
      (5 * c ^ 2 + 1) * ((2 : ℚ) ^ e) ^ 2 := by linarith
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ r * ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow]
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by positivity
  nlinarith

theorem J_le_simple (s : ℕ) :
    J s ≤ (3 / 2 * (s : ℚ) ^ 2 + (s : ℚ)) / (2 : ℚ) ^ 256 := by
  unfold J
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hchoose : (s.choose 2 : ℚ) ≤ (s : ℚ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (s * (s - 1) / 2) ≤ s * s := by
      have h1 := Nat.mul_div_le (s * (s - 1)) 2
      have h2 : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
      omega
    have hq : (2 : ℚ) * ((s * (s - 1) / 2 : ℕ) : ℚ) ≤ (s : ℚ) * (s : ℚ) := by exact_mod_cast hnat
    linarith [sq (s : ℚ)]
  linarith [sq (s : ℚ)]

theorem J_lt_scaled (s : ℕ) (c : ℚ) (e b r : ℕ)
    (hle : (s : ℚ) ≤ c * (2 : ℚ) ^ e) (_hc : 0 ≤ c)
    (h1 : c ≤ (2 : ℚ) ^ e)
    (hcoeff : 3 / 2 * c ^ 2 + 1 < (2 : ℚ) ^ r)
    (hexp : 2 * e + b + r = 256) :
    J s < 1 / (2 : ℚ) ^ b := by
  refine lt_of_le_of_lt (J_le_simple s) ?_
  have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hsq : (s : ℚ) ^ 2 ≤ c ^ 2 * ((2 : ℚ) ^ e) ^ 2 := by
    have := pow_le_pow_left₀ hs_nn hle 2; rwa [mul_pow] at this
  have hlin : (s : ℚ) ≤ ((2 : ℚ) ^ e) ^ 2 := by
    have h2e : (0 : ℚ) ≤ (2 : ℚ) ^ e := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2e
    linarith [sq ((2 : ℚ) ^ e)]
  have hnum : 3 / 2 * (s : ℚ) ^ 2 + (s : ℚ) ≤ (3 / 2 * c ^ 2 + 1) * ((2 : ℚ) ^ e) ^ 2 := by
    linarith
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ r * ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [hpow]
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by positivity
  nlinarith

/-! ### Headline concrete security theorems with proved extraction cost -/

theorem fresh_reductionWork_exact :
    reductionWork 0 0 1 (baselineAdversaryWork 0 0 1) = 94477383496 := by
  unfold reductionWork extractorWork baselineAdversaryWork totalOracleCalls
  rw [C_log_eq, C_acc_eq]

/-- Fresh single submission (`Q = 0, A = 0, k = 1, h = 1`):
`t = 94,477,383,496 < 2^37`, `P(t, 1) < 1 / 2^234`, and
`combinedBound < (701 / 1000) * 2^-133 < 2^-133.5`, preserving `PROOF128.md`'s
concrete 133.546-bit security claim. -/
theorem fresh_submission_133_bits :
    let t := reductionWork 0 0 1 (baselineAdversaryWork 0 0 1)
    t < 2 ^ 37 ∧
    poseidonBound t 1 < 1 / (2 : ℚ) ^ 234 ∧
    combinedBound 0 0 1 1 (baselineAdversaryWork 0 0 1) < (701 / 1000 : ℚ) * unit133 ∧
    combinedBound 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have ht_eq : reductionWork 0 0 1 (baselineAdversaryWork 0 0 1) = 94477383496 :=
    fresh_reductionWork_exact
  have ht_lt : reductionWork 0 0 1 (baselineAdversaryWork 0 0 1) < 2 ^ 37 := by
    rw [ht_eq]; decide
  have hp : poseidonBound (reductionWork 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 234 := by
    rw [ht_eq]
    have hdom : (94477383496 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (94477383496 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 94477383496 1 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (94477383496 : ℚ) ^ 2 + (7 + 3 * 1) * 94477383496) <
        (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
    rw [one_mul, hpow]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]
  have hJ : J (totalOracleCalls 0 0 1) < 1 / (2 : ℚ) ^ 233 := by
    have h1 := J_le_simple 1369
    change J 1369 < _
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ 23 * (2 : ℚ) ^ 233 := by rw [← pow_add]
    rw [hpow]
    have hsmall : (3 / 2 * (1369 : ℚ) ^ 2 + 1369) < (2 : ℚ) ^ 23 := by norm_num
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 233 by positivity]
  have hp233 : poseidonBound (reductionWork 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 233 := by
    refine hp.trans ?_
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))
  have hcomb : combinedBound 0 0 1 1 (baselineAdversaryWork 0 0 1) <
      (701 / 1000 : ℚ) * unit133 := by
    unfold combinedBound submitLimit
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    have hgap : (2 : ℚ) / (2 : ℚ) ^ 233 < (1 / 1000 : ℚ) * unit133 := by
      unfold unit133
      rw [div_lt_iff₀ (by positivity)]
      have hpow : (2 : ℚ) ^ 233 = (2 : ℚ) ^ 100 * (2 : ℚ) ^ 133 := by rw [← pow_add]
      rw [hpow]
      have : (2 : ℚ) < (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by norm_num
      have hmul : (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) * ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 133) =
          (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by field_simp
      linarith
    linarith
  refine ⟨ht_lt, hp, hcomb, hcomb.trans ?_⟩
  unfold unit133
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 133 := by positivity
  linarith

/-- Uniform adaptive bound for `Q = 2^e` (`e ∈ {64, 80, 96}`), `k = 1`, `h = 1`:
`P(t, 1) < 1 / 2^(283 - 2*e)` and `combinedBound < (66 / 100) / 2^(133 - e)`. -/
theorem adaptive_power_bound (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    let Q := 2 ^ e
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWork Q 0 1 U) 1 < 1 / (2 : ℚ) ^ (283 - 2 * e) ∧
    combinedBound Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  dsimp only
  set Q := 2 ^ e
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have h2e_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) he_hi
  have hS : (totalOracleCalls Q 0 1 : ℚ) ≤ (2 : ℚ) * (2 : ℚ) ^ e := by
    unfold totalOracleCalls
    push_cast [Q]
    have : (1369 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have ht : (reductionWork Q 0 1 (baselineAdversaryWork Q 0 1) : ℚ) ≤ 4354 * (2 : ℚ) ^ e := by
    unfold reductionWork extractorWork baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    push_cast [Q]
    have hconst : (4353 * 1369 + 94471424239 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hp : poseidonBound (reductionWork Q 0 1 (baselineAdversaryWork Q 0 1)) 1 <
      1 / (2 : ℚ) ^ (283 - 2 * e) :=
    poseidonBound_lt_scaled _ 4354 e (283 - 2 * e) 27 ⟨_, rfl⟩ ht (by norm_num)
      (by linarith [(by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 64)])
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
          mul_le_mul h1 h2e_le (by positivity) (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by omega) _ rfl
  have hJ : J (totalOracleCalls Q 0 1) < 1 / (2 : ℚ) ^ (253 - 2 * e) :=
    J_lt_scaled _ 2 e (253 - 2 * e) 3 hS (by norm_num)
      (by linarith [(by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 64)]) (by norm_num) (by omega)
  have hQterm : (Q : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    unfold readLimit unit133
    push_cast [Q]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  have hsmall_sub : submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    unfold submitLimit unit133
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hdiv : (7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e))) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ e) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (7 / 10 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 64 := by norm_num
    nlinarith
  have hsmall_J : 1 / (2 : ℚ) ^ (253 - 2 * e) < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (253 - 2 * e) = (2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hge : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ (120 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (120 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 24 := by norm_num
    nlinarith
  have hsmall_P : 1 / (2 : ℚ) ^ (283 - 2 * e) < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (283 - 2 * e) = (2 : ℚ) ^ (150 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hge : (2 : ℚ) ^ 54 ≤ (2 : ℚ) ^ (150 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (150 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (150 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 54 := by norm_num
    nlinarith
  refine ⟨hp, ?_⟩
  unfold combinedBound
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ (133 - e) := by positivity
  linarith

theorem adaptive_Q64_bound :
    let Q := 2 ^ 64
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWork Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 155 ∧
    combinedBound Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) :=
  adaptive_power_bound 64 (by decide) (by decide)

theorem adaptive_Q80_bound :
    let Q := 2 ^ 80
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWork Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 123 ∧
    combinedBound Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 53) :=
  adaptive_power_bound 80 (by decide) (by decide)

theorem adaptive_Q96_bound :
    let Q := 2 ^ 96
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWork Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBound Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_power_bound 96 (by decide) (by decide)

/-- Adaptive budget `Q = 2^120, k = 1, h = 1`:
`P(t, 1) < 1 / 2^43`, `combinedBound < 1 / 2^13` (> 13 bits; exact `13.258403` bits). -/
theorem adaptive_Q120_bound :
    let Q := 2 ^ 120
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWork Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 43 ∧
    combinedBound Q 0 1 1 U < 1 / (2 : ℚ) ^ 13 := by
  dsimp only
  have hcast120 : ((2 ^ 120 : ℕ) : ℚ) = (2 : ℚ) ^ 120 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hS : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (1001 / 1000 : ℚ) * (2 : ℚ) ^ 120 := by
    unfold totalOracleCalls
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hcast120, Nat.cast_zero, Nat.cast_one]
    have h1 : (1369 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
    linarith
  have ht : (reductionWork (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1) : ℚ) ≤
      4354 * (2 : ℚ) ^ 120 := by
    unfold reductionWork extractorWork baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, hcast120, Nat.cast_ofNat]
    have h1 : (4353 * 1369 + 94471424239 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp : poseidonBound (reductionWork (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1)) 1 <
      1 / (2 : ℚ) ^ 43 :=
    poseidonBound_lt_scaled _ 4354 120 43 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 120 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (totalOracleCalls (2 ^ 120) 0 1) < (2 / 10 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have h1 := J_le_simple (totalOracleCalls (2 ^ 120) 0 1)
    refine lt_of_le_of_lt h1 ?_
    have hS_nn : (0 : ℚ) ≤ (totalOracleCalls (2 ^ 120) 0 1 : ℚ) := Nat.cast_nonneg _
    have hsq : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ^ 2 ≤
        (1001 / 1000 : ℚ) ^ 2 * ((2 : ℚ) ^ 120) ^ 2 := by
      have := pow_le_pow_left₀ hS_nn hS 2; rwa [mul_pow] at this
    have hlin : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (1 / 1000 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      have hsmall : (1001 / 1000 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 120 := by
        have : (1001 / 1000 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsmall (show (0 : ℚ) ≤ (2 : ℚ) ^ 120 by positivity)
      linarith [sq ((2 : ℚ) ^ 120)]
    have hnum : 3 / 2 * (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ^ 2 +
        (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      have : 3 / 2 * (1001 / 1000 : ℚ) ^ 2 + 1 / 1000 ≤ (155 / 100 : ℚ) := by norm_num
      nlinarith [sq_nonneg ((2 : ℚ) ^ 120)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
    have hpow : (2 : ℚ) ^ 256 = 8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13 := by
      rw [← pow_mul, show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add, ← pow_add]
    rw [hpow]
    have hdiv : (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 / (8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13) =
        (155 / 800 : ℚ) * (1 / (2 : ℚ) ^ 13) := by field_simp; ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hQterm : ((2 ^ 120 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    unfold readLimit unit133; rw [hcast120]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 120 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hsub : submitLimit < (1 / 100 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    unfold submitLimit unit133
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 120 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]
    have hdiv : (7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 120 * (2 : ℚ) ^ 13)) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ 120) * (1 / (2 : ℚ) ^ 13) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (7 / 10 : ℚ) < (1 / 100 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp_small : 1 / (2 : ℚ) ^ 43 < (1 / 100 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have hpow : (2 : ℚ) ^ 43 = (2 : ℚ) ^ 30 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 30 * (2 : ℚ) ^ 13) = (1 / (2 : ℚ) ^ 30) * (1 / (2 : ℚ) ^ 13) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    norm_num
  refine ⟨hp, ?_⟩
  unfold combinedBound
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 13 := by positivity
  linarith

/-- High-submission row (`Q = 2^96, k = 2^40, h = 1`, `proof128.py:306`):
even with `2^40` extracted submissions, `P(t, 1) < 1 / 2^91` and
`combinedBound < (66 / 100) / 2^37`. -/
theorem adaptive_Q96_k40_bound :
    let Q := 2 ^ 96
    let k := 2 ^ 40
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWork Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBound Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  dsimp only
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcast40 : ((2 ^ 40 : ℕ) : ℚ) = (2 : ℚ) ^ 40 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hS : (totalOracleCalls (2 ^ 96) 0 (2 ^ 40) : ℚ) ≤ 2 * (2 : ℚ) ^ 96 := by
    unfold totalOracleCalls
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcast40]
    have h1 : (1369 : ℚ) * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 40 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (2 : ℚ) ^ 11 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have ht : (reductionWork (2 ^ 96) 0 (2 ^ 40)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40)) : ℚ) ≤ 4354 * (2 : ℚ) ^ 96 := by
    unfold reductionWork extractorWork baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcast40]
    have h1 : (4353 * 1369 + 94471424239 : ℚ) * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : poseidonBound (reductionWork (2 ^ 96) 0 (2 ^ 40)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))) 1 < 1 / (2 : ℚ) ^ 91 :=
    poseidonBound_lt_scaled _ 4354 96 91 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (totalOracleCalls (2 ^ 96) 0 (2 ^ 40)) < 1 / (2 : ℚ) ^ 61 :=
    J_lt_scaled _ 2 96 61 3 hS (by norm_num)
      ((by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37) (by norm_num) (by decide)
  have hQterm : ((2 ^ 96 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold readLimit unit133; rw [hcast96]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hkterm : ((2 ^ 40 : ℕ) : ℚ) * submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold submitLimit unit133; rw [hcast40]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 40 * (2 : ℚ) ^ 56 * (2 : ℚ) ^ 37 := by
      rw [← pow_add, ← pow_add]
    rw [hpow]
    have hdiv : (2 : ℚ) ^ 40 * ((7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 40 * (2 : ℚ) ^ 56 * (2 : ℚ) ^ 37))) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ 56) * (1 / (2 : ℚ) ^ 37) := by field_simp
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  have hsmall_J : 1 / (2 : ℚ) ^ 61 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 61 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 24 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 24) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  have hsmall_P : 1 / (2 : ℚ) ^ 91 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 91 = (2 : ℚ) ^ 54 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 54 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 54) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  refine ⟨hp, ?_⟩
  unfold combinedBound
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
  linarith

/-- Multi-extraction threshold below `PROOF128.md`'s submission-envelope crossing (`2^116.788599`):
even if all `k = 2^116` submissions trigger full worst-case deterministic extraction
(`extractorWork 0 0 (2^116) = 94,472,126,536 * 2^116`), the Poseidon2-24 reduction term
remains strictly below `1 / 2`. -/
theorem multi_extraction_safe_below_crossing :
    poseidonBound (extractorWork 0 0 (2 ^ 116)) 1 < 1 / 2 := by
  have hcast116 : ((2 ^ 116 : ℕ) : ℚ) = (2 : ℚ) ^ 116 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (extractorWork 0 0 (2 ^ 116) : ℚ) ≤ 94472126536 * (2 : ℚ) ^ 116 := by
    unfold extractorWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast116]
    linarith
  have hp := poseidonBound_lt_scaled _ 94472126536 116 1 77 ⟨_, rfl⟩ ht (by norm_num)
    ((by norm_num : (10 * 94472126536 : ℚ) ≤ (2 : ℚ) ^ 41).trans
      (pow_le_pow_right₀ (by norm_num) (by decide)))
    (by
      have h1 : (94472126536 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
      have h2 : (94472126536 : ℚ) * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 300 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      exact h2.trans h3)
    (by norm_num) (by decide) _ rfl
  simpa using hp

#print axioms poseidonBound_le_simple
#print axioms fresh_reductionWork_exact
#print axioms fresh_submission_133_bits
#print axioms adaptive_Q64_bound
#print axioms adaptive_Q80_bound
#print axioms adaptive_Q96_bound
#print axioms adaptive_Q120_bound
#print axioms adaptive_Q96_k40_bound
#print axioms multi_extraction_safe_below_crossing

end V2.Cost.Security

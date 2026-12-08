import PvFinalArith

/-!
# Fix31BoundArith — Named Unrounded Page-Privacy Bound, Closed Form & Evaluations

Repairs Audit 31 MEDIUM-3 (`Audit31.headline_vacuous_at_q_2_100`):
- Defines the named unrounded bound `pagePrivacyBound q k n p L`
  (`= PvFinal.pvFinalUnroundedBound q k n p L PvFinal.pubFinishQueries`).
- Proves its exact closed form `pagePrivacyBoundClosed q k n p L` directly in `(q, k, n, p, L)`
  with no hidden intermediate helper names.
- Proves exact evaluated corollaries at `q = 2^100` (`k = p = 0`, for ALL `L ≤ 2^80`):
  - `n = 1`:    `1 / 2^59 < pagePrivacyBound (2^100) 0 1 0 L < 1001 / (1000 * 2^59) < 1 / 2^58`
                (`≈ 1.00000004 · 2^-59 ≈ 2^-59.00`),
  - `n = 2^20`: `1 / 2^39 < pagePrivacyBound (2^100) 0 (2^20) 0 L < 103 / (100 * 2^39) < 1 / 2^38`
                (`≈ 1.02343752 · 2^-39 ≈ 2^-38.97`).
- Keeps the rounded headline `((q + k + n + p : Nat) : ℚ) / 2^100` as an immediate corollary
  (`pagePrivacyBound_le_rounded`, weaker for all `1 ≤ n ≤ 2^20, L ≤ 2^80`, vacuous for
  `q + k + n + p ≥ 2^100`).
- Characterises the exact non-triviality range (`< 1`):
  - Rounded bound: `< 1 ↔ q + k + n + p < 2^100`.
  - Unrounded bound (`k = p = 0, L ≤ 2^80`): `< 1` for all `q ≤ 2^158` at `n = 1`
    (exceeds `1` at `q = 2^159`), `< 1` for all `q ≤ 2^138` at `n = 2^20`
    (exceeds `1` at `q = 2^139`), and `< 1` for all `1 ≤ n ≤ 2^20` with `n * q ≤ 2^158`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PTOP.R2L.Fix31

open PvFinal
open PTOP.R2L.FixChain

/-- Named unrounded page-privacy bound for a campaign with `q` direct oracle queries,
`k` verification calls, `n` honest spends, `p` own-prove steps, initial nonce-store size `L`,
and the proved emitted post-processing query cap `pubFinishQueries = 1526`. -/
def pagePrivacyBound (q k n p L : Nat) : ℚ :=
  PvFinal.pvFinalUnroundedBound q k n p L PvFinal.pubFinishQueries

/-- Explicit closed form of `pagePrivacyBound q k n p L` directly in `(q, k, n, p, L)`,
valid for all `1 ≤ n`:
- `B = q + 1111*k + 56846432*p + 28424742*n` (total oracle queries per phase),
- `T = q + 1111*k + 56846432*p + 28426179*n + 1` (footprint bound),
- `C_n = 4*n*(8*n - 1)` (`= Nat.choose (8*n) 2`). -/
def pagePrivacyBoundClosed (q k n p L : Nat) : ℚ :=
  let B : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28424742 * (n : ℚ)
  let T : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28426179 * (n : ℚ) + 1
  let nf : ℚ := (n : ℚ)
  let Lf : ℚ := (L : ℚ)
  let Cn : ℚ := 4 * nf * (8 * nf - 1)
  nf * B * (1 / 2 ^ 159 + 2 / 2 ^ 186 + 8 / 2 ^ 192) +
  nf * (2 / 2 ^ 108 + 2512 / 2 ^ 159 + 112 / 2 ^ 190 + 2 / 2 ^ 200) +
  384 * nf * (nf - 1) / 2 ^ 190 +
  3 * nf * nf * (T * (1 / 2 ^ 186 + 107080 / 2 ^ 256) + 28676024 / 2 ^ 256) +
  Cn * (1 / 2 ^ 192 + 1 / 2 ^ 256) +
  8 * nf * Lf / 2 ^ 256

private theorem choose_8n_two_cast (n : Nat) (hn1 : 1 ≤ n) :
    (Nat.choose (8 * n) 2 : ℚ) = 4 * (n : ℚ) * (8 * (n : ℚ) - 1) := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ 8 * n * (8 * n - 1) := by
    refine ⟨4 * n * (8 * n - 1), ?_⟩
    ring
  have hcast : ((8 * n * (8 * n - 1) / 2 : Nat) : ℚ) * 2 = ((8 * n * (8 * n - 1) : Nat) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  have hsub : ((8 * n - 1 : Nat) : ℚ) = 8 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast at hcast
  rw [hsub] at hcast
  linarith

/-- Exact symbolic equality between `pagePrivacyBound` and its explicit closed form
`pagePrivacyBoundClosed` for all `1 ≤ n`. -/
theorem pagePrivacyBound_eq_closed (q k n p L : Nat) (hn1 : 1 ≤ n) :
    pagePrivacyBound q k n p L = pagePrivacyBoundClosed q k n p L := by
  unfold pagePrivacyBound pagePrivacyBoundClosed pvFinalUnroundedBound uploadFreshExtra
    pubFinishQueries
  rw [unroundedAllSlotsBound_post_eq, ManySpend.Quick.AllSlots.phase_cast_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra
  have hsub1 : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn1]; simp
  push_cast
  rw [hsub1, choose_8n_two_cast n hn1]
  ring

/-- Exact monotonicity in `L` (for `1 ≤ n`). -/
theorem pagePrivacyBound_mono_L (q k n p L₁ L₂ : Nat) (hn1 : 1 ≤ n) (hL : L₁ ≤ L₂) :
    pagePrivacyBound q k n p L₁ ≤ pagePrivacyBound q k n p L₂ := by
  rw [pagePrivacyBound_eq_closed q k n p L₁ hn1, pagePrivacyBound_eq_closed q k n p L₂ hn1]
  unfold pagePrivacyBoundClosed
  have hLq : (L₁ : ℚ) ≤ (L₂ : ℚ) := by exact_mod_cast hL
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  nlinarith

/-- Exact monotonicity in `q` (for `1 ≤ n`). -/
theorem pagePrivacyBound_mono_q (q₁ q₂ k n p L : Nat) (hn1 : 1 ≤ n) (hq : q₁ ≤ q₂) :
    pagePrivacyBound q₁ k n p L ≤ pagePrivacyBound q₂ k n p L := by
  rw [pagePrivacyBound_eq_closed q₁ k n p L hn1, pagePrivacyBound_eq_closed q₂ k n p L hn1]
  unfold pagePrivacyBoundClosed
  have hqq : (q₁ : ℚ) ≤ (q₂ : ℚ) := by exact_mod_cast hq
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hnn : (0 : ℚ) ≤ (n : ℚ) * (n : ℚ) := mul_nonneg hn0 hn0
  nlinarith

/-- The rounded headline `((q + k + n + p : Nat) : ℚ) / 2^100` is a direct corollary
(weaker statement) of `pagePrivacyBound` for all `1 ≤ n ≤ 2^20` and `L ≤ 2^80`. -/
theorem pagePrivacyBound_le_rounded (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    pagePrivacyBound q k n p L ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  PvFinal.arithmetic_pvfinal_pubFinish q k n p L hn1 hn hL

/-! ## Evaluated Corollaries at `q = 2^100` (`n = 1` and `n = 2^20`) -/

/-- Exact evaluation at `q = 2^100, k = 0, p = 0, n = 1` for EVERY initial store size `L ≤ 2^80`:
tightly bracketed between `2^-59` and `1.001 · 2^-59` (`≈ 2^-59.00`, strictly `< 2^-58`).
Contrast: the rounded bound `(2^100 + 1) / 2^100 > 1` is vacuous here. -/
theorem pagePrivacyBound_q100_n1 (L : Nat) (hL : L ≤ 2 ^ 80) :
    (1 : ℚ) / 2 ^ 59 < pagePrivacyBound (2 ^ 100) 0 1 0 L ∧
    pagePrivacyBound (2 ^ 100) 0 1 0 L < 1001 / (1000 * 2 ^ 59) ∧
    pagePrivacyBound (2 ^ 100) 0 1 0 L < 1 / 2 ^ 58 := by
  have hlo : pagePrivacyBound (2 ^ 100) 0 1 0 0 ≤ pagePrivacyBound (2 ^ 100) 0 1 0 L :=
    pagePrivacyBound_mono_L (2 ^ 100) 0 1 0 0 L (by decide) (Nat.zero_le L)
  have hhi : pagePrivacyBound (2 ^ 100) 0 1 0 L ≤ pagePrivacyBound (2 ^ 100) 0 1 0 (2 ^ 80) :=
    pagePrivacyBound_mono_L (2 ^ 100) 0 1 0 L (2 ^ 80) (by decide) hL
  have h0 : (1 : ℚ) / 2 ^ 59 < pagePrivacyBound (2 ^ 100) 0 1 0 0 := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  have h80 : pagePrivacyBound (2 ^ 100) 0 1 0 (2 ^ 80) < 1001 / (1000 * 2 ^ 59) := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  refine ⟨lt_of_lt_of_le h0 hlo, lt_of_le_of_lt hhi h80, ?_⟩
  have hcmp : (1001 : ℚ) / (1000 * 2 ^ 59) < 1 / 2 ^ 58 := by norm_num
  exact lt_trans (lt_of_le_of_lt hhi h80) hcmp

/-- Exact evaluation at `q = 2^100, k = 0, p = 0, n = 2^20` for EVERY initial store size `L ≤ 2^80`:
tightly bracketed between `2^-39` and `1.03 · 2^-39` (`≈ 2^-38.97`, strictly `< 2^-38`).
Contrast: the rounded bound `(2^100 + 2^20) / 2^100 > 1` is vacuous here. -/
theorem pagePrivacyBound_q100_n20 (L : Nat) (hL : L ≤ 2 ^ 80) :
    (1 : ℚ) / 2 ^ 39 < pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L ∧
    pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L < 103 / (100 * 2 ^ 39) ∧
    pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L < 1 / 2 ^ 38 := by
  have hlo : pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 0 ≤ pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L :=
    pagePrivacyBound_mono_L (2 ^ 100) 0 (2 ^ 20) 0 0 L (by decide) (Nat.zero_le L)
  have hhi : pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L ≤ pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 (2 ^ 80) :=
    pagePrivacyBound_mono_L (2 ^ 100) 0 (2 ^ 20) 0 L (2 ^ 80) (by decide) hL
  have h0 : (1 : ℚ) / 2 ^ 39 < pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 0 := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  have h80 : pagePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 (2 ^ 80) < 103 / (100 * 2 ^ 39) := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  refine ⟨lt_of_lt_of_le h0 hlo, lt_of_le_of_lt hhi h80, ?_⟩
  have hcmp : (103 : ℚ) / (100 * 2 ^ 39) < 1 / 2 ^ 38 := by norm_num
  exact lt_trans (lt_of_le_of_lt hhi h80) hcmp

/-! ## Non-Triviality Ranges (`< 1`) for Rounded vs Unrounded Bounds -/

/-- The rounded bound `((q + k + n + p : Nat) : ℚ) / 2^100` is non-trivial (`< 1`)
if and only if `q + k + n + p < 2^100`. -/
theorem rounded_bound_nontrivial_iff (q k n p : Nat) :
    ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 < 1 ↔ q + k + n + p < 2 ^ 100 := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast Iff.rfl

/-- At `n = 1` (`k = p = 0`, `L ≤ 2^80`), `pagePrivacyBound` is non-trivial (`< 1`) for all
`q ≤ 2^158` (and exceeds `1` at `q = 2^159`). -/
theorem pagePrivacyBound_nontrivial_n1 (q L : Nat) (hq : q ≤ 2 ^ 158) (hL : L ≤ 2 ^ 80) :
    pagePrivacyBound q 0 1 0 L < 1 := by
  have h1 := pagePrivacyBound_mono_q q (2 ^ 158) 0 1 0 L (by decide) hq
  have h2 := pagePrivacyBound_mono_L (2 ^ 158) 0 1 0 L (2 ^ 80) (by decide) hL
  have h3 : pagePrivacyBound (2 ^ 158) 0 1 0 (2 ^ 80) < 1 := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  linarith

theorem pagePrivacyBound_vacuous_n1_q159 :
    1 < pagePrivacyBound (2 ^ 159) 0 1 0 0 := by
  rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
  unfold pagePrivacyBoundClosed
  norm_num

/-- At `n = 2^20` (`k = p = 0`, `L ≤ 2^80`), `pagePrivacyBound` is non-trivial (`< 1`) for all
`q ≤ 2^138` (and exceeds `1` at `q = 2^139`). -/
theorem pagePrivacyBound_nontrivial_n20 (q L : Nat) (hq : q ≤ 2 ^ 138) (hL : L ≤ 2 ^ 80) :
    pagePrivacyBound q 0 (2 ^ 20) 0 L < 1 := by
  have h1 := pagePrivacyBound_mono_q q (2 ^ 138) 0 (2 ^ 20) 0 L (by decide) hq
  have h2 := pagePrivacyBound_mono_L (2 ^ 138) 0 (2 ^ 20) 0 L (2 ^ 80) (by decide) hL
  have h3 : pagePrivacyBound (2 ^ 138) 0 (2 ^ 20) 0 (2 ^ 80) < 1 := by
    rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold pagePrivacyBoundClosed
    norm_num
  linarith

theorem pagePrivacyBound_vacuous_n20_q139 :
    1 < pagePrivacyBound (2 ^ 139) 0 (2 ^ 20) 0 0 := by
  rw [pagePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
  unfold pagePrivacyBoundClosed
  norm_num

/-- General non-triviality (`< 1`) across the entire supported spend range `1 ≤ n ≤ 2^20`,
`L ≤ 2^80` (`k = p = 0`): non-trivial whenever `n * q ≤ 2^158` (equivalently `q ≤ 2^158 / n`). -/
theorem pagePrivacyBound_nontrivial_general (q n L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) (hnq : n * q ≤ 2 ^ 158) :
    pagePrivacyBound q 0 n 0 L < 1 := by
  rw [pagePrivacyBound_eq_closed q 0 n 0 L hn1]
  unfold pagePrivacyBoundClosed
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hn_hi : (n : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have hL0 : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  have hL_hi : (L : ℚ) ≤ 2 ^ 80 := by exact_mod_cast hL
  have hnq_hi : (n : ℚ) * (q : ℚ) ≤ 2 ^ 158 := by exact_mod_cast hnq
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hnn_hi : (n : ℚ) * (n : ℚ) ≤ (2 ^ 20 : ℚ) * (2 ^ 20) := mul_le_mul hn_hi hn_hi hn0 (by norm_num)
  have hnnn_hi : (n : ℚ) * (n : ℚ) * (n : ℚ) ≤ (2 ^ 20 : ℚ) * (2 ^ 20) * (2 ^ 20) :=
    mul_le_mul hnn_hi hn_hi hn0 (by norm_num)
  have hnnq_hi : (n : ℚ) * (n : ℚ) * (q : ℚ) ≤ (2 ^ 20 : ℚ) * (2 ^ 158) := by
    have hmul : (n : ℚ) * ((n : ℚ) * (q : ℚ)) ≤ (2 ^ 20 : ℚ) * (2 ^ 158) :=
      mul_le_mul hn_hi hnq_hi (mul_nonneg hn0 hq0) (by norm_num)
    linarith
  have hnL_hi : (n : ℚ) * (L : ℚ) ≤ (2 ^ 20 : ℚ) * (2 ^ 80) :=
    mul_le_mul hn_hi hL_hi hL0 (by norm_num)
  norm_num at hn_hi hnn_hi hnnn_hi hnq_hi hnnq_hi hnL_hi ⊢
  nlinarith

end PTOP.R2L.Fix31

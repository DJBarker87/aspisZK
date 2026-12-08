import Fix31BoundArith
import Fix31LiveStore

/-!
# Fix31RelBound — Named Exact Release Page-Privacy Bound, Closed Form & Evaluations

Joins the unrounded bound of `Fix31BoundArith` (`pagePrivacyBound`) with the named extra
non-zero-secrets term of `Fix31LiveStore` (`nonZeroSecretsExtra n = 40 * n / 2^256`) into
ONE named release bound `releasePrivacyBound q k n p L`:

- `releasePrivacyBound q k n p L := pagePrivacyBound q k n p L + nonZeroSecretsExtra n`
  (definitionally equal to `Fix31Live.fix31LiveUnroundedBound q k n p L PvFinal.pubFinishQueries`).
- Exact closed form `releasePrivacyBoundClosed q k n p L` directly in `(q, k, n, p, L)` for all
  `1 ≤ n` (`releasePrivacyBound_eq_closed`), with no hidden intermediate names.
- Rounded bound `((q + k + n + p : Nat) : ℚ) / 2^100` as a one-line corollary for `1 ≤ n ≤ 2^20`,
  `L ≤ 2^80` (`releasePrivacyBound_le_rounded`).
- Re-proved exact evaluations at `q = 2^100, k = p = 0` for EVERY `L ≤ 2^80`:
  - `n = 1`:    `1 / 2^59 < releasePrivacyBound (2^100) 0 1 0 L < 1001 / (1000 * 2^59) < 1 / 2^58`
                (`≈ 1.00000004 · 2^-59 ≈ 2^-59.00`),
  - `n = 2^20`: `1 / 2^39 < releasePrivacyBound (2^100) 0 (2^20) 0 L < 103 / (100 * 2^39) < 1 / 2^38`
                (`≈ 1.02343752 · 2^-39 ≈ 2^-38.97`).
- Non-triviality (`< 1`) ranges (`k = p = 0, L ≤ 2^80`):
  - `n = 1`: `< 1` for all `q ≤ 2^158`, `> 1` at `q = 2^159`;
  - `n = 2^20`: `< 1` for all `q ≤ 2^138`, `> 1` at `q = 2^139`;
  - general `1 ≤ n ≤ 2^20`: `< 1` whenever `n * q ≤ 2^158`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PTOP.R2L.Fix31Rel

open PvFinal
open PTOP.R2L.FixChain
open PTOP.R2L.Fix31
open PTOP.R2L.Fix31Live

/-- Named exact release page-privacy bound for a campaign with `q` direct random-oracle queries,
`k` verification calls, `n` honest spends, `p` own-prove steps, initial nonce-store size `L`,
proved emitted post-processing query cap `pubFinishQueries = 1526`, and the live-store /
mid-retry non-zero-secrets term `nonZeroSecretsExtra n = 40 * n / 2^256`. -/
def releasePrivacyBound (q k n p L : Nat) : ℚ :=
  pagePrivacyBound q k n p L + nonZeroSecretsExtra n

/-- Definitional identity with `Fix31Live.fix31LiveUnroundedBound ... pubFinishQueries`. -/
theorem releasePrivacyBound_eq_fix31Live (q k n p L : Nat) :
    releasePrivacyBound q k n p L =
      fix31LiveUnroundedBound q k n p L PvFinal.pubFinishQueries :=
  rfl

/-- Explicit closed form of `releasePrivacyBound q k n p L` directly in `(q, k, n, p, L)`,
valid for all `1 ≤ n`:
- `B = q + 1111*k + 56846432*p + 28424742*n` (total oracle queries per phase),
- `T = q + 1111*k + 56846432*p + 28426179*n + 1` (footprint bound),
- `C_n = 4*n*(8*n - 1)` (`= Nat.choose (8*n) 2`).
The final term `40 * n / 2^256` is `nonZeroSecretsExtra n` from `Fix31LiveStore`. -/
def releasePrivacyBoundClosed (q k n p L : Nat) : ℚ :=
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
  8 * nf * Lf / 2 ^ 256 +
  40 * nf / 2 ^ 256

/-- Exact symbolic equality between `releasePrivacyBound` and its explicit closed form
`releasePrivacyBoundClosed` for all `1 ≤ n`. -/
theorem releasePrivacyBound_eq_closed (q k n p L : Nat) (hn1 : 1 ≤ n) :
    releasePrivacyBound q k n p L = releasePrivacyBoundClosed q k n p L := by
  unfold releasePrivacyBound releasePrivacyBoundClosed nonZeroSecretsExtra
  rw [pagePrivacyBound_eq_closed q k n p L hn1]
  unfold pagePrivacyBoundClosed
  ring

/-- Exact monotonicity in initial store size `L` (for `1 ≤ n`). -/
theorem releasePrivacyBound_mono_L (q k n p L₁ L₂ : Nat) (hn1 : 1 ≤ n) (hL : L₁ ≤ L₂) :
    releasePrivacyBound q k n p L₁ ≤ releasePrivacyBound q k n p L₂ := by
  unfold releasePrivacyBound
  linarith [pagePrivacyBound_mono_L q k n p L₁ L₂ hn1 hL]

/-- Exact monotonicity in random-oracle budget `q` (for `1 ≤ n`). -/
theorem releasePrivacyBound_mono_q (q₁ q₂ k n p L : Nat) (hn1 : 1 ≤ n) (hq : q₁ ≤ q₂) :
    releasePrivacyBound q₁ k n p L ≤ releasePrivacyBound q₂ k n p L := by
  unfold releasePrivacyBound
  linarith [pagePrivacyBound_mono_q q₁ q₂ k n p L hn1 hq]

/-- The rounded headline `((q + k + n + p : Nat) : ℚ) / 2^100` is a direct corollary
(weaker statement) of `releasePrivacyBound` for all `1 ≤ n ≤ 2^20` and `L ≤ 2^80`. -/
theorem releasePrivacyBound_le_rounded (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    releasePrivacyBound q k n p L ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  arithmetic_fix31live_pubFinish q k n p L hn1 hn hL

/-! ## Evaluated Corollaries at `q = 2^100` (`n = 1` and `n = 2^20`) -/

/-- Exact evaluation of `releasePrivacyBound` at `q = 2^100, k = 0, p = 0, n = 1` for EVERY
initial store size `L ≤ 2^80`: tightly bracketed between `2^-59` and `1.001 · 2^-59`
(`≈ 2^-59.00`, strictly `< 2^-58`). -/
theorem releasePrivacyBound_q100_n1 (L : Nat) (hL : L ≤ 2 ^ 80) :
    (1 : ℚ) / 2 ^ 59 < releasePrivacyBound (2 ^ 100) 0 1 0 L ∧
    releasePrivacyBound (2 ^ 100) 0 1 0 L < 1001 / (1000 * 2 ^ 59) ∧
    releasePrivacyBound (2 ^ 100) 0 1 0 L < 1 / 2 ^ 58 := by
  have hlo : releasePrivacyBound (2 ^ 100) 0 1 0 0 ≤ releasePrivacyBound (2 ^ 100) 0 1 0 L :=
    releasePrivacyBound_mono_L (2 ^ 100) 0 1 0 0 L (by decide) (Nat.zero_le L)
  have hhi : releasePrivacyBound (2 ^ 100) 0 1 0 L ≤ releasePrivacyBound (2 ^ 100) 0 1 0 (2 ^ 80) :=
    releasePrivacyBound_mono_L (2 ^ 100) 0 1 0 L (2 ^ 80) (by decide) hL
  have h0 : (1 : ℚ) / 2 ^ 59 < releasePrivacyBound (2 ^ 100) 0 1 0 0 := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  have h80 : releasePrivacyBound (2 ^ 100) 0 1 0 (2 ^ 80) < 1001 / (1000 * 2 ^ 59) := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  refine ⟨lt_of_lt_of_le h0 hlo, lt_of_le_of_lt hhi h80, ?_⟩
  have hcmp : (1001 : ℚ) / (1000 * 2 ^ 59) < 1 / 2 ^ 58 := by norm_num
  exact lt_trans (lt_of_le_of_lt hhi h80) hcmp

/-- Exact evaluation of `releasePrivacyBound` at `q = 2^100, k = 0, p = 0, n = 2^20` for EVERY
initial store size `L ≤ 2^80`: tightly bracketed between `2^-39` and `1.03 · 2^-39`
(`≈ 2^-38.97`, strictly `< 2^-38`). -/
theorem releasePrivacyBound_q100_n20 (L : Nat) (hL : L ≤ 2 ^ 80) :
    (1 : ℚ) / 2 ^ 39 < releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L ∧
    releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L < 103 / (100 * 2 ^ 39) ∧
    releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L < 1 / 2 ^ 38 := by
  have hlo : releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 0 ≤
      releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L :=
    releasePrivacyBound_mono_L (2 ^ 100) 0 (2 ^ 20) 0 0 L (by decide) (Nat.zero_le L)
  have hhi : releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 L ≤
      releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 (2 ^ 80) :=
    releasePrivacyBound_mono_L (2 ^ 100) 0 (2 ^ 20) 0 L (2 ^ 80) (by decide) hL
  have h0 : (1 : ℚ) / 2 ^ 39 < releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 0 := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  have h80 : releasePrivacyBound (2 ^ 100) 0 (2 ^ 20) 0 (2 ^ 80) < 103 / (100 * 2 ^ 39) := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  refine ⟨lt_of_lt_of_le h0 hlo, lt_of_le_of_lt hhi h80, ?_⟩
  have hcmp : (103 : ℚ) / (100 * 2 ^ 39) < 1 / 2 ^ 38 := by norm_num
  exact lt_trans (lt_of_le_of_lt hhi h80) hcmp

/-! ## Non-Triviality Ranges (`< 1`) for `releasePrivacyBound` -/

/-- At `n = 1` (`k = p = 0`, `L ≤ 2^80`), `releasePrivacyBound` is non-trivial (`< 1`) for all
`q ≤ 2^158` (and exceeds `1` at `q = 2^159`). -/
theorem releasePrivacyBound_nontrivial_n1 (q L : Nat) (hq : q ≤ 2 ^ 158) (hL : L ≤ 2 ^ 80) :
    releasePrivacyBound q 0 1 0 L < 1 := by
  have h1 := releasePrivacyBound_mono_q q (2 ^ 158) 0 1 0 L (by decide) hq
  have h2 := releasePrivacyBound_mono_L (2 ^ 158) 0 1 0 L (2 ^ 80) (by decide) hL
  have h3 : releasePrivacyBound (2 ^ 158) 0 1 0 (2 ^ 80) < 1 := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  linarith

theorem releasePrivacyBound_vacuous_n1_q159 :
    1 < releasePrivacyBound (2 ^ 159) 0 1 0 0 := by
  rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
  unfold releasePrivacyBoundClosed
  norm_num

/-- At `n = 2^20` (`k = p = 0`, `L ≤ 2^80`), `releasePrivacyBound` is non-trivial (`< 1`) for all
`q ≤ 2^138` (and exceeds `1` at `q = 2^139`). -/
theorem releasePrivacyBound_nontrivial_n20 (q L : Nat) (hq : q ≤ 2 ^ 138) (hL : L ≤ 2 ^ 80) :
    releasePrivacyBound q 0 (2 ^ 20) 0 L < 1 := by
  have h1 := releasePrivacyBound_mono_q q (2 ^ 138) 0 (2 ^ 20) 0 L (by decide) hq
  have h2 := releasePrivacyBound_mono_L (2 ^ 138) 0 (2 ^ 20) 0 L (2 ^ 80) (by decide) hL
  have h3 : releasePrivacyBound (2 ^ 138) 0 (2 ^ 20) 0 (2 ^ 80) < 1 := by
    rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
    unfold releasePrivacyBoundClosed
    norm_num
  linarith

theorem releasePrivacyBound_vacuous_n20_q139 :
    1 < releasePrivacyBound (2 ^ 139) 0 (2 ^ 20) 0 0 := by
  rw [releasePrivacyBound_eq_closed _ _ _ _ _ (by decide)]
  unfold releasePrivacyBoundClosed
  norm_num

/-- General non-triviality (`< 1`) across `1 ≤ n ≤ 2^20`, `L ≤ 2^80` (`k = p = 0`):
non-trivial whenever `n * q ≤ 2^158`. -/
theorem releasePrivacyBound_nontrivial_general (q n L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) (hnq : n * q ≤ 2 ^ 158) :
    releasePrivacyBound q 0 n 0 L < 1 := by
  rw [releasePrivacyBound_eq_closed q 0 n 0 L hn1]
  unfold releasePrivacyBoundClosed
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

end PTOP.R2L.Fix31Rel

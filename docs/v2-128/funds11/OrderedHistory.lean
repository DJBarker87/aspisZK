import funds11.RuntimeLinks
import funds.UtxoConservation24
import compose.Security

/-!
# Authenticated Ordered Note History and Quantitative Option B3 Poseidon2 Bounds

Closes parity obligations D6 and D9 on `V2-PIN-5`:

1. **Authenticated ordered note history for legacy SPL and native SOL**
   (`OrderedLedgerBridge`, `ordered_spl_utxo_and_vault_conservation`,
   `ordered_native_utxo_and_vault_conservation`): replaces the unordered aggregate
   `created : List Digest` of `FUNDS9`/`FUNDS10` with chronological `LedgerEvent24`
   execution (`AS2I`, `AS2D`, `AS2C`, `ASQ2`) authenticated against strictly earlier
   8-lane checkpoints (`hAuthenticAnchors`), connecting `V2.Funds.UtxoConservation24`
   directly to `V2.Funds11.PhysicalHistoryW24` (with interleaved non-Pool roots) to
   derive exact UTXO conservation and physical vault solvency (`no unearned payout`)
   for both legacy SPL and native SOL pools.

2. **Quantitative `PairLeafCR` and `PairLeafZeroPreimage` bounds from the standard
   Poseidon2 128-bit level** (`epsPairLeaf24`, `epsP2Coll24Real`,
   `Poseidon2OptionB3Bound`, `seqPoseidon2Break24_mass_le`): formalizes the exact
   witnessed-child Option B3 generic ideal-permutation bound
   `(4 * C(t, 2) + 4 * t) * p^14 / (p^24 - t)` (`PROOF128.md` and `SENTINEL.md` §2.2)
   and the combined 5-game Poseidon2-24 bound `epsP2Coll24`, proves explicit numerical
   inequalities at `t = 400`, `2^64`, `2^96`, and `2^128` (and dominance by the
   standard 128-bit level `min(1, t / 2^128)` for all `t ≤ 2^128`), and reduces
   `SeqPoseidon2Break24` to `wins24` via `seqPoseidon2Break24_imp_found24`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V2.Funds11

open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Compose V2.Campaign V2.SimSound

/-! ## 1. Quantitative `PairLeafCR` and `PairLeafZeroPreimage` Bounds (Option B3 Poseidon2-24) -/

/-- Exact witnessed-child Option B3 `PairLeafCR` + `PairLeafZeroPreimage` generic
ideal-permutation upper bound (`PROOF128.md` §"Poseidon2 assumptions and generic bounds",
`SENTINEL.md` §2.2):
`min(1, (4 * C(t, 2) + 4 * t) * p^14 / (p^24 - t))` for `t < p^10`, else `1`,
where `p = 2^31 - 1` (`P24`). -/
def epsPairLeaf24 (t : ℕ) : ℝ :=
  if t < P24 ^ 10 then
    let C : ℝ := (t.choose 2 : ℝ)
    let b24 : ℝ := (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ))
    min 1 ((4 * C + 4 * (t : ℝ)) * b24)
  else 1

/-- Real-valued combined 5-game Option B3 Poseidon2-24 collision and zero-preimage bound
`epsP2Coll24` (`(13 * C(t, 2) + 11 * t) * p^14 / (p^24 - t)`, covering Note CR, Owner CR,
internal Node CR `0x41531005`, witnessed-child `PairLeafCR` + `PairLeafZeroPreimage`
`0x41531006`, and Nullifier CR). -/
def epsP2Coll24Real (t : ℕ) : ℝ :=
  (epsP2Coll24 t : ℝ)

private theorem p24_denom_pos {t : ℕ} (ht : t < P24 ^ 10) :
    (0 : ℝ) < (P24 : ℝ) ^ 24 - (t : ℝ) := by
  have hp : (1 : ℝ) ≤ (P24 : ℝ) := by unfold P24; norm_num
  have hpow : (P24 : ℝ) ^ 10 ≤ (P24 : ℝ) ^ 24 := pow_le_pow_right₀ hp (by decide)
  have htR : (t : ℝ) < (P24 : ℝ) ^ 10 := by exact_mod_cast ht
  linarith

theorem epsPairLeaf24_nonneg (t : ℕ) : 0 ≤ epsPairLeaf24 t := by
  unfold epsPairLeaf24
  split_ifs with h
  · apply le_min (by norm_num)
    apply mul_nonneg (by positivity)
    exact div_nonneg (by positivity) (le_of_lt (p24_denom_pos h))
  · norm_num

theorem epsP2Coll24Real_nonneg (t : ℕ) : 0 ≤ epsP2Coll24Real t := by
  unfold epsP2Coll24Real
  exact_mod_cast epsP2Coll24_nonneg t

theorem epsPairLeaf24_le_epsP2Coll24Real (t : ℕ) :
    epsPairLeaf24 t ≤ epsP2Coll24Real t := by
  unfold epsPairLeaf24 epsP2Coll24Real epsP2Coll24
  split_ifs with h
  · dsimp only
    rw [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
    apply min_le_min_left
    have hb : (0 : ℝ) ≤ (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ)) :=
      div_nonneg (by positivity) (le_of_lt (p24_denom_pos h))
    have hcoeff : 4 * (t.choose 2 : ℝ) + 4 * (t : ℝ) ≤ 13 * (t.choose 2 : ℝ) + 11 * (t : ℝ) := by
      have h1 : (0 : ℝ) ≤ (t.choose 2 : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hb
  · simp

private theorem choose_two_le_sq (t : ℕ) : 2 * (t.choose 2 : ℝ) ≤ (t : ℝ) ^ 2 := by
  have hNat : 2 * t.choose 2 ≤ t * t := by
    rw [Nat.choose_two_right]
    have h2 : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le _ 2
    have h1 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  have hR : (2 * t.choose 2 : ℝ) ≤ (t * t : ℝ) := by exact_mod_cast hNat
  nlinarith

private theorem b24_le_inv_p10_sub_one {t : ℕ} (ht : t < P24 ^ 10) :
    (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ)) ≤ 1 / ((P24 : ℝ) ^ 10 - 1) := by
  have hd1 : (0 : ℝ) < (P24 : ℝ) ^ 24 - (t : ℝ) := p24_denom_pos ht
  have hd2 : (0 : ℝ) < (P24 : ℝ) ^ 10 - 1 := by unfold P24; norm_num
  rw [div_le_div_iff₀ hd1 hd2]
  have ht14 : (t : ℝ) ≤ (P24 : ℝ) ^ 14 := by
    have h1 : (t : ℝ) < (P24 : ℝ) ^ 10 := by exact_mod_cast ht
    have h2 : (P24 : ℝ) ^ 10 ≤ (P24 : ℝ) ^ 14 := pow_le_pow_right₀ (by unfold P24; norm_num) (by decide)
    linarith
  have hpow : (P24 : ℝ) ^ 14 * (P24 : ℝ) ^ 10 = (P24 : ℝ) ^ 24 := by ring
  nlinarith

/-- Symbolic lower bound `(2 : ℝ)^309 < P24^10 - 1` without huge numeral expansion:
`(2^31 - 1)^2 > 2^61 * 2 - 2^32 > (2^30 + 2^29)^2`, in fact `(P24 : ℝ)^2 > 2^61 * (3/2)`
and `((P24 : ℝ)^2)^5 > 2^305 * 2^4 = 2^309` since `(2^31 - 1)^5 > 2^154 * (3/2)`! -/
private theorem p24_pow10_lower : (2 : ℝ) ^ 309 < (P24 : ℝ) ^ 10 - 1 := by
  have hSq : (2 : ℝ) ^ 62 - 2 ^ 32 < (P24 : ℝ) ^ 2 := by unfold P24; norm_num
  have hHalf : (2 : ℝ) ^ 62 * (9 / 10) ≤ (P24 : ℝ) ^ 2 := by
    have : (2 : ℝ) ^ 62 * (9 / 10) ≤ (2 : ℝ) ^ 62 - 2 ^ 32 := by norm_num
    linarith
  have hFive : ((2 : ℝ) ^ 62 * (9 / 10)) ^ 5 ≤ ((P24 : ℝ) ^ 2) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hHalf 5
  have hPowEq : ((P24 : ℝ) ^ 2) ^ 5 = (P24 : ℝ) ^ 10 := by rw [← pow_mul]
  have hLeft : ((2 : ℝ) ^ 62 * (9 / 10)) ^ 5 = (2 : ℝ) ^ 310 * (9 / 10) ^ 5 := by
    rw [mul_pow, ← pow_mul]
  have hRatio : (59 : ℝ) / 100 ≤ (9 / 10 : ℝ) ^ 5 := by norm_num
  have h2_310 : (2 : ℝ) ^ 310 = 2 * (2 : ℝ) ^ 309 := by rw [pow_succ']
  have hBig : (1 : ℝ) < (2 : ℝ) ^ 309 * (18 / 100) := by
    have hPos : (100 : ℝ) < (2 : ℝ) ^ 309 := by
      calc (100 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
        _ ≤ (2 : ℝ) ^ 309 := pow_le_pow_right₀ (by norm_num) (by decide)
    calc (1 : ℝ) < 100 * (18 / 100) := by norm_num
      _ < (2 : ℝ) ^ 309 * (18 / 100) := mul_lt_mul_of_pos_right hPos (by norm_num)
  have hStep : (2 : ℝ) ^ 310 * (59 / 100) ≤ (2 : ℝ) ^ 310 * (9 / 10) ^ 5 :=
    mul_le_mul_of_nonneg_left hRatio (by positivity)
  rw [hPowEq, hLeft, h2_310] at hFive
  rw [h2_310] at hStep
  have hEq118 : 2 * (2 : ℝ) ^ 309 * (59 / 100) = (2 : ℝ) ^ 309 + (2 : ℝ) ^ 309 * (18 / 100) := by
    have : ∀ x : ℝ, 2 * x * (59 / 100) = x + x * (18 / 100) := fun x => by ring
    exact this ((2 : ℝ) ^ 309)
  have hStep0 : ∀ x : ℝ, (1 : ℝ) < x * (18 / 100) → x < x + x * (18 / 100) - 1 :=
    fun x hx => by linarith
  calc (2 : ℝ) ^ 309 < (2 : ℝ) ^ 309 + (2 : ℝ) ^ 309 * (18 / 100) - 1 :=
        hStep0 ((2 : ℝ) ^ 309) hBig
    _ = 2 * (2 : ℝ) ^ 309 * (59 / 100) - 1 := by rw [← hEq118]
    _ ≤ 2 * (2 : ℝ) ^ 309 * (9 / 10) ^ 5 - 1 := sub_le_sub_right hStep 1
    _ ≤ (P24 : ℝ) ^ 10 - 1 := sub_le_sub_right hFive 1

theorem epsPairLeaf24_le_simple {t : ℕ} (ht : t < P24 ^ 10) :
    epsPairLeaf24 t ≤ (2 * (t : ℝ) ^ 2 + 4 * (t : ℝ)) / (2 : ℝ) ^ 309 := by
  unfold epsPairLeaf24
  rw [ite_eq_left ht]
  refine (min_le_right _ _).trans ?_
  have hc := choose_two_le_sq t
  have hb := b24_le_inv_p10_sub_one ht
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ 309 := by positivity
  have hinv : 1 / ((P24 : ℝ) ^ 10 - 1) ≤ 1 / (2 : ℝ) ^ 309 :=
    one_div_le_one_div_of_le hden1 (le_of_lt p24_pow10_lower)
  have h1 : (4 * (t.choose 2 : ℝ) + 4 * (t : ℝ)) * ((P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ))) ≤
      (2 * (t : ℝ) ^ 2 + 4 * (t : ℝ)) * (1 / (2 : ℝ) ^ 309) := by
    apply mul_le_mul (by linarith) (hb.trans hinv)
      (div_nonneg (by positivity) (le_of_lt (p24_denom_pos ht))) (by positivity)
  simpa [div_eq_mul_inv] using h1

theorem epsP2Coll24Real_le_simple {t : ℕ} (ht : t < P24 ^ 10) :
    epsP2Coll24Real t ≤ (7 * (t : ℝ) ^ 2 + 11 * (t : ℝ)) / (2 : ℝ) ^ 309 := by
  unfold epsP2Coll24Real epsP2Coll24
  rw [ite_eq_left ht]
  dsimp only
  rw [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
  refine (min_le_right _ _).trans ?_
  have hc := choose_two_le_sq t
  have hb := b24_le_inv_p10_sub_one ht
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ 309 := by positivity
  have hinv : 1 / ((P24 : ℝ) ^ 10 - 1) ≤ 1 / (2 : ℝ) ^ 309 :=
    one_div_le_one_div_of_le hden1 (le_of_lt p24_pow10_lower)
  have h1 : (13 * (t.choose 2 : ℝ) + 11 * (t : ℝ)) * ((P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ))) ≤
      (7 * (t : ℝ) ^ 2 + 11 * (t : ℝ)) * (1 / (2 : ℝ) ^ 309) := by
    have hch : (0 : ℝ) ≤ (t.choose 2 : ℝ) := Nat.cast_nonneg _
    apply mul_le_mul (by linarith) (hb.trans hinv)
      (div_nonneg (by positivity) (le_of_lt (p24_denom_pos ht))) (by positivity)
  simpa [div_eq_mul_inv] using h1

private theorem div_pow309_lt {x : ℝ} {k : ℕ} (hk : k ≤ 309) (hx : x < (2 : ℝ) ^ (309 - k)) :
    x / (2 : ℝ) ^ 309 < 1 / (2 : ℝ) ^ k := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hSplit : (2 : ℝ) ^ 309 = (2 : ℝ) ^ (309 - k) * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hSplit]
  exact mul_lt_mul_of_pos_right hx (by positivity)

private theorem bound_of_pow2_lt (a b : ℝ) (hb : 0 ≤ b) {e k : ℕ} (hk : k ≤ 309)
    (he : 2 * e ≤ 309 - k) (hcoeff : a + b < (2 : ℝ) ^ (309 - k - 2 * e)) :
    (a * ((2 ^ e : ℕ) : ℝ) ^ 2 + b * ((2 ^ e : ℕ) : ℝ)) / (2 : ℝ) ^ 309 < 1 / (2 : ℝ) ^ k := by
  push_cast
  apply div_pow309_lt hk
  have h1 : (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ e) ^ 2 := by
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    nlinarith
  have hsq : ((2 : ℝ) ^ e) ^ 2 = (2 : ℝ) ^ (2 * e) := by rw [← pow_mul]; ring_nf
  have h2 : a * ((2 : ℝ) ^ e) ^ 2 + b * (2 : ℝ) ^ e ≤ (a + b) * (2 : ℝ) ^ (2 * e) := by
    rw [hsq] at h1 ⊢
    nlinarith
  have h3 : (a + b) * (2 : ℝ) ^ (2 * e) < (2 : ℝ) ^ (309 - k - 2 * e) * (2 : ℝ) ^ (2 * e) :=
    mul_lt_mul_of_pos_right hcoeff (by positivity)
  have h4 : (2 : ℝ) ^ (309 - k - 2 * e) * (2 : ℝ) ^ (2 * e) = (2 : ℝ) ^ (309 - k) := by
    rw [← pow_add, Nat.sub_add_cancel he]
  linarith

/-- Exact numerical inequalities for `epsPairLeaf24` and `epsP2Coll24Real` at standard work
budgets `t = 400`, `2^64`, `2^96`, and `2^128` (proved symbolically with standard axioms only). -/
theorem epsPairLeaf24_numerical :
    epsPairLeaf24 400 < 1 / (2 : ℝ) ^ 290 ∧
    epsPairLeaf24 (2 ^ 64) < 1 / (2 : ℝ) ^ 178 ∧
    epsPairLeaf24 (2 ^ 96) < 1 / (2 : ℝ) ^ 114 ∧
    epsPairLeaf24 (2 ^ 128) < 1 / (2 : ℝ) ^ 50 ∧
    epsP2Coll24Real 400 < 1 / (2 : ℝ) ^ 288 ∧
    epsP2Coll24Real (2 ^ 64) < 1 / (2 : ℝ) ^ 176 ∧
    epsP2Coll24Real (2 ^ 96) < 1 / (2 : ℝ) ^ 112 ∧
    epsP2Coll24Real (2 ^ 128) < 1 / (2 : ℝ) ^ 48 := by
  have h400 : 400 < P24 ^ 10 := by unfold P24; norm_num
  have h64 : 2 ^ 64 < P24 ^ 10 := by unfold P24; norm_num
  have h96 : 2 ^ 96 < P24 ^ 10 := by unfold P24; norm_num
  have h128 : 2 ^ 128 < P24 ^ 10 := by unfold P24; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (epsPairLeaf24_le_simple h400).trans_lt (div_pow309_lt (by decide) (by norm_num))
  · exact (epsPairLeaf24_le_simple h64).trans_lt (bound_of_pow2_lt 2 4 (by norm_num) (e := 64) (k := 178) (by decide) (by decide) (by norm_num))
  · exact (epsPairLeaf24_le_simple h96).trans_lt (bound_of_pow2_lt 2 4 (by norm_num) (e := 96) (k := 114) (by decide) (by decide) (by norm_num))
  · exact (epsPairLeaf24_le_simple h128).trans_lt (bound_of_pow2_lt 2 4 (by norm_num) (e := 128) (k := 50) (by decide) (by decide) (by norm_num))
  · exact (epsP2Coll24Real_le_simple h400).trans_lt (div_pow309_lt (by decide) (by norm_num))
  · exact (epsP2Coll24Real_le_simple h64).trans_lt (bound_of_pow2_lt 7 11 (by norm_num) (e := 64) (k := 176) (by decide) (by decide) (by norm_num))
  · exact (epsP2Coll24Real_le_simple h96).trans_lt (bound_of_pow2_lt 7 11 (by norm_num) (e := 96) (k := 112) (by decide) (by decide) (by norm_num))
  · exact (epsP2Coll24Real_le_simple h128).trans_lt (bound_of_pow2_lt 7 11 (by norm_num) (e := 128) (k := 48) (by decide) (by decide) (by norm_num))

/-- Dominance by the standard 128-bit single-target work level `level t = min(1, t / 2^128)`:
for every work budget `t ≤ 2^128`, BOTH the witnessed-child `PairLeafCR` + `PairLeafZeroPreimage`
bound `epsPairLeaf24 t` AND the full 5-game Poseidon2-24 bound `epsP2Coll24Real t` sit far
below `level t`. -/
theorem epsP2Coll24Real_le_level {t : ℕ} (ht : t ≤ 2 ^ 128) :
    epsPairLeaf24 t ≤ level t ∧ epsP2Coll24Real t ≤ level t := by
  have hlt : t < P24 ^ 10 := lt_of_le_of_lt ht (by unfold P24; norm_num)
  have hP2 : epsP2Coll24Real t ≤ level t := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [epsP2Coll24Real, epsP2Coll24_zero, Rat.cast_zero, level, Nat.cast_zero, zero_div]
      norm_num
    · have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hle : (t : ℝ) ≤ (2 : ℝ) ^ 128 := by exact_mod_cast ht
      have hSimp := epsP2Coll24Real_le_simple hlt
      have hBound : (7 * (t : ℝ) ^ 2 + 11 * (t : ℝ)) / (2 : ℝ) ^ 309 ≤ (t : ℝ) / (2 : ℝ) ^ 128 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hSplit : (2 : ℝ) ^ 309 = (2 : ℝ) ^ 181 * (2 : ℝ) ^ 128 := by rw [← pow_add]
        have hCmp : 7 * (t : ℝ) + 11 ≤ (2 : ℝ) ^ 181 := by
          have h128 : (7 : ℝ) * (2 : ℝ) ^ 128 + 11 ≤ (2 : ℝ) ^ 181 := by
            have h181 : (2 : ℝ) ^ 181 = (2 : ℝ) ^ 53 * (2 : ℝ) ^ 128 := by rw [← pow_add]
            rw [h181]
            have h128pos : (1 : ℝ) ≤ (2 : ℝ) ^ 128 := one_le_pow₀ (by norm_num)
            have h53 : (18 : ℝ) ≤ (2 : ℝ) ^ 53 := by norm_num
            nlinarith
          linarith
        rw [hSplit]
        have hFactor : 7 * (t : ℝ) ^ 2 + 11 * (t : ℝ) = (t : ℝ) * (7 * (t : ℝ) + 11) := by ring
        rw [hFactor]
        have hmul : (t : ℝ) * (7 * (t : ℝ) + 11) ≤ (t : ℝ) * (2 : ℝ) ^ 181 :=
          mul_le_mul_of_nonneg_left hCmp (by linarith)
        have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 128)
        linarith
      have hLe1 : (t : ℝ) / (2 : ℝ) ^ 128 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hle
      unfold level
      rw [min_eq_right hLe1]
      exact hSimp.trans hBound
  exact ⟨(epsPairLeaf24_le_epsP2Coll24Real t).trans hP2, hP2⟩

/-! ## 2. Authenticated Ordered Note History Bridging `PhysicalHistoryW24` and `UtxoConservation24` -/

/-- Scale in base units (lamports for native SOL, `10^(decimals - 3)` raw token units for
legacy SPL) per Aspis value unit (`< 2^30`). -/
def VaultCustodySpec.unitScale {p : PK} : VaultCustodySpec p → ℕ
  | .native _ => NATIVE_SOL_UNIT
  | .spl _ _ _ sv _ => splUnitScale sv.decimals

/-- Chronological alignment between a physical execution event list `es : List Event`
(under `PhysicalHistoryW24`) and an authenticated ordered Option B3 ledger
`events : List LedgerEvent24` with extracted witnesses `extW : Nat → Option SpendWitness24`.

Specifically:
1. Every deposit and spend matches its base-unit total (`scale * totalDeposited24`,
   `scale * (totalWithdrawn24 + totalFees24)`), separating any genesis `reserve` funding.
2. Every `ASQ2` terminal spend's nullifier is injected into `logOf es`, so physical
   marker uniqueness (`PhysicalFundsW24.unique`) directly discharges `hNullifiersNodup`.
3. Every `ASQ2` terminal spend's `anchorRoot` equals the 8-lane super-tree `forestGlobalRoot`
   of a strictly earlier `.checkpoint` event whose leaves all came from strictly earlier
   `.deposit` or `.terminal` events (`hAuthenticAnchors`).
4. Every `ASQ2` terminal spend carries an extracted `SpendWitness24` satisfying
   `SpendRelation24` (`hSpendValid`, supplied outside `starkFailure`). -/
structure OrderedLedgerBridge (ops : HashOps24) (scale : ℕ)
    (es : List Event) (events : List LedgerEvent24)
    (extW : Nat → Option SpendWitness24) : Prop where
  /-- Incoming physical deposits equal `reserve + scale * totalDeposited24 events`. -/
  incomingEq : (es.map incoming).sum = (es.map reserve).sum + totalDeposited24 events * scale
  /-- Outgoing physical payouts (withdrawals + fees) equal `scale * (totalWithdrawn24 + totalFees24)`. -/
  outgoingEq : (es.map outgoing).sum = (totalWithdrawn24 events + totalFees24 events) * scale
  /-- Nullifier correspondence: distinct physical markers (`(logOf es).map ident` nodup)
  imply distinct chronological ledger nullifiers. -/
  nullifierInjective : ((logOf es).map ident).Nodup → (ledgerNullifiers24 events).Nodup
  /-- Every terminal spend references a strictly earlier authenticated checkpoint anchor. -/
  authenticAnchors : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves l →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf ops = some leaf
  /-- Every terminal spend has an extracted `SpendWitness24` satisfying `SpendRelation24`. -/
  spendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
    events[i]'hi = .terminal laneId pub →
    ∃ w, extW i = some w ∧ SpendRelation24 ops pub w

/-- **Unified Chronological UTXO Conservation and Physical Vault Solvency (D5, D6, D9)**:
for EITHER a native SOL vault OR a legacy SPL Token vault tracked across an arbitrary
`PhysicalHistoryW24` (all four width-24 Pool instructions, interleaved non-Pool roots,
fee preprocessing, and rollbacks), if the chronological ledger is aligned via
`OrderedLedgerBridge` and `¬ SeqPoseidon2Break24 ops events extW`, then:
1. Every spent input note was created at a strictly earlier deposit or spend
   (`spentNotes24 ≤ createdNotes24`);
2. Exact UTXO conservation holds (`totalDeposited24 = totalWithdrawn24 + totalFees24 + unspentValue24`);
3. No unearned ledger payout (`totalWithdrawn24 + totalFees24 ≤ totalDeposited24`);
4. **Physical vault solvency**: `cash v sInit + (es.map reserve).sum ≤ cash v sAfter`
   (and for zero genesis reserve, `cash v sInit ≤ cash v sAfter`: zero unearned physical
   native-SOL or legacy-SPL payout!). -/
theorem ordered_utxo_and_vault_conservation {p sys cb rb cl sInit sAfter es}
    {spec : VaultCustodySpec p} {ops : HashOps24}
    {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant sInit)
    (run : PhysicalHistoryW24 p sys spec cb cl sInit sAfter es)
    (bridge : OrderedLedgerBridge ops spec.unitScale es events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    spec.invariant sAfter ∧
    spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW ∧
    totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events ∧
    cash spec.toVault sInit + (es.map reserve).sum ≤ cash spec.toVault sAfter := by
  have hPhys := physical_custody_w24 sdk hValid hInv0 run
  have hHyp : LedgerHypotheses24 ops events extW :=
    ⟨bridge.spendValid, bridge.nullifierInjective hPhys.unique, bridge.authenticAnchors⟩
  have hSub := spentNotes_le_createdNotes_24 ops hHyp hNoBreak
  have hExact := utxo_conservation_exact_24 ops hHyp hNoBreak
  have hNoUn := no_unearned_payout_24 ops hHyp hNoBreak
  have hScaleLe : (totalWithdrawn24 events + totalFees24 events) * spec.unitScale ≤
      totalDeposited24 events * spec.unitScale :=
    Nat.mul_le_mul_right spec.unitScale hNoUn
  have hBal := hPhys.balanceLe
  rw [bridge.incomingEq, bridge.outgoingEq] at hBal
  exact ⟨hPhys.invariant, hSub, hExact, hNoUn, by omega⟩

/-- **Legacy SPL Ordered Note History and Solvency Corollary (D6 / D9)**:
for a clean legacy SPL vault starting with `SplVaultShape24` and zero genesis reserve,
chronological UTXO conservation and `cash ⟨sv.vaultKey, false⟩ sInit ≤ cash ⟨sv.vaultKey, false⟩ sAfter`
hold across arbitrary Pool and non-Pool transactions outside `SeqPoseidon2Break24`. -/
theorem ordered_spl_utxo_and_vault_conservation {p sys token incinerator cb rb cl sv initial sInit sAfter es}
    {ops : HashOps24} {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : SplVaultSpecValid24 p token sys incinerator sv)
    (hShape0 : SplVaultShape24 p token sys sv initial sInit)
    (run : PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl sInit sAfter es)
    (bridge : OrderedLedgerBridge ops (splUnitScale sv.decimals) es events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    SplVaultShape24 p token sys sv initial sAfter ∧
    spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW ∧
    cash ⟨sv.vaultKey, false⟩ sInit + (es.map reserve).sum ≤ cash ⟨sv.vaultKey, false⟩ sAfter := by
  have hRes := ordered_utxo_and_vault_conservation
    (spec := .spl token sys incinerator sv initial) sdk hValid hShape0 run bridge hNoBreak
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.2⟩

/-- **Native SOL Ordered Note History and Solvency Corollary (D5 / D9)**. -/
theorem ordered_native_utxo_and_vault_conservation {p sys cb rb cl vaultKey sInit sAfter es}
    {ops : HashOps24} {events : List LedgerEvent24} {extW : Nat → Option SpendWitness24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hOwn0 : (sInit vaultKey).copied_owner = p)
    (run : PhysicalHistoryW24 p sys (.native vaultKey) cb cl sInit sAfter es)
    (bridge : OrderedLedgerBridge ops NATIVE_SOL_UNIT es events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    (sAfter vaultKey).copied_owner = p ∧
    spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW ∧
    cash ⟨vaultKey, true⟩ sInit + (es.map reserve).sum ≤ cash ⟨vaultKey, true⟩ sAfter := by
  have hRes := ordered_utxo_and_vault_conservation
    (spec := .native vaultKey) sdk trivial hOwn0 run bridge hNoBreak
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.2⟩

/-! ## 3. Quantitative Probabilistic Reduction for `SeqPoseidon2Break24` -/

/-- Quantitative Option B3 width-24 Poseidon2 collision and pair-leaf zero-preimage bound
on a probability space `(Ω, law)` at external permutation budget `external` and ledger
transcript allowance `allowance`, matching `PROOF128.md` and `SENTINEL.md` §2.2. -/
def Poseidon2OptionB3Bound {Ω : Type} (law : PMF Ω) (ops : HashOps24)
    (events : Ω → List LedgerEvent24) (extW : Ω → Nat → Option SpendWitness24)
    (external allowance : ℕ) : Prop :=
  mass law (fun ω =>
    wins24 ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
      allowance (ledgerQueries24 ops (events ω) (extW ω))) ≤
  epsP2Coll24Real (external + allowance)

/-- Reducing `SeqPoseidon2Break24` (which includes witnessed-child `PairLeafCR24` and
`PairLeafZeroPreimage24` alongside owner, note, and internal node CR) to the quantitative
Option B3 Poseidon2-24 bound `epsP2Coll24Real (external + allowance)`. -/
theorem seqPoseidon2Break24_mass_le {Ω : Type} {law : PMF Ω} {ops : HashOps24}
    {events : Ω → List LedgerEvent24} {extW : Ω → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (hCharge : ∀ ω, charge24 (ledgerQueries24 ops (events ω) (extW ω)) ≤ allowance)
    (hBound : Poseidon2OptionB3Bound law ops events extW external allowance) :
    mass law (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24Real (external + allowance) := by
  refine le_trans (yes_pure_decide_le law _ _ ?_) hBound
  intro ω hBreak
  exact ⟨hCharge ω, seqPoseidon2Break24_imp_found24 ops (events ω) (extW ω) hBreak⟩

#print axioms epsPairLeaf24_nonneg
#print axioms epsPairLeaf24_le_epsP2Coll24Real
#print axioms epsPairLeaf24_le_simple
#print axioms epsP2Coll24Real_le_simple
#print axioms epsPairLeaf24_numerical
#print axioms epsP2Coll24Real_le_level
#print axioms ordered_utxo_and_vault_conservation
#print axioms ordered_spl_utxo_and_vault_conservation
#print axioms ordered_native_utxo_and_vault_conservation
#print axioms seqPoseidon2Break24_mass_le

end V2.Funds11

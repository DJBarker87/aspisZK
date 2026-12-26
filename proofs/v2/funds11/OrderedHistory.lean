import funds11.RuntimeLinks
import funds11.PoolOpsRef
import funds.UtxoConservation24
import compose.Security
import model.Bridge.Spend

/-!
# Authenticated Ordered Note History and Quantitative Option B3 Poseidon2 Bounds

Closes parity obligations D6 and D9 on `V2-PIN-5`:

1. **Derived `OrderedLedgerBridge` from Pool execution and verifier extraction**
   (`pool_verifier_request_payment_agree`, `plan_custody_transfers_w24_payout_eq`,
   `payout_and_nullifier_of_authorised`, `spendRelation_of_extracted`,
   `AuthenticatedHistoryW24`, `orderedLedgerBridge_of_authenticated`):
   derives all five fields of `OrderedLedgerBridge` (`incomingEq`, `outgoingEq`,
   `nullifierInjective`, `authenticAnchors`, and `spendValid`) directly from the
   translated Pool instructions (`AS2I`, `AS2D`, `AS2C`, `ASQ2`, `plan_custody_transfers_w24`,
   `PairForestTerminalRequest24.decode`, `encode_digest24_canonical`), verifier adapter
   (`build_stmt_boxed_w24`, `StatementMatch`), and STARK witness extraction (`E.extracted`,
   `D1AirRelation`, `V2Model.Bridge.readRows_valid`) rather than taking them as caller-supplied
   hypotheses.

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
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace V2.Funds11

open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Compose V2.Campaign V2.SimSound
open V2Model V2Model.Bridge
open V2.Funds11.Poseidon24Ref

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

/-- Symbolic lower bound `1 / 2^160 ≤ epsP2Coll24Real (2^96)` (standard axioms only, no huge
numeral expansion): `C(2^96, 2) ≥ 2^190` and `P24^10 < 2^310`, so `epsP2Coll24Real (2^96) ≥ 2^-120 > 2^-160`. -/
theorem inv_pow160_le_epsP2Coll24Real_2_96 :
    1 / (2 : ℝ) ^ 160 ≤ epsP2Coll24Real (2 ^ 96) := by
  have h96 : 2 ^ 96 < P24 ^ 10 := by unfold P24; norm_num
  unfold epsP2Coll24Real epsP2Coll24
  rw [ite_eq_left h96]
  dsimp only
  rw [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
  apply le_min
  · norm_num
  · have hP24Pos : (0 : ℝ) < (P24 : ℝ) := by unfold P24; norm_num
    have hP24Lt : (P24 : ℝ) < (2 : ℝ) ^ 31 := by unfold P24; norm_num
    have hP10Lt : (P24 : ℝ) ^ 10 < (2 : ℝ) ^ 310 := by
      calc (P24 : ℝ) ^ 10 < ((2 : ℝ) ^ 31) ^ 10 := pow_lt_pow_left₀ hP24Lt (le_of_lt hP24Pos) (by decide)
        _ = (2 : ℝ) ^ 310 := by rw [← pow_mul]
    have hDenPos : (0 : ℝ) < (P24 : ℝ) ^ 24 - ((2 ^ 96 : ℕ) : ℝ) := p24_denom_pos h96
    have hDenLe : (P24 : ℝ) ^ 24 - ((2 ^ 96 : ℕ) : ℝ) ≤ (P24 : ℝ) ^ 24 :=
      sub_le_self _ (Nat.cast_nonneg _)
    have hFrac1 : (P24 : ℝ) ^ 14 / (P24 : ℝ) ^ 24 ≤ (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - ((2 ^ 96 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hDenPos hDenLe
    have hFracEq : (P24 : ℝ) ^ 14 / (P24 : ℝ) ^ 24 = 1 / (P24 : ℝ) ^ 10 := by
      have hSplit : (P24 : ℝ) ^ 24 = (P24 : ℝ) ^ 14 * (P24 : ℝ) ^ 10 := by rw [← pow_add]
      rw [hSplit, div_mul_eq_div_div, div_self (by positivity)]
    have hFrac2 : 1 / (2 : ℝ) ^ 310 ≤ 1 / (P24 : ℝ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) (le_of_lt hP10Lt)
    have hFrac : 1 / (2 : ℝ) ^ 310 ≤ (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - ((2 ^ 96 : ℕ) : ℝ)) :=
      (hFrac2.trans hFracEq.symm.le).trans hFrac1
    have hChNat : 2 ^ 190 ≤ (2 ^ 96).choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ^ 96 = 2 * 2 ^ 95 := by rw [pow_succ']
      have h2 : 2 ^ 95 ≤ 2 ^ 96 - 1 := by
        have : 1 ≤ 2 ^ 95 := Nat.one_le_two_pow
        omega
      have h3 : 2 ^ 190 = 2 ^ 95 * 2 ^ 95 := by rw [← pow_add]
      rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), h3]
      exact Nat.mul_le_mul_left (2 ^ 95) h2
    have hChR : (2 : ℝ) ^ 190 ≤ ((2 ^ 96).choose 2 : ℝ) := by exact_mod_cast hChNat
    have hNum : (2 : ℝ) ^ 190 ≤ 13 * ((2 ^ 96).choose 2 : ℝ) + 11 * ((2 ^ 96 : ℕ) : ℝ) := by
      have h296 : (0 : ℝ) ≤ ((2 ^ 96 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hProd : (2 : ℝ) ^ 190 * (1 / (2 : ℝ) ^ 310) ≤
        (13 * ((2 ^ 96).choose 2 : ℝ) + 11 * ((2 ^ 96 : ℕ) : ℝ)) *
          ((P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - ((2 ^ 96 : ℕ) : ℝ))) :=
      mul_le_mul hNum hFrac (by positivity) (by positivity)
    have h120 : 1 / (2 : ℝ) ^ 160 ≤ (2 : ℝ) ^ 190 * (1 / (2 : ℝ) ^ 310) := by
      have hSplit : (2 : ℝ) ^ 310 = (2 : ℝ) ^ 190 * (2 : ℝ) ^ 120 := by rw [← pow_add]
      rw [hSplit, mul_one_div, div_mul_eq_div_div, div_self (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide))
    exact h120.trans hProd

/-- AUDITFIX F2: the symbolic lower bound `1 / 2^160 ≤ epsP2Coll24Real t` holds for every
budget `t ≥ 2^96` (generalises `inv_pow160_le_epsP2Coll24Real_2_96`, same proof with `t` for
`2^96`; for `t ≥ P24^10` the bound is `1`). Used only by the non-vacuity satisfier of the
restated game `Poseidon2OptionB3Game`. -/
theorem inv_pow160_le_epsP2Coll24Real_of_ge {t : ℕ} (ht : 2 ^ 96 ≤ t) :
    1 / (2 : ℝ) ^ 160 ≤ epsP2Coll24Real t := by
  by_cases hlt : t < P24 ^ 10
  · unfold epsP2Coll24Real epsP2Coll24
    rw [ite_eq_left hlt]
    dsimp only
    rw [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
    apply le_min
    · norm_num
    · have hP24Pos : (0 : ℝ) < (P24 : ℝ) := by unfold P24; norm_num
      have hP24Lt : (P24 : ℝ) < (2 : ℝ) ^ 31 := by unfold P24; norm_num
      have hP10Lt : (P24 : ℝ) ^ 10 < (2 : ℝ) ^ 310 := by
        calc (P24 : ℝ) ^ 10 < ((2 : ℝ) ^ 31) ^ 10 :=
              pow_lt_pow_left₀ hP24Lt (le_of_lt hP24Pos) (by decide)
          _ = (2 : ℝ) ^ 310 := by rw [← pow_mul]
      have hDenPos : (0 : ℝ) < (P24 : ℝ) ^ 24 - (t : ℝ) := p24_denom_pos hlt
      have hDenLe : (P24 : ℝ) ^ 24 - (t : ℝ) ≤ (P24 : ℝ) ^ 24 :=
        sub_le_self _ (Nat.cast_nonneg _)
      have hFrac1 : (P24 : ℝ) ^ 14 / (P24 : ℝ) ^ 24 ≤
          (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hDenPos hDenLe
      have hFracEq : (P24 : ℝ) ^ 14 / (P24 : ℝ) ^ 24 = 1 / (P24 : ℝ) ^ 10 := by
        have hSplit : (P24 : ℝ) ^ 24 = (P24 : ℝ) ^ 14 * (P24 : ℝ) ^ 10 := by rw [← pow_add]
        rw [hSplit, div_mul_eq_div_div, div_self (by positivity)]
      have hFrac2 : 1 / (2 : ℝ) ^ 310 ≤ 1 / (P24 : ℝ) ^ 10 :=
        one_div_le_one_div_of_le (by positivity) (le_of_lt hP10Lt)
      have hFrac : 1 / (2 : ℝ) ^ 310 ≤ (P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ)) :=
        (hFrac2.trans hFracEq.symm.le).trans hFrac1
      have hChNat96 : 2 ^ 190 ≤ (2 ^ 96).choose 2 := by
        rw [Nat.choose_two_right]
        have h1 : 2 ^ 96 = 2 * 2 ^ 95 := by rw [pow_succ']
        have h2 : 2 ^ 95 ≤ 2 ^ 96 - 1 := by
          have : 1 ≤ 2 ^ 95 := Nat.one_le_two_pow
          omega
        have h3 : 2 ^ 190 = 2 ^ 95 * 2 ^ 95 := by rw [← pow_add]
        rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), h3]
        exact Nat.mul_le_mul_left (2 ^ 95) h2
      have hChNat : 2 ^ 190 ≤ t.choose 2 := hChNat96.trans (Nat.choose_le_choose 2 ht)
      have hChR : (2 : ℝ) ^ 190 ≤ (t.choose 2 : ℝ) := by exact_mod_cast hChNat
      have hNum : (2 : ℝ) ^ 190 ≤ 13 * (t.choose 2 : ℝ) + 11 * (t : ℝ) := by
        have h296 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        linarith
      have hProd : (2 : ℝ) ^ 190 * (1 / (2 : ℝ) ^ 310) ≤
          (13 * (t.choose 2 : ℝ) + 11 * (t : ℝ)) *
            ((P24 : ℝ) ^ 14 / ((P24 : ℝ) ^ 24 - (t : ℝ))) :=
        mul_le_mul hNum hFrac (by positivity) (by positivity)
      have h120 : 1 / (2 : ℝ) ^ 160 ≤ (2 : ℝ) ^ 190 * (1 / (2 : ℝ) ^ 310) := by
        have hSplit : (2 : ℝ) ^ 310 = (2 : ℝ) ^ 190 * (2 : ℝ) ^ 120 := by rw [← pow_add]
        rw [hSplit, mul_one_div, div_mul_eq_div_div, div_self (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by decide))
      exact h120.trans hProd
  · unfold epsP2Coll24Real epsP2Coll24
    rw [if_neg hlt]
    norm_num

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
    (hMint0 : SplMintDecimalsAt24 token sv initial sInit)
    (run : PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl sInit sAfter es)
    (bridge : OrderedLedgerBridge ops (splUnitScale sv.decimals) es events extW)
    (hNoBreak : ¬ SeqPoseidon2Break24 ops events extW) :
    SplVaultShape24 p token sys sv initial sAfter ∧
    spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events + unspentValue24 ops events extW ∧
    cash ⟨sv.vaultKey, false⟩ sInit + (es.map reserve).sum ≤ cash ⟨sv.vaultKey, false⟩ sAfter := by
  have hRes := ordered_utxo_and_vault_conservation
    (spec := .spl token sys incinerator sv initial) sdk hValid ⟨hShape0, hMint0⟩ run bridge hNoBreak
  exact ⟨hRes.1.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.2⟩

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

/-! ### AUDITFIX F2: the Poseidon2 assumption as a game with a work meter

`Poseidon2OptionB3Bound law ops events extW external allowance` above is a bound on the
probability of an event under one given law (for the experiment, `E.law`). Taken as a premise of
`chronoFailure_mass_le`, the third term `epsP2Coll24Real (external + allowance)` of
`chronoConservation` was the premise itself: nothing connected `external` to any work done in the
experiment, and nothing quantified over adversaries.

`Poseidon2OptionB3Game meter ops` has the form of `V2.Redirect2.OwnerNfPre` and
`V2.Redirect2.NullifierCR` (`redirect2/OwnerGame.lean`): for every probability space, every ledger
algorithm `(events, extW)` on it and every work bound `t` that the meter `meter` accepts, the
probability that the algorithm's ledger transcript wins the Option B3 game within `t`
permutation evaluations is at most `epsP2Coll24Real t`. The meter is abstract (as `Meter` is in
`OwnerGame.lean`): which algorithms it accepts is exactly the premise `ledgerWithin` of the
experiment (field `paid` of `OrderedNoteContext`). The bound `epsP2Coll24Real` is the generic
ideal-permutation capacity extrapolation named in `PROOF128.md`; that extrapolation remains an
assumed named hypothesis, as in `OwnerNfPre`. -/

/-- Abstract work meter for ledger algorithms: `meter Ω law events extW cost` judges that
the algorithm `(events, extW)` on `(Ω, law)` performs at most `cost ω` permutation evaluations
(external to the transcript charge) on outcome `ω`. -/
abbrev LedgerMeter : Type 1 :=
  ∀ (Ω : Type), PMF Ω → (Ω → List LedgerEvent24) → (Ω → Nat → Option SpendWitness24) →
    (Ω → ℕ) → Prop

/-- The meter accepts the algorithm with every per-outcome cost at most `t`. -/
def ledgerWithin (meter : LedgerMeter) {Ω : Type} (law : PMF Ω)
    (events : Ω → List LedgerEvent24) (extW : Ω → Nat → Option SpendWitness24) (t : ℕ) : Prop :=
  ∃ cost, meter Ω law events extW cost ∧ ∀ ω, cost ω ≤ t

/-- **Option B3 Poseidon2-24 collision / zero-preimage game with a work meter.** For every
probability space, ledger algorithm and work bound `t` accepted by `meter`, the transcript wins
within `t` evaluations with probability at most `epsP2Coll24Real t`. -/
def Poseidon2OptionB3Game (meter : LedgerMeter) (ops : HashOps24) : Prop :=
  ∀ (Ω : Type) (law : PMF Ω) (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24) (t : ℕ),
    ledgerWithin meter law events extW t →
    mass law (fun ω =>
      wins24 ops.ownerKey (NotePreimage24.commit ops)
        (fun p => ops.nodeCompress p.1 p.2)
        (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
        t (ledgerQueries24 ops (events ω) (extW ω))) ≤
    epsP2Coll24Real t

/-- The derived on-law bound: the old premise `Poseidon2OptionB3Bound` follows from the game and
the meter judgment for the law in question. -/
theorem Poseidon2OptionB3Game.bound {meter : LedgerMeter} {ops : HashOps24}
    (G : Poseidon2OptionB3Game meter ops) {Ω : Type} {law : PMF Ω}
    {events : Ω → List LedgerEvent24} {extW : Ω → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (paid : ledgerWithin meter law events extW (external + allowance)) :
    Poseidon2OptionB3Bound law ops events extW external allowance := by
  unfold Poseidon2OptionB3Bound
  refine le_trans (yes_pure_decide_le law _ _ ?_) (G Ω law events extW _ paid)
  intro ω hw
  exact ⟨le_trans hw.1 (Nat.le_add_left _ _), hw.2⟩

/-- Reducing `SeqPoseidon2Break24` to the game: with the transcript charge within `allowance`
and the experiment's meter judgment at `external + allowance`, the break probability is at most
`epsP2Coll24Real (external + allowance)`. Replaces `seqPoseidon2Break24_mass_le`'s premise
`Poseidon2OptionB3Bound` by the game plus `ledgerWithin`. -/
theorem seqPoseidon2Break24_mass_le_game {Ω : Type} {law : PMF Ω} {ops : HashOps24}
    {events : Ω → List LedgerEvent24} {extW : Ω → Nat → Option SpendWitness24}
    {external allowance : ℕ} {meter : LedgerMeter}
    (hCharge : ∀ ω, charge24 (ledgerQueries24 ops (events ω) (extW ω)) ≤ allowance)
    (G : Poseidon2OptionB3Game meter ops)
    (paid : ledgerWithin meter law events extW (external + allowance)) :
    mass law (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24Real (external + allowance) :=
  seqPoseidon2Break24_mass_le hCharge (G.bound paid)

/-! ## 4. Cross-Crate Pool/Verifier Payment, Payout, Nullifier, and Extraction Derivations -/

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let x ← m; f x) = Result.ok b) : ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
  cases hm : m.match with
  | ok a =>
    have hm' : m = .ok a := Result.match.isOk.mp hm
    exact ⟨a, hm', by rw [hm', Aeneas.Std.bind_ok] at h; exact h⟩
  | vis e k =>
    have hm' : m = .vis e k := Result.match.isVis.mp hm
    rw [hm', Aeneas.Std.bind_vis] at h; simp at h
  | div =>
    have hm' : m = .div := Result.match.isDiv.mp hm
    rw [hm', Aeneas.Std.bind_div] at h; simp at h

private theorem ok_err_ne_ok {α ε : Type} {e : ε} {a : α}
    (h : (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) =
      Result.ok (core.result.Result.Ok a)) : False := by
  have hEq := Result.ok_injective h
  cases hEq

private theorem from_residual_ne_ok {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst (.Err e) ≠
      Result.ok (core.result.Result.Ok a) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  intro h
  obtain ⟨_, _, h2⟩ := bind_ok_inv h
  exact ok_err_ne_ok h2

private theorem try_branch_cases {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = core.result.Result.Ok a ∧ cf = core.ops.control_flow.ControlFlow.Continue a) ∨
    (∃ err, r = core.result.Result.Err err ∧
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err)) := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨err, rfl, (Result.ok_injective h).symm⟩

macro "stepTry" h:ident val:ident hOk:ident : tactic => `(tactic| (
  obtain ⟨cf__, hBr__, $h:ident⟩ := bind_ok_inv $h:ident
  rcases try_branch_cases hBr__ with ⟨$val:ident, $hOk:ident, hCf__⟩ | ⟨err__, _, hCf__⟩
  swap
  · rw [hCf__] at $h:ident
    dsimp only at $h:ident
    exact False.elim (from_residual_ne_ok _ err__ _ $h:ident)
  rw [hCf__] at $h:ident
  dsimp only at $h:ident))

macro "stepErrIf" h:ident : tactic => `(tactic| (
  split at $h:ident
  · obtain ⟨pe__, _, $h:ident⟩ := bind_ok_inv $h:ident
    exact False.elim (ok_err_ne_ok $h:ident)
  · dsimp only at $h:ident))

private theorem map_err_ok_of_try {α ε₁ ε₂ F : Type}
    {inst : core.ops.function.FnOnce F ε₁ ε₂} {f : F}
    {r : core.result.Result α ε₁} {a : α}
    (h : core.result.Result.map_err inst r f = Result.ok (core.result.Result.Ok a)) :
    r = .Ok a := by
  cases r with
  | Ok x =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h2)

/-- Unfolding `AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24`: the statement's payment
equals `req.payment` identically. -/
theorem build_stmt_boxed_w24_payment
    {poolKey masterKey : solana_pubkey.Pubkey}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {dom : Array U8 32#usize}
    {laneAcct : AspisV2.solana_account_info.AccountInfo}
    {sLane sBuf : Slice U8}
    {stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    {seq : U64}
    (h : AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 poolKey req masterKey dom
      laneAcct sLane sBuf = .ok (.Ok (stmt, seq))) :
    stmt.payment = req.payment := by
  unfold AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  stepTry h val _h1
  obtain ⟨r1, _, h⟩ := bind_ok_inv h
  stepTry h val1 _h2
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · exact False.elim (ok_err_ne_ok h)
  · obtain ⟨o, _, h⟩ := bind_ok_inv h
    obtain ⟨b, _, h⟩ := bind_ok_inv h
    split at h
    · exact False.elim (ok_err_ne_ok h)
    · obtain ⟨a, _, h⟩ := bind_ok_inv h
      have hEq := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))
      rw [← hEq.1]

/-- Pure cross-crate equality of `decode_digest24_canonical` between `AspisV2Pool` and
`AspisV2` (zero external axioms). -/
theorem decode_digest24_canonical_pool_eq_verifier (b : Array U8 40#usize) :
    AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical b =
      AspisV2.aspis_statement.poseidon24.decode_digest24_canonical b := by
  unfold AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical
    AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical_loop
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop
  have hZero : (AspisV2Pool.aspis_core.field.M31.ZERO : U32) =
      (AspisV2.aspis_core.field.M31.ZERO : U32) := by
    unfold AspisV2Pool.aspis_core.field.M31.ZERO AspisV2.aspis_core.field.M31.ZERO
    rfl
  change loop _ (Array.repeat 10#usize (AspisV2Pool.aspis_core.field.M31.ZERO : U32), 0#usize) =
    loop _ (Array.repeat 10#usize (AspisV2.aspis_core.field.M31.ZERO : U32), 0#usize)
  rw [hZero]
  congr 1
  funext ⟨out, i⟩
  unfold AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical_loop.body
    AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop.body
    AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
    AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
    AspisV2Pool.aspis_core.field.P AspisV2.aspis_core.field.P
  rfl

/-- Fieldwise agreement between `AspisV2Pool` and `AspisV2` decoded `PaymentPublic24` values. -/
def PaymentFieldsAgree
    (pP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24)
    (pV : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24) : Prop :=
  match pP, pV with
  | .PrivateTransfer a, .PrivateTransfer b =>
      a.asset_id = b.asset_id ∧ a.fee_amount = b.fee_amount ∧
      a.anchor_root = b.anchor_root ∧ a.nullifier = b.nullifier ∧
      a.recipient_commitment = b.recipient_commitment ∧ a.change_commitment = b.change_commitment
  | .Withdrawal a, .Withdrawal b =>
      a.asset_id = b.asset_id ∧ a.fee_amount = b.fee_amount ∧ a.amount = b.amount ∧
      a.anchor_root = b.anchor_root ∧ a.nullifier = b.nullifier ∧
      a.change_commitment = b.change_commitment
  | _, _ => False

/-- Pure cross-crate agreement of `PaymentPublic24.decode` between `AspisV2Pool` and
`AspisV2` on identical input bytes (zero external axioms). -/
theorem pool_verifier_payment_decode_agree {bytes : Slice U8}
    {pP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24}
    {pV : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode bytes = .ok (.Ok pP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode bytes = .ok (.Ok pV)) :
    PaymentFieldsAgree pP pV := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode at hV
  dsimp only at hP hV
  split at hP
  · exact False.elim (ok_err_ne_ok hP)
  · split at hV
    · exact False.elim (ok_err_ne_ok hV)
    · -- pool (8..40)
      obtain ⟨s1, hs1P, hP⟩ := bind_ok_inv hP; obtain ⟨s1', hs1V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs1P.symm.trans hs1V)
      obtain ⟨r, hrP, hP⟩ := bind_ok_inv hP; obtain ⟨r', hrV, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hrP.symm.trans hrV)
      obtain ⟨r1, hr1P, hP⟩ := bind_ok_inv hP; stepTry hP val hvalP
      obtain ⟨r1', hr1V, hV⟩ := bind_ok_inv hV; stepTry hV val' hvalV
      -- domain (40..72)
      obtain ⟨s2, hs2P, hP⟩ := bind_ok_inv hP; obtain ⟨s2', hs2V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs2P.symm.trans hs2V)
      obtain ⟨r2, hr2P, hP⟩ := bind_ok_inv hP; obtain ⟨r2', hr2V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr2P.symm.trans hr2V)
      obtain ⟨r3, _, hP⟩ := bind_ok_inv hP; stepTry hP val1 _hval1P
      obtain ⟨r3', _, hV⟩ := bind_ok_inv hV; stepTry hV val1' _hval1V
      -- anchor_sequence (72..80)
      obtain ⟨s3, hs3P, hP⟩ := bind_ok_inv hP; obtain ⟨s3', hs3V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs3P.symm.trans hs3V)
      obtain ⟨r4, hr4P, hP⟩ := bind_ok_inv hP; obtain ⟨r4', hr4V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr4P.symm.trans hr4V)
      obtain ⟨r5, _, hP⟩ := bind_ok_inv hP; stepTry hP val2 _hval2P
      obtain ⟨r5', _, hV⟩ := bind_ok_inv hV; stepTry hV val2' _hval2V
      obtain ⟨aseq, _, hP⟩ := bind_ok_inv hP; obtain ⟨aseq', _, hV⟩ := bind_ok_inv hV
      -- asset_id (80..84)
      obtain ⟨s4, hs4P, hP⟩ := bind_ok_inv hP; obtain ⟨s4', hs4V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs4P.symm.trans hs4V)
      obtain ⟨r6, hr6P, hP⟩ := bind_ok_inv hP; obtain ⟨r6', hr6V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr6P.symm.trans hr6V)
      obtain ⟨r7, hr7P, hP⟩ := bind_ok_inv hP; stepTry hP val3 hval3P
      obtain ⟨r7', hr7V, hV⟩ := bind_ok_inv hV; stepTry hV val3' hval3V
      have hVal3Eq : val3 = val3' := by
        have h1 := map_err_ok_of_try (hval3P ▸ hr7P)
        have h2 := map_err_ok_of_try (hval3V ▸ hr7V)
        exact core.result.Result.Ok.inj (h1.symm.trans h2)
      subst hVal3Eq
      obtain ⟨assetP, haP, hP⟩ := bind_ok_inv hP; obtain ⟨assetV, haV, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (haP.symm.trans haV)
      split at hP
      · exact False.elim (ok_err_ne_ok hP)
      split at hV
      · exact False.elim (ok_err_ne_ok hV)
      -- anchor_root (84..124)
      obtain ⟨s5, hs5P, hP⟩ := bind_ok_inv hP; obtain ⟨s5', hs5V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs5P.symm.trans hs5V)
      obtain ⟨r8, hr8P, hP⟩ := bind_ok_inv hP; obtain ⟨r8', hr8V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr8P.symm.trans hr8V)
      obtain ⟨r9, hr9P, hP⟩ := bind_ok_inv hP; stepTry hP val4 hval4P
      obtain ⟨r9', hr9V, hV⟩ := bind_ok_inv hV; stepTry hV val4' hval4V
      have hVal4Eq : val4 = val4' := by
        have h1 := map_err_ok_of_try (hval4P ▸ hr9P)
        have h2 := map_err_ok_of_try (hval4V ▸ hr9V)
        exact core.result.Result.Ok.inj (h1.symm.trans h2)
      subst hVal4Eq
      obtain ⟨r10, hr10P, hP⟩ := bind_ok_inv hP; stepTry hP val5 hval5P
      obtain ⟨r10', hr10V, hV⟩ := bind_ok_inv hV; stepTry hV val5' hval5V
      rw [decode_digest24_canonical_pool_eq_verifier] at hr10P
      cases Result.ok_injective (hr10P.symm.trans hr10V)
      cases core.result.Result.Ok.inj (hval5P.symm.trans hval5V)
      -- nullifier (124..164)
      obtain ⟨s6, hs6P, hP⟩ := bind_ok_inv hP; obtain ⟨s6', hs6V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs6P.symm.trans hs6V)
      obtain ⟨r11, hr11P, hP⟩ := bind_ok_inv hP; obtain ⟨r11', hr11V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr11P.symm.trans hr11V)
      obtain ⟨r12, hr12P, hP⟩ := bind_ok_inv hP; stepTry hP val6 hval6P
      obtain ⟨r12', hr12V, hV⟩ := bind_ok_inv hV; stepTry hV val6' hval6V
      have hVal6Eq : val6 = val6' := by
        have h1 := map_err_ok_of_try (hval6P ▸ hr12P)
        have h2 := map_err_ok_of_try (hval6V ▸ hr12V)
        exact core.result.Result.Ok.inj (h1.symm.trans h2)
      subst hVal6Eq
      obtain ⟨r13, hr13P, hP⟩ := bind_ok_inv hP; stepTry hP val7 hval7P
      obtain ⟨r13', hr13V, hV⟩ := bind_ok_inv hV; stepTry hV val7' hval7V
      rw [decode_digest24_canonical_pool_eq_verifier] at hr13P
      cases Result.ok_injective (hr13P.symm.trans hr13V)
      cases core.result.Result.Ok.inj (hval7P.symm.trans hval7V)
      -- change_commitment (204..244)
      obtain ⟨s7, hs7P, hP⟩ := bind_ok_inv hP; obtain ⟨s7', hs7V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs7P.symm.trans hs7V)
      obtain ⟨r14, hr14P, hP⟩ := bind_ok_inv hP; obtain ⟨r14', hr14V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr14P.symm.trans hr14V)
      obtain ⟨r15, hr15P, hP⟩ := bind_ok_inv hP; stepTry hP val8 hval8P
      obtain ⟨r15', hr15V, hV⟩ := bind_ok_inv hV; stepTry hV val8' hval8V
      have hVal8Eq : val8 = val8' := by
        have h1 := map_err_ok_of_try (hval8P ▸ hr15P)
        have h2 := map_err_ok_of_try (hval8V ▸ hr15V)
        exact core.result.Result.Ok.inj (h1.symm.trans h2)
      subst hVal8Eq
      obtain ⟨r16, hr16P, hP⟩ := bind_ok_inv hP; stepTry hP val9 hval9P
      obtain ⟨r16', hr16V, hV⟩ := bind_ok_inv hV; stepTry hV val9' hval9V
      rw [decode_digest24_canonical_pool_eq_verifier] at hr16P
      cases Result.ok_injective (hr16P.symm.trans hr16V)
      cases core.result.Result.Ok.inj (hval9P.symm.trans hval9V)
      -- fee_amount (244..248)
      obtain ⟨s8, hs8P, hP⟩ := bind_ok_inv hP; obtain ⟨s8', hs8V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs8P.symm.trans hs8V)
      obtain ⟨r17, hr17P, hP⟩ := bind_ok_inv hP; obtain ⟨r17', hr17V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hr17P.symm.trans hr17V)
      obtain ⟨r18, hr18P, hP⟩ := bind_ok_inv hP; stepTry hP val10 hval10P
      obtain ⟨r18', hr18V, hV⟩ := bind_ok_inv hV; stepTry hV val10' hval10V
      have hVal10Eq : val10 = val10' := by
        have h1 := map_err_ok_of_try (hval10P ▸ hr18P)
        have h2 := map_err_ok_of_try (hval10V ▸ hr18V)
        exact core.result.Result.Ok.inj (h1.symm.trans h2)
      subst hVal10Eq
      obtain ⟨feeP, hfP, hP⟩ := bind_ok_inv hP; obtain ⟨feeV, hfV, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hfP.symm.trans hfV)
      -- fee_payout_token_account (248..280) & delivery_digest (280..312)
      obtain ⟨s9, _, hP⟩ := bind_ok_inv hP; obtain ⟨s9', _, hV⟩ := bind_ok_inv hV
      obtain ⟨r19, _, hP⟩ := bind_ok_inv hP; obtain ⟨r19', _, hV⟩ := bind_ok_inv hV
      obtain ⟨r20, _, hP⟩ := bind_ok_inv hP; stepTry hP val11 _hval11P
      obtain ⟨r20', _, hV⟩ := bind_ok_inv hV; stepTry hV val11' _hval11V
      obtain ⟨s10, _, hP⟩ := bind_ok_inv hP; obtain ⟨s10', _, hV⟩ := bind_ok_inv hV
      obtain ⟨r21, _, hP⟩ := bind_ok_inv hP; obtain ⟨r21', _, hV⟩ := bind_ok_inv hV
      obtain ⟨r22, _, hP⟩ := bind_ok_inv hP; stepTry hP val12 _hval12P
      obtain ⟨r22', _, hV⟩ := bind_ok_inv hV; stepTry hV val12' _hval12V
      -- expiry_slot (312..316), read after the delivery digest on PIN-6
      obtain ⟨sE, _, hP⟩ := bind_ok_inv hP; obtain ⟨sE', _, hV⟩ := bind_ok_inv hV
      obtain ⟨rE, _, hP⟩ := bind_ok_inv hP; obtain ⟨rE', _, hV⟩ := bind_ok_inv hV
      obtain ⟨rE2, _, hP⟩ := bind_ok_inv hP; stepTry hP valE _hvalEP
      obtain ⟨rE2', _, hV⟩ := bind_ok_inv hV; stepTry hV valE' _hvalEV
      obtain ⟨expP, _, hP⟩ := bind_ok_inv hP; obtain ⟨expV, _, hV⟩ := bind_ok_inv hV
      -- magic (0..8)
      obtain ⟨s11, hs11P, hP⟩ := bind_ok_inv hP; obtain ⟨s11', hs11V, hV⟩ := bind_ok_inv hV
      cases Result.ok_injective (hs11P.symm.trans hs11V)
      obtain ⟨b1, hb1P, hP⟩ := bind_ok_inv hP; obtain ⟨b1', hb1V, hV⟩ := bind_ok_inv hV
      have hMagicT : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 =
          AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 := by
        unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24
          AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24
        rfl
      rw [hMagicT] at hb1P
      cases Result.ok_injective (hb1P.symm.trans hb1V)
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hP hV
        obtain ⟨s12, hs12P, hP⟩ := bind_ok_inv hP; obtain ⟨s12', hs12V, hV⟩ := bind_ok_inv hV
        cases Result.ok_injective (hs12P.symm.trans hs12V)
        obtain ⟨r23, hr23P, hP⟩ := bind_ok_inv hP; obtain ⟨r23', hr23V, hV⟩ := bind_ok_inv hV
        cases Result.ok_injective (hr23P.symm.trans hr23V)
        obtain ⟨r24, hr24P, hP⟩ := bind_ok_inv hP; stepTry hP val13 hval13P
        obtain ⟨r24', hr24V, hV⟩ := bind_ok_inv hV; stepTry hV val13' hval13V
        have hVal13Eq : val13 = val13' := by
          have h1 := map_err_ok_of_try (hval13P ▸ hr24P)
          have h2 := map_err_ok_of_try (hval13V ▸ hr24V)
          exact core.result.Result.Ok.inj (h1.symm.trans h2)
        subst hVal13Eq
        obtain ⟨r25, hr25P, hP⟩ := bind_ok_inv hP; stepTry hP val14 hval14P
        obtain ⟨r25', hr25V, hV⟩ := bind_ok_inv hV; stepTry hV val14' hval14V
        rw [decode_digest24_canonical_pool_eq_verifier] at hr25P
        cases Result.ok_injective (hr25P.symm.trans hr25V)
        cases core.result.Result.Ok.inj (hval14P.symm.trans hval14V)
        obtain ⟨r26, _, hP⟩ := bind_ok_inv hP; stepTry hP _v26P _hv26P
        obtain ⟨r26', _, hV⟩ := bind_ok_inv hV; stepTry hV _v26V _hv26V
        cases core.result.Result.Ok.inj (Result.ok_injective hP)
        cases core.result.Result.Ok.inj (Result.ok_injective hV)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hP hV
        obtain ⟨b2, hb2P, hP⟩ := bind_ok_inv hP; obtain ⟨b2', hb2V, hV⟩ := bind_ok_inv hV
        have hMagicW : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 =
            AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 := by
          unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24
            AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24
          rfl
        rw [hMagicW] at hb2P
        cases Result.ok_injective (hb2P.symm.trans hb2V)
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hP
          exact False.elim (ok_err_ne_ok hP)
        | true =>
          simp only [↓reduceIte] at hP hV
          obtain ⟨s12, hs12P, hP⟩ := bind_ok_inv hP; obtain ⟨s12', hs12V, hV⟩ := bind_ok_inv hV
          cases Result.ok_injective (hs12P.symm.trans hs12V)
          obtain ⟨b3, hb3P, hP⟩ := bind_ok_inv hP; obtain ⟨b3', hb3V, hV⟩ := bind_ok_inv hV
          cases Result.ok_injective (hb3P.symm.trans hb3V)
          split at hP
          · exact False.elim (ok_err_ne_ok hP)
          · split at hV
            · exact False.elim (ok_err_ne_ok hV)
            · obtain ⟨s13, hs13P, hP⟩ := bind_ok_inv hP; obtain ⟨s13', hs13V, hV⟩ := bind_ok_inv hV
              cases Result.ok_injective (hs13P.symm.trans hs13V)
              obtain ⟨r23, hr23P, hP⟩ := bind_ok_inv hP; obtain ⟨r23', hr23V, hV⟩ := bind_ok_inv hV
              cases Result.ok_injective (hr23P.symm.trans hr23V)
              obtain ⟨r24, hr24P, hP⟩ := bind_ok_inv hP; stepTry hP val13 hval13P
              obtain ⟨r24', hr24V, hV⟩ := bind_ok_inv hV; stepTry hV val13' hval13V
              have hVal13Eq : val13 = val13' := by
                have h1 := map_err_ok_of_try (hval13P ▸ hr24P)
                have h2 := map_err_ok_of_try (hval13V ▸ hr24V)
                exact core.result.Result.Ok.inj (h1.symm.trans h2)
              subst hVal13Eq
              obtain ⟨amtP, hamtP, hP⟩ := bind_ok_inv hP; obtain ⟨amtV, hamtV, hV⟩ := bind_ok_inv hV
              cases Result.ok_injective (hamtP.symm.trans hamtV)
              obtain ⟨s14, _, hP⟩ := bind_ok_inv hP; obtain ⟨s14', _, hV⟩ := bind_ok_inv hV
              obtain ⟨r25, _, hP⟩ := bind_ok_inv hP; obtain ⟨r25', _, hV⟩ := bind_ok_inv hV
              obtain ⟨r26, _, hP⟩ := bind_ok_inv hP; stepTry hP val14 _hval14P
              obtain ⟨r26', _, hV⟩ := bind_ok_inv hV; stepTry hV val14' _hval14V
              obtain ⟨r27, _, hP⟩ := bind_ok_inv hP; stepTry hP _v27P _hv27P
              obtain ⟨r27', _, hV⟩ := bind_ok_inv hV; stepTry hV _v27V _hv27V
              cases core.result.Result.Ok.inj (Result.ok_injective hP)
              cases core.result.Result.Ok.inj (Result.ok_injective hV)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure cross-crate agreement of `PairForestTerminalRequest24.decode` between `AspisV2Pool`
and `AspisV2` on identical request bytes (zero external axioms). -/
theorem pool_verifier_request_payment_agree {bytes : Slice U8}
    {reqP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {reqV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode bytes =
      .ok (.Ok reqP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode bytes =
      .ok (.Ok reqV)) :
    PaymentFieldsAgree reqP.payment reqV.payment := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode at hV
  dsimp only at hP hV
  obtain ⟨i1P, hi1P, hP⟩ := bind_ok_inv hP; obtain ⟨i1V, hi1V, hV⟩ := bind_ok_inv hV
  split at hP
  · exact False.elim (ok_err_ne_ok hP)
  · split at hV
    · exact False.elim (ok_err_ne_ok hV)
    · obtain ⟨s, _, hP⟩ := bind_ok_inv hP; obtain ⟨s', _, hV⟩ := bind_ok_inv hV
      obtain ⟨b, _, hP⟩ := bind_ok_inv hP; obtain ⟨b', _, hV⟩ := bind_ok_inv hV
      split at hP
      · exact False.elim (ok_err_ne_ok hP)
      · split at hV
        · exact False.elim (ok_err_ne_ok hV)
        · obtain ⟨s1, _, hP⟩ := bind_ok_inv hP; obtain ⟨s1', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r, _, hP⟩ := bind_ok_inv hP; obtain ⟨r', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r1, _, hP⟩ := bind_ok_inv hP; stepTry hP val _hvalP
          obtain ⟨r1', _, hV⟩ := bind_ok_inv hV; stepTry hV val' _hvalV
          obtain ⟨s2, _, hP⟩ := bind_ok_inv hP; obtain ⟨s2', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r2, _, hP⟩ := bind_ok_inv hP; obtain ⟨r2', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r3, _, hP⟩ := bind_ok_inv hP; stepTry hP val1 _hval1P
          obtain ⟨r3', _, hV⟩ := bind_ok_inv hV; stepTry hV val1' _hval1V
          obtain ⟨s3, _, hP⟩ := bind_ok_inv hP; obtain ⟨s3', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r4, _, hP⟩ := bind_ok_inv hP; obtain ⟨r4', _, hV⟩ := bind_ok_inv hV
          obtain ⟨r5, _, hP⟩ := bind_ok_inv hP; stepTry hP val2 _hval2P
          obtain ⟨r5', _, hV⟩ := bind_ok_inv hV; stepTry hV val2' _hval2V
          obtain ⟨olP, _, hP⟩ := bind_ok_inv hP; obtain ⟨olV, _, hV⟩ := bind_ok_inv hV
          obtain ⟨i2P, _, hP⟩ := bind_ok_inv hP; obtain ⟨i2V, _, hV⟩ := bind_ok_inv hV
          split at hP
          · exact False.elim (ok_err_ne_ok hP)
          · split at hV
            · exact False.elim (ok_err_ne_ok hV)
            · obtain ⟨s4, _, hP⟩ := bind_ok_inv hP; obtain ⟨s4', _, hV⟩ := bind_ok_inv hV
              obtain ⟨r6, _, hP⟩ := bind_ok_inv hP; obtain ⟨r6', _, hV⟩ := bind_ok_inv hV
              obtain ⟨r7, _, hP⟩ := bind_ok_inv hP; stepTry hP val3 _hval3P
              obtain ⟨r7', _, hV⟩ := bind_ok_inv hV; stepTry hV val3' _hval3V
              obtain ⟨ckP, _, hP⟩ := bind_ok_inv hP; obtain ⟨ckV, _, hV⟩ := bind_ok_inv hV
              obtain ⟨i3P, hi3P, hP⟩ := bind_ok_inv hP; obtain ⟨i3V, hi3V, hV⟩ := bind_ok_inv hV
              have hLenEq : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES =
                  AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES := by
                unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
                  AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
                rfl
              rw [hLenEq] at hi3P
              cases Result.ok_injective (hi3P.symm.trans hi3V)
              obtain ⟨s5P, hs5P, hP⟩ := bind_ok_inv hP; obtain ⟨s5V, hs5V, hV⟩ := bind_ok_inv hV
              cases Result.ok_injective (hs5P.symm.trans hs5V)
              obtain ⟨r8P, hr8P, hP⟩ := bind_ok_inv hP; stepTry hP val4P hval4P
              obtain ⟨r8V, hr8V, hV⟩ := bind_ok_inv hV; stepTry hV val4V hval4V
              cases core.result.Result.Ok.inj (Result.ok_injective hP)
              cases core.result.Result.Ok.inj (Result.ok_injective hV)
              exact pool_verifier_payment_decode_agree (hval4P ▸ hr8P) (hval4V ▸ hr8V)

private theorem plan_legacy_withdrawal_amount_only
    {program_id pool : PK}
    {identity : aspis_statement.pool_v1.format.PoolIdentityV1}
    {accounts : Slice AI} {destination : PK} {amount : U32}
    {hints : Option vault.VaultBumpHintsV1}
    {plan : vault.LegacyWithdrawalTransferPlanV1}
    (hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1
      program_id pool identity accounts destination amount hints =
      .ok (.Ok plan)) :
    plan.amount.val = amount.val * splUnitScale plan.decimals := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hPlan
  obtain ⟨⟨r0, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
  cases r0 with
  | Err _ => exact False.elim (ok_err_ne_ok hPlan)
  | Ok five =>
    obtain ⟨ai, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai1, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai2, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai3, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai4, _, hPlan⟩ := bind_ok_inv hPlan
    by_cases hAmt0 : amount = 0#u32
    · rw [ite_eq_left hAmt0] at hPlan
      obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
    · rw [ite_eq_right hAmt0] at hPlan
      obtain ⟨p, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨a, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨b, _, hPlan⟩ := bind_ok_inv hPlan
      cases b with
      | true =>
        simp only [↓reduceIte] at hPlan
        obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        obtain ⟨b1, _, hPlan⟩ := bind_ok_inv hPlan
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hPlan
          obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
          cases hEx4 : ai4.executable with
          | false =>
            rw [hEx4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
            obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
          | true =>
            rw [hEx4] at hPlan; simp only [↓reduceIte] at hPlan
            cases hSig4 : ai4.is_signer with
            | true =>
              rw [hSig4] at hPlan; simp only [↓reduceIte] at hPlan
              obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
            | false =>
              rw [hSig4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
              cases hWr4 : ai4.is_writable with
              | true =>
                rw [hWr4] at hPlan; simp only [↓reduceIte] at hPlan
                obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
              | false =>
                rw [hWr4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                obtain ⟨expMint, _, hPlan⟩ := bind_ok_inv hPlan
                obtain ⟨b2, _, hPlan⟩ := bind_ok_inv hPlan
                cases b2 with
                | true =>
                  simp only [↓reduceIte] at hPlan
                  obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                  obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan
                  stepTry hPlan _vr1 _hvr1
                  obtain ⟨⟨r2, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
                  cases r2 with
                  | Err _ =>
                    exact False.elim (ok_err_ne_ok hPlan)
                  | Ok data0 =>
                    obtain ⟨s0, _, hPlan⟩ := bind_ok_inv hPlan
                    obtain ⟨rM, _, hPlan⟩ := bind_ok_inv hPlan
                    stepTry hPlan val0 _hval0
                    obtain ⟨r4, _, hPlan⟩ := bind_ok_inv hPlan
                    stepTry hPlan _vr4 _hvr4
                    obtain ⟨r5, _, hPlan⟩ := bind_ok_inv hPlan
                    stepTry hPlan _vr5 _hvr5
                    obtain ⟨b3, _, hPlan⟩ := bind_ok_inv hPlan
                    obtain ⟨r6, _, hPlan⟩ := bind_ok_inv hPlan
                    cases r6 with
                    | Err _ =>
                      exact False.elim (ok_err_ne_ok hPlan)
                    | Ok pAuth =>
                      obtain ⟨expAuth, authBump⟩ := pAuth
                      obtain ⟨b4, _, hPlan⟩ := bind_ok_inv hPlan
                      cases b4 with
                      | true =>
                        simp only [↓reduceIte] at hPlan
                        obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                        obtain ⟨⟨r7, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
                        cases r7 with
                        | Err _ =>
                          exact False.elim (ok_err_ne_ok hPlan)
                        | Ok data1 =>
                          obtain ⟨s1, _, hPlan⟩ := bind_ok_inv hPlan
                          obtain ⟨r8, _, hPlan⟩ := bind_ok_inv hPlan
                          stepTry hPlan val1 _hval1
                          obtain ⟨⟨r9, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
                          cases r9 with
                          | Err _ =>
                            exact False.elim (ok_err_ne_ok hPlan)
                          | Ok data2 =>
                            obtain ⟨s2, _, hPlan⟩ := bind_ok_inv hPlan
                            obtain ⟨r10, _, hPlan⟩ := bind_ok_inv hPlan
                            stepTry hPlan val2 _hval2
                            obtain ⟨b5, _, hPlan⟩ := bind_ok_inv hPlan
                            cases b5 with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                              obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                            | true =>
                              simp only [↓reduceIte] at hPlan
                              obtain ⟨b6, _, hPlan⟩ := bind_ok_inv hPlan
                              cases b6 with
                              | true =>
                                simp only [↓reduceIte] at hPlan
                                obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                obtain ⟨b7, _, hPlan⟩ := bind_ok_inv hPlan
                                cases b7 with
                                | true =>
                                  simp only [↓reduceIte] at hPlan
                                  obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                  obtain ⟨b8, _, hPlan⟩ := bind_ok_inv hPlan
                                  cases b8 with
                                  | true =>
                                    simp only [↓reduceIte] at hPlan
                                    obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                    cases hHd : val1.has_delegate with
                                    | true =>
                                      rw [hHd] at hPlan; simp only [↓reduceIte] at hPlan
                                      obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                    | false =>
                                      rw [hHd] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                      cases hIn1 : val1.is_native with
                                      | true =>
                                        rw [hIn1] at hPlan; simp only [↓reduceIte] at hPlan
                                        obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                      | false =>
                                        rw [hIn1] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                        by_cases hDel : (val1.delegated_amount != 0#u64) = true
                                        · rw [ite_eq_left hDel] at hPlan
                                          obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                        · rw [ite_eq_right hDel] at hPlan
                                          cases hHca : val1.has_close_authority with
                                          | true =>
                                            rw [hHca] at hPlan; simp only [↓reduceIte] at hPlan
                                            obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                          | false =>
                                            rw [hHca] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                            cases hIn2 : val2.is_native with
                                            | true =>
                                              rw [hIn2] at hPlan; simp only [↓reduceIte] at hPlan
                                              obtain ⟨pe, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                            | false =>
                                              rw [hIn2] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                              have hSnd := withdrawal_plan_from_checked_values_v1_sound
                                                _ _ _ _ _ _ _ _ _ _ hPlan
                                              rw [hSnd.2.2.2.2.2.2.2.2.2.2.2.1]
                                              exact hSnd.2.1

/-- Base-unit scale attached to a concrete `Option CustodyPlan24`. -/
def planUnitScale (defaultScale : ℕ) : Option CustodyPlan24 → ℕ
  | none => defaultScale
  | some (.Native _) => NATIVE_SOL_UNIT
  | some (.Spl x) => splUnitScale x.decimals

/-- **Translated Pool Payout Soundness (`plan_custody_transfers_w24_payout_eq`)**:
for BOTH native SOL (`is_native = true`) and legacy SPL (`is_native = false`), and for BOTH
`PrivateTransfer` and `Withdrawal`, pinned `AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24`
plans exact base-unit payouts equal to the decoded payment's withdrawal and fee amounts times
each leg's exact unit scale (`NATIVE_SOL_UNIT` for `.Native`, `splUnitScale x.decimals` for `.Spl`). -/
theorem plan_custody_transfers_w24_payout_eq
    {p sys : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    {accounts : Slice AI} {master_acct : AI}
    {master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    {req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {token_start : Usize} {hints : vault.VaultBumpHintsV1} {is_native : Bool}
    {rent : solana_rent.Rent}
    {wd fee : Option CustodyPlan24}
    (hPlan : plan_custody_transfers_w24 p accounts master_acct master req token_start
      hints is_native rent = .ok (.Ok (wd, fee))) :
    match req.payment with
    | .PrivateTransfer pt =>
        paid wd = 0 ∧
        ∀ dScale, paid fee = pt.fee_amount.val * planUnitScale dScale fee
    | .Withdrawal w =>
        (∀ dScale, paid wd = w.amount.val * planUnitScale dScale wd) ∧
        (∀ dScale, paid fee = w.fee_amount.val * planUnitScale dScale fee) := by
  have hNatAmt : ∀ {vA dA dst amt plan},
      vault.plan_native_withdrawal_transfer_from_identity_v1
        p master_acct.key master.identity vA dA dst amt (some hints) rent = .ok (.Ok plan) →
      plan.amount.val = amt.val * NATIVE_SOL_UNIT :=
    fun h => (plan_native_withdrawal_some_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
      p master_acct.key master.identity _ _ _ _ hints rent _ h).2.2.2.2.2.1
  unfold plan_custody_transfers_w24 at hPlan
  obtain ⟨withdrawal, hWdr, hPlan⟩ := bind_ok_inv hPlan
  obtain ⟨feeAmt, hFeeAmt, hPlan⟩ := bind_ok_inv hPlan
  cases hPay : req.payment with
  | PrivateTransfer pt =>
    rw [hPay] at hPlan hFeeAmt
    have hFeeVal : feeAmt = pt.fee_amount := by
      unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hFeeAmt
      exact (Result.ok_injective hFeeAmt).symm
    subst hFeeVal
    by_cases hPos : pt.fee_amount > 0#u32
    · rw [ite_eq_left hPos] at hPlan
      obtain ⟨a, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨pk, _, hPlan⟩ := bind_ok_inv hPlan
      cases is_native with
      | true =>
        simp only [↓reduceIte] at hPlan
        split at hPlan
        · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r, hr, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan val hval
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          exact ⟨rfl, fun _ => hNatAmt (hval ▸ hr)⟩
        · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r, hr, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan val hval
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          exact ⟨rfl, fun _ => hNatAmt (hval ▸ hr)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr _hvr
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
        stepTry hPlan val hval
        cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
        exact ⟨rfl, fun _ => plan_legacy_withdrawal_amount_only (hval ▸ hr1)⟩
    · rw [ite_eq_right hPos] at hPlan
      cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
      have hZero : pt.fee_amount.val = 0 := by
        have hNot : ¬ (0 < pt.fee_amount.val) := fun h => hPos h
        omega
      exact ⟨rfl, fun _ => by simp [paid, hZero]⟩
  | Withdrawal w =>
    rw [hPay] at hPlan hFeeAmt
    have hFeeVal : feeAmt = w.fee_amount := by
      unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hFeeAmt
      exact (Result.ok_injective hFeeAmt).symm
    subst hFeeVal
    cases is_native with
    | true =>
      simp only [↓reduceIte] at hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨r, hr, hPlan⟩ := bind_ok_inv hPlan
      stepTry hPlan val hval
      have hWdAmt := hNatAmt (hval ▸ hr)
      by_cases hPos : w.fee_amount > 0#u32
      · rw [ite_eq_left hPos] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        split at hPlan
        · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan val1 hval1
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan _vchk _hvchk
          split at hPlan
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
          · cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
            exact ⟨fun _ => hWdAmt, fun _ => by simpa [paid, planUnitScale] using hNatAmt (hval1 ▸ hr1)⟩
        · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan val1 hval1
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan _vchk _hvchk
          split at hPlan
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
          · cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
            exact ⟨fun _ => hWdAmt, fun _ => by simpa [paid, planUnitScale] using hNatAmt (hval1 ▸ hr1)⟩
      · rw [ite_eq_right hPos] at hPlan
        cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
        have hZero : w.fee_amount.val = 0 := by
          have hNot : ¬ (0 < w.fee_amount.val) := fun h => hPos h
          omega
        exact ⟨fun _ => hWdAmt, fun _ => by simp [paid, hZero]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨r, _, hPlan⟩ := bind_ok_inv hPlan
      stepTry hPlan _vr0 _hvr0
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
      stepTry hPlan val hval
      have hWdAmt := plan_legacy_withdrawal_amount_only (hval ▸ hr1)
      by_cases hPos : w.fee_amount > 0#u32
      · rw [ite_eq_left hPos] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r2, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr2 _hvr2
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r3, hr3, hPlan⟩ := bind_ok_inv hPlan
        stepTry hPlan val1 hval1
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        stepTry hPlan _vchk2 _hvchk2
        cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
        exact ⟨fun _ => hWdAmt, fun _ => by
          simpa [paid, planUnitScale] using plan_legacy_withdrawal_amount_only (hval1 ▸ hr3)⟩
      · rw [ite_eq_right hPos] at hPlan
        cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
        have hZero : w.fee_amount.val = 0 := by
          have hNot : ¬ (0 < w.fee_amount.val) := fun h => hPos h
          omega
        exact ⟨fun _ => hWdAmt, fun _ => by simp [paid, hZero]⟩

/-- Scale agreement between a tracked vault custody spec and an `ASQ2` Pool spend `q`:
each settled custody leg has unit scale equal to `spec.unitScale`.
(For native SOL, any `.Native` leg automatically has scale `NATIVE_SOL_UNIT = spec.unitScale`;
for legacy SPL, any `.Spl x` leg has `x.decimals = sv.decimals`, giving `splUnitScale sv.decimals`.) -/
def PoolSpendScaleMatch {p : PK} (spec : VaultCustodySpec p) (q : Query) : Prop :=
  planUnitScale spec.unitScale q.withdrawal = spec.unitScale ∧
  planUnitScale spec.unitScale q.fee = spec.unitScale

private theorem canonM31_val_eq {x : U32} {m : V2.Sound.M}
    (hCan : V2.Refine.CanonM31 x) (hAbs : V2.Refine.absM31 x = m) :
    x.val = m.val := by
  have hp : x.val < V2.Sound.p := hCan
  have h1 : ((x.val : V2.Sound.M)).val = x.val := ZMod.val_natCast_of_lt hp
  rw [← hAbs]
  exact h1.symm

private theorem array_ext_of_val_eq {α : Type} {n : Usize} {a1 a2 : Array α n}
    (h : a1.val = a2.val) : a1 = a2 := by
  cases a1 with
  | mk l1 =>
    cases a2 with
    | mk l2 =>
      congr 1
      have aux : ∀ {m : Nat} (x y : Data.ListN.ListN α m), x.toList = y.toList → x = y := by
        intro m x y hxy
        induction m with
        | zero => cases x; cases y; rfl
        | succ k ih =>
          cases x with
          | cons hx tx =>
            cases y with
            | cons hy ty =>
              have hcons : hx :: tx.toList = hy :: ty.toList := hxy
              cases List.cons.inj hcons with
              | intro h1 h2 =>
                subst h1
                rw [ih tx ty h2]
      exact aux l1 l2 h

private theorem digestM31Match_unique
    {a1 a2 : Array AspisV2.aspis_core.field.M31 10#usize}
    {d : V2.Sound.IOP.Payment.Digest}
    (h1 : V2.Refine.OnlineProof.DigestM31Match a1 d)
    (h2 : V2.Refine.OnlineProof.DigestM31Match a2 d) : a1 = a2 := by
  apply array_ext_of_val_eq
  apply List.ext_getElem
  · rw [a1.property, a2.property]
  · intro i hi1 hi2
    have hi10 : i < 10 := by rw [a1.property] at hi1; exact hi1
    obtain ⟨m1, hm1, hc1, ha1⟩ := h1 ⟨i, hi10⟩
    obtain ⟨m2, hm2, hc2, ha2⟩ := h2 ⟨i, hi10⟩
    have hv1 : a1.val[i]'hi1 = m1 := Option.some.inj (by rw [← List.getElem?_eq_getElem hi1]; exact hm1)
    have hv2 : a2.val[i]'hi2 = m2 := Option.some.inj (by rw [← List.getElem?_eq_getElem hi2]; exact hm2)
    rw [hv1, hv2]
    apply UScalar.eq_of_val_eq
    rw [canonM31_val_eq hc1 ha1, canonM31_val_eq hc2 ha2]

/-- Two model digests matching the same canonical 10-limb M31 array are equal. -/
theorem digestM31Match_right_unique
    {arr : Array AspisV2.aspis_core.field.M31 10#usize}
    {d1 d2 : V2.Sound.IOP.Payment.Digest}
    (h1 : V2.Refine.OnlineProof.DigestM31Match arr d1)
    (h2 : V2.Refine.OnlineProof.DigestM31Match arr d2) : d1 = d2 := by
  funext i
  obtain ⟨m1, hm1, _, ha1⟩ := h1 i
  obtain ⟨m2, hm2, _, ha2⟩ := h2 i
  cases Option.some.inj (hm1.symm.trans hm2)
  exact ha1.symm.trans ha2

/-- Extract the anchor-root `DigestM31Match` directly from an authorised spend
(`E.authorised s q i` + cross-crate decode agreement + verifier `StatementMatch`). -/
theorem authorised_anchor_matches_pool_req {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : E.authorised s q i)
    (hVal : V2.Sound.IOP.Payment.validate (E.offer s i).pay =
      some (E.offer s i).pay.toStatement)
    {reqP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    (hDecP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode
      q.data = .ok (.Ok reqP))
    {ancP : Array AspisV2Pool.aspis_core.field.M31 10#usize}
    (hAncP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root
      reqP.payment = .ok ancP) :
    V2.Refine.OnlineProof.DigestM31Match ancP
      (publicPaymentOfValidated (E.offer s i).pay _ hVal).anchorRoot := by
  obtain ⟨_, _, c, hInv, _, ⟨hCommon, _, _⟩, _⟩ := auth
  obtain ⟨_, _, _, _, _, hVerAt⟩ := hInv
  obtain ⟨_, _, _, _, _, _, _, _, reqV, _, _, _, _, _, _, _, _, _, _, stmt, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hDecV, _, _, _, _, _, _, _, _, _, _, _, hBuild, _, _, _, _, _, _, _, _, _, hCEq⟩ := hVerAt
  have hAgree := pool_verifier_request_payment_agree hDecP hDecV
  have hStmtPay : c.pub.payment = reqV.payment := by
    rw [hCEq]; exact build_stmt_boxed_w24_payment hBuild
  have hSM := hCommon.2.2.payment_variant
  rw [hStmtPay] at hSM
  cases hPP : reqP.payment with
  | PrivateTransfer ptP =>
    rw [hPP] at hAgree hAncP
    cases hPV : reqV.payment with
    | Withdrawal _ => simp [PaymentFieldsAgree, hPV] at hAgree
    | PrivateTransfer ptV =>
      rw [hPV] at hAgree hSM
      obtain ⟨_, _, hAncEq, _, _, _⟩ := hAgree
      obtain ⟨hTr, _, _, _, _, hAncMatch, _, _, _⟩ := hSM
      have hAncVal : ancP = ptP.anchor_root := by
        unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root at hAncP
        exact (Result.ok_injective hAncP).symm
      rw [hAncVal, hAncEq]
      simpa [publicPaymentOfValidated, hTr] using hAncMatch
  | Withdrawal wP =>
    rw [hPP] at hAgree hAncP
    cases hPV : reqV.payment with
    | PrivateTransfer _ => simp [PaymentFieldsAgree, hPV] at hAgree
    | Withdrawal wV =>
      rw [hPV] at hAgree hSM
      obtain ⟨_, _, _, hAncEq, _, _⟩ := hAgree
      obtain ⟨hTr, _, _, _, _, _, _, hAncMatch, _, _⟩ := hSM
      have hAncVal : ancP = wP.anchor_root := by
        unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root at hAncP
        exact (Result.ok_injective hAncP).symm
      rw [hAncVal, hAncEq]
      simpa [publicPaymentOfValidated, hTr] using hAncMatch

/-- **Derived Payout and Nullifier Link from Pool Execution + Verifier `StatementMatch`**:
for any authorised spend `E.authorised s q i` matching `spec`'s asset scale, derives:
1. Exact base-unit withdrawal and fee payouts matching `publicPaymentOfValidated`, and
2. Exact nullifier limb agreement (`DigestM31Match`) between the Pool's `encode_digest24_canonical`
   input (`q.serial`) and `pub.nullifier`. -/
theorem payout_and_nullifier_of_authorised {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (auth : E.authorised s q i)
    (hScale : PoolSpendScaleMatch spec q)
    (hVal : V2.Sound.IOP.Payment.validate (E.offer s i).pay =
      some (E.offer s i).pay.toStatement) :
    let pub := publicPaymentOfValidated (E.offer s i).pay _ hVal
    paid q.withdrawal = pubWithdrawnAmount24 pub * spec.unitScale ∧
    paid q.fee = pubFeeAmount24 pub * spec.unitScale ∧
    ∃ (nfP : Array AspisV2Pool.aspis_core.field.M31 10#usize),
      aspis_statement.poseidon24.encode_digest24_canonical nfP = .ok q.serial ∧
      V2.Refine.OnlineProof.DigestM31Match nfP pub.nullifier := by
  dsimp only
  obtain ⟨_, hAcc, c, hInv, _, ⟨hCommon, _, _⟩, _⟩ := auth
  obtain ⟨a, ix, n, reqP, master, lane, nfP, mAI, layout, ver, accs, vec, bytes, root, idx, wdr,
    _, _, _, hDecP, _, hNfP, hEncP, _, _, _, _, _, _, _, _, _, _, _,
    ⟨hints, isNat, rent, hPlan⟩, _⟩ := hAcc
  obtain ⟨_, _, _, _, _, hVerAt⟩ := hInv
  obtain ⟨_, _, _, _, _, _, _, _, reqV, _, _, _, _, _, _, _, _, _, _, stmt, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hDecV, _, _, _, _, _, _, _, _, _, _, _, hBuild, _, _, _, _, _, _, _, _, _, hCEq⟩ := hVerAt
  have hAgree := pool_verifier_request_payment_agree hDecP hDecV
  have hStmtPay : c.pub.payment = reqV.payment := by
    rw [hCEq]; exact build_stmt_boxed_w24_payment hBuild
  have hSM := hCommon.2.2.payment_variant
  rw [hStmtPay] at hSM
  have hPayout := plan_custody_transfers_w24_payout_eq sdk hPlan
  cases hPP : reqP.payment with
  | PrivateTransfer ptP =>
    rw [hPP] at hPayout hAgree hNfP
    cases hPV : reqV.payment with
    | Withdrawal _ => simp [PaymentFieldsAgree, hPV] at hAgree
    | PrivateTransfer ptV =>
      rw [hPV] at hAgree hSM
      obtain ⟨_, hFeeEq, _, hNfEq, _, _⟩ := hAgree
      obtain ⟨hTr, _, _, hFeeCan, hFeeAbs, _, hNfMatch, _, _⟩ := hSM
      have hNfPVal : nfP = ptP.nullifier := by
        unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier at hNfP
        exact (Result.ok_injective hNfP).symm
      have hFeeValEq : ptP.fee_amount.val = (E.offer s i).pay.toStatement.fee.val := by
        rw [hFeeEq]; exact canonM31_val_eq hFeeCan hFeeAbs
      have hFeePaid := hPayout.2 spec.unitScale
      rw [hScale.2] at hFeePaid
      refine ⟨?_, ?_, nfP, hEncP, ?_⟩
      · simp [pubWithdrawnAmount24, publicPaymentOfValidated, hTr, hPayout.1]
      · simp [pubFeeAmount24, publicPaymentOfValidated, hFeePaid, hFeeValEq]
      · rw [hNfPVal, hNfEq]; exact hNfMatch
  | Withdrawal wP =>
    rw [hPP] at hPayout hAgree hNfP
    cases hPV : reqV.payment with
    | PrivateTransfer _ => simp [PaymentFieldsAgree, hPV] at hAgree
    | Withdrawal wV =>
      rw [hPV] at hAgree hSM
      obtain ⟨_, hFeeEq, hAmtEq, _, hNfEq, _⟩ := hAgree
      obtain ⟨hTr, _, _, hFeeCan, hFeeAbs, hAmtCan, hAmtAbs, _, hNfMatch, _⟩ := hSM
      have hNfPVal : nfP = wP.nullifier := by
        unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier at hNfP
        exact (Result.ok_injective hNfP).symm
      have hFeeValEq : wP.fee_amount.val = (E.offer s i).pay.toStatement.fee.val := by
        rw [hFeeEq]; exact canonM31_val_eq hFeeCan hFeeAbs
      have hAmtValEq : wP.amount.val = (E.offer s i).pay.toStatement.amount.val := by
        rw [hAmtEq]; exact canonM31_val_eq hAmtCan hAmtAbs
      have hWdPaid := hPayout.1 spec.unitScale
      have hFeePaid := hPayout.2 spec.unitScale
      rw [hScale.1] at hWdPaid
      rw [hScale.2] at hFeePaid
      refine ⟨?_, ?_, nfP, hEncP, ?_⟩
      · simp [pubWithdrawnAmount24, publicPaymentOfValidated, hTr, hWdPaid, hAmtValEq]
      · simp [pubFeeAmount24, publicPaymentOfValidated, hFeePaid, hFeeValEq]
      · rw [hNfPVal, hNfEq]; exact hNfMatch

/-- Equal model nullifiers on two authorised spends force identical 40-byte encoded Pool
marker serials `q1.serial = q2.serial`. -/
theorem serial_eq_of_authorised_nullifier_eq {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {s : Sample R h Q} {q1 q2 : Query} {i1 i2 : Fin k}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (auth1 : E.authorised s q1 i1) (auth2 : E.authorised s q2 i2)
    (hSc1 : PoolSpendScaleMatch spec q1) (hSc2 : PoolSpendScaleMatch spec q2)
    (hVal1 : V2.Sound.IOP.Payment.validate (E.offer s i1).pay =
      some (E.offer s i1).pay.toStatement)
    (hVal2 : V2.Sound.IOP.Payment.validate (E.offer s i2).pay =
      some (E.offer s i2).pay.toStatement)
    (hNfEq : (publicPaymentOfValidated (E.offer s i1).pay _ hVal1).nullifier =
      (publicPaymentOfValidated (E.offer s i2).pay _ hVal2).nullifier) :
    q1.serial = q2.serial := by
  obtain ⟨_, _, nf1, hEnc1, hM1⟩ := payout_and_nullifier_of_authorised sdk auth1 hSc1 hVal1
  obtain ⟨_, _, nf2, hEnc2, hM2⟩ := payout_and_nullifier_of_authorised sdk auth2 hSc2 hVal2
  rw [hNfEq] at hM1
  have hArrEq : nf1 = nf2 := digestM31Match_unique hM1 hM2
  rw [hArrEq] at hEnc1
  exact Result.ok_injective (hEnc1.symm.trans hEnc2)

/-- Constructive `SpendWitness24` extraction directly from `E.extracted` and
`V2Model.Bridge.readRows` (replaces any caller-supplied `extW`). -/
def extractSpendWitness {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (s : Sample R h Q) (i : Fin k) : Option SpendWitness24 :=
  if hEx : ∃ w, E.extracted s i w then
    some (readRows (E.offer s i).pay.toStatement (Classical.choose hEx))
  else none

/-- **Derived `SpendRelation24` from Verifier Extraction (`E.extracted`, `D1AirRelation`,
`V2Model.Bridge.readRows_valid`)**: discharges `OrderedLedgerBridge.spendValid` directly
from STARK witness extraction without assuming it. -/
theorem spendRelation_of_extracted {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {s : Sample R h Q} {i : Fin k}
    (hVal : V2.Sound.IOP.Payment.validate (E.offer s i).pay =
      some (E.offer s i).pay.toStatement)
    (hEx : ∃ w, E.extracted s i w) :
    ∃ w, extractSpendWitness E s i = some w ∧
      SpendRelation24 modelPoseidon24Ops
        (publicPaymentOfValidated (E.offer s i).pay _ hVal) w := by
  have hSpec := Classical.choose_spec hEx
  obtain ⟨_, _, _, _, _, air, _⟩ := hSpec
  have hValid := readRows_valid V2.Sound.Geom.v2Geometry (E.offer s i).pay
    (E.offer s i).pay.toStatement (Classical.choose hEx) hVal air
  refine ⟨readRows (E.offer s i).pay.toStatement (Classical.choose hEx), ?_, hValid.1.1⟩
  unfold extractSpendWitness
  rw [dite_eq_left hEx]

/-! ## 5. Direct Pool Execution Provenance (`AS2D`, `AS2C`, `ASQ2`) and Tightened `AuthenticatedHistoryW24` -/

/-- For a native SOL vault (`.native vaultKey`), `PoolSpendScaleMatch` is DERIVED directly
from `processAtPhysicalW24` (every settled `Leg` on `v.native = true` is either `none` or
`some (.Native _)`, ruling out `.Spl` legs by `Bool.noConfusion`). -/
theorem native_poolSpendScaleMatch_of_processAtPhysicalW24 {p sys cb cl vaultKey s t q}
    (hStep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s t (.spend q)) :
    PoolSpendScaleMatch (p := p) (.native vaultKey) q := by
  obtain ⟨accounts, data, top, _, link⟩ := processAtPhysicalW24_to_processAtW24 hStep
  obtain ⟨_, length, dispatched⟩ :=
    V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  cases tag : classifyPoolMagic data <;> rw [tag] at link route <;> try exact False.elim link
  case as2i =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
    obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
      r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
      _, _, _, _, _, _, _, _, _, _⟩ :=
      write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
      link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
    cases he
  case as2d =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
      deposit_calls_exact h
    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
    cases he
  case as2c =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
      checkpoint_calls_exact h
    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
    cases he
  case asq2 =>
    obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact h
    obtain ⟨he, _, _, _, _, _, _, first, second, _⟩ :=
      link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
    cases he
    have hLegScale : ∀ {s1 s2 x}, Leg p m ⟨vaultKey, true⟩ s1 s2 x →
        planUnitScale NATIVE_SOL_UNIT x = NATIVE_SOL_UNIT := by
      intro s1 s2 x hL
      cases x with
      | none => rfl
      | some c =>
        cases c with
        | Native _ => rfl
        | Spl _ => exact Bool.noConfusion hL.1
    exact ⟨hLegScale first, hLegScale second⟩

private theorem fail_eq_ok_false {α : Type} {e : Error} {x : α} (h : fail e = ok x) : False := by
  simp [fail] at h

private theorem token_array_val_eq {n : Usize} {s : Slice U8} {arr : Array U8 n}
    (h : vault.token_array n s = .ok (.Ok arr)) : arr.val = s.val := by
  unfold vault.token_array at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  | Ok v =>
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    unfold core.array.TryFromArrayCopySlice.try_from at hr
    by_cases hlen : s.length = n.val
    · rw [dite_eq_left hlen] at hr
      have harr : arr = Array.from s.val hlen :=
        (core.result.Result.Ok.inj (Result.ok_injective hr)).symm
      rw [harr]
      simp [Array.from_val]
    · rw [dite_eq_right hlen] at hr
      cases Result.ok_injective hr

private theorem parse_legacy_token_account_v1_mint {data : Slice U8}
    {tok : vault.LegacyTokenAccountV1}
    (h : vault.parse_legacy_token_account_v1 data = .ok (.Ok tok)) :
    ∃ arr : Array U8 32#usize,
      data.val.take 32 = arr.val ∧
      AspisV2Pool.solana_pubkey.Pubkey.new_from_array arr = .ok tok.mint := by
  unfold vault.parse_legacy_token_account_v1 at h
  by_cases hLen : (Slice.len data != vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) = true
  · rw [ite_eq_left hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r0, _, h⟩ := bind_ok_inv h; stepTry h _v0 _hv0
    obtain ⟨i1, _, h⟩ := bind_ok_inv h
    by_cases hSt : (i1 != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = true
    · rw [ite_eq_left hSt] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
    · rw [ite_eq_right hSt] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r1, _, h⟩ := bind_ok_inv h; stepTry h _v1 _hv1
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r2, _, h⟩ := bind_ok_inv h; stepTry h _v2 _hv2
      obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
      obtain ⟨r3, hr3, h⟩ := bind_ok_inv h; stepTry h val3 hval3
      obtain ⟨pMint, hpMint, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r4, _, h⟩ := bind_ok_inv h; stepTry h _v4 _hv4
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r5, _, h⟩ := bind_ok_inv h; stepTry h _v5 _hv5
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r6, _, h⟩ := bind_ok_inv h; stepTry h _v6 _hv6
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      have hs3Val : s3.val = data.val.take 32 := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hs3
        split at hs3
        · have heq := Result.ok_injective hs3
          rw [← heq]
          simp [Slice.from_val, List.slice, vault.TOKEN_ACCOUNT_MINT_OFFSET,
            vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET]
        · exact False.elim (fail_eq_ok_false hs3)
      have harr : val3.val = s3.val := token_array_val_eq (hval3 ▸ hr3)
      exact ⟨val3, hs3Val.symm.trans harr.symm, hpMint⟩

private theorem parse_legacy_mint_v1_decimals {data : Slice U8} {m : vault.LegacyMintV1}
    (h : vault.parse_legacy_mint_v1 data = .ok (.Ok m)) :
    data.val[44]? = some m.decimals := by
  unfold vault.parse_legacy_mint_v1 at h
  by_cases hLen : (Slice.len data != vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES) = true
  · rw [ite_eq_left hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r0, _, h⟩ := bind_ok_inv h; stepTry h _v0 _hv0
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r1, _, h⟩ := bind_ok_inv h; stepTry h _v1 _hv1
    obtain ⟨i1, _, h⟩ := bind_ok_inv h
    by_cases hInit : (i1 != 1#u8) = true
    · rw [ite_eq_left hInit] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
    · rw [ite_eq_right hInit] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r2, _, h⟩ := bind_ok_inv h; stepTry h _v2 _hv2
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨dec, hDec, h⟩ := bind_ok_inv h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      unfold Slice.index_usize at hDec
      have hOff : vault.TOKEN_MINT_DECIMALS_OFFSET.val = 44 := by
        unfold vault.TOKEN_MINT_DECIMALS_OFFSET; decide
      cases hGet : data.val[vault.TOKEN_MINT_DECIMALS_OFFSET.val]? with
      | none =>
        have hNone : data[vault.TOKEN_MINT_DECIMALS_OFFSET]? = none := hGet
        rw [hNone] at hDec
        exact False.elim (fail_eq_ok_false hDec)
      | some v =>
        have hSome : data[vault.TOKEN_MINT_DECIMALS_OFFSET]? = some v := hGet
        rw [hSome] at hDec
        have hv : v = dec := Result.ok_injective hDec
        rw [← hOff, hGet, hv]

private theorem slice_index_range_match {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {sCur : State} {a part : Slice AI} {st en : Usize}
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := st, «end» := en } = .ok part) :
    AccountsMatchState24 cb cl sCur part := by
  intro i hi
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hSlice
  split at hSlice
  · have heq := Result.ok_injective hSlice
    have hMem : part.val[i]'hi ∈ a.val := by
      let x : AI := part.val[i]'hi
      have hm : x ∈ part.val := List.getElem_mem hi
      rw [← heq] at hm
      simp only [Slice.from_val, List.slice] at hm
      exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hMem
    rw [← hjEq]
    exact hEntry j hj
  · exact False.elim (fail_eq_ok_false hSlice)

private theorem account_match_of_mem {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {sCur : State} {a : Slice AI}
    (hEntry : AccountsMatchState24 cb cl sCur a) {ai : AI} (hMem : ai ∈ a.val) :
    AccountMatchesState24 cb cl sCur ai := by
  obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hMem
  rw [← hjEq]
  exact hEntry j hj

private theorem accountsMatch_make5 {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {sCur : State} {x0 x1 x2 x3 x4 : AI}
    (h0 : AccountMatchesState24 cb cl sCur x0)
    (h1 : AccountMatchesState24 cb cl sCur x1)
    (h2 : AccountMatchesState24 cb cl sCur x2)
    (h3 : AccountMatchesState24 cb cl sCur x3)
    (h4 : AccountMatchesState24 cb cl sCur x4) :
    AccountsMatchState24 cb cl sCur (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4])) := by
  intro i hi
  have hlt : i < 5 := by simpa [Array.val_to_slice, Array.make_val] using hi
  match i, hlt with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

private theorem exact_five_first_two {part : Slice AI} {five : Array AI 5#usize} {back}
    (h : vault.exact_five_withdrawal_accounts part = .ok (.Ok five, back)) :
    ∃ a0 a1,
      Slice.index_usize part 0#usize = .ok a0 ∧
      Slice.index_usize part 1#usize = .ok a1 ∧
      Array.index_usize five 0#usize = .ok a0 ∧
      Array.index_usize five 1#usize = .ok a1 := by
  unfold vault.exact_five_withdrawal_accounts at h
  by_cases hLen : (Slice.len part != 5#usize) = true
  · rw [ite_eq_left hLen] at h
    dsimp only at h
    by_cases hLt : Slice.len part < 5#usize
    · rw [ite_eq_left hLt] at h
      exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
    · rw [ite_eq_right hLt] at h
      exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
  · rw [ite_eq_right hLen] at h
    obtain ⟨ai0, h0, h⟩ := bind_ok_inv h
    obtain ⟨ai1, h1, h⟩ := bind_ok_inv h
    obtain ⟨ai2, _, h⟩ := bind_ok_inv h
    obtain ⟨ai3, _, h⟩ := bind_ok_inv h
    obtain ⟨ai4, _, h⟩ := bind_ok_inv h
    obtain ⟨b0, _, h⟩ := bind_ok_inv h; cases b0 with
    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_ok_inv h; cases b1 with
      | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, _, h⟩ := bind_ok_inv h; cases b2 with
        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b3, _, h⟩ := bind_ok_inv h; cases b3 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b4, _, h⟩ := bind_ok_inv h; cases b4 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨b5, _, h⟩ := bind_ok_inv h; cases b5 with
              | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨b6, _, h⟩ := bind_ok_inv h; cases b6 with
                | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b7, _, h⟩ := bind_ok_inv h; cases b7 with
                  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨b8, _, h⟩ := bind_ok_inv h; cases b8 with
                    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨b9, _, h⟩ := bind_ok_inv h; cases b9 with
                      | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (by cases (Prod.mk.inj (Result.ok_injective h)).1)
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at h
                        have hFiveEq := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective h)).1
                        subst hFiveEq
                        exact ⟨ai0, ai1, h0, h1, rfl, rfl⟩

private theorem pubkey_ne_false_imp_eq (hEq : PoolPubkeyEqRow) {a b : PK}
    (h : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b = .ok false) : a = b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv h
  have hFalse : (!eqB) = false := Result.ok_injective hNot
  have hTrue : eqB = true := by cases eqB <;> simp at hFalse ⊢
  obtain ⟨r, hr, hIff⟩ := hEq a b
  cases Result.ok_injective (hr.symm.trans hEqB)
  exact hIff.mp hTrue

private theorem vec_deref_val (v : alloc.vec.Vec U8) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem take32_eq_of_custodyConfigBytes24_eq {c1 c2 : Copy}
    (hLen1 : 64 ≤ c1.copied_data.val.length) (hLen2 : 64 ≤ c2.copied_data.val.length)
    (hCfg : CustodyConfigBytes24 c1 = CustodyConfigBytes24 c2) :
    c1.copied_data.val.take 32 = c2.copied_data.val.take 32 := by
  unfold CustodyConfigBytes24 at hCfg
  rw [vec_deref_val, vec_deref_val] at hCfg
  have hTake := congrArg (List.take 32) hCfg
  have h1 : (c1.copied_data.val.take 64).length = 64 := by
    rw [List.length_take]; omega
  have h2 : (c2.copied_data.val.take 64).length = 64 := by
    rw [List.length_take]; omega
  have hL : ((c1.copied_data.val.take 64 ++ (c1.copied_data.val.drop 72).take 36) ++
      c1.copied_data.val.drop 109).take 32 = c1.copied_data.val.take 32 := by
    rw [List.take_append_of_le_length (by rw [List.length_append, h1]; omega),
        List.take_append_of_le_length (by rw [h1]; omega), List.take_take]
    rfl
  have hR : ((c2.copied_data.val.take 64 ++ (c2.copied_data.val.drop 72).take 36) ++
      c2.copied_data.val.drop 109).take 32 = c2.copied_data.val.take 32 := by
    rw [List.take_append_of_le_length (by rw [List.length_append, h2]; omega),
        List.take_append_of_le_length (by rw [h2]; omega), List.take_take]
    rfl
  simpa only [List.append_assoc] using (hL.symm.trans (by simpa only [List.append_assoc] using hTake)).trans hR

private theorem plan_legacy_withdrawal_decimals_eq
    {p token sys cb rb cl sCur program_id pool identity part destination amount hints plan}
    {sv : SplVaultSpec24} {initial : Copy}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur part)
    (hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1
      program_id pool identity part destination amount hints = .ok (.Ok plan))
    (hVaultKey : plan.vault = sv.vaultKey)
    (hShape : SplVaultShape24 p token sys sv initial sCur)
    (hMint : SplMintDecimalsAt24 token sv initial sCur) :
    plan.decimals = sv.decimals := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hPlan
  obtain ⟨⟨r0, back0⟩, hFive, hPlan⟩ := bind_ok_inv hPlan
  cases r0 with
  | Err _ => exact False.elim (ok_err_ne_ok hPlan)
  | Ok five =>
    obtain ⟨ai0, hAi0, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai1, hAi1, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨ai4, _, hPlan⟩ := bind_ok_inv hPlan
    by_cases hAmt0 : amount = 0#u32
    · rw [ite_eq_left hAmt0] at hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
    · rw [ite_eq_right hAmt0] at hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
      obtain ⟨b, _, hPlan⟩ := bind_ok_inv hPlan
      cases b with
      | true =>
        simp only [↓reduceIte] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        obtain ⟨b1, _, hPlan⟩ := bind_ok_inv hPlan
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
          cases hEx4 : ai4.executable with
          | false =>
            rw [hEx4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
          | true =>
            rw [hEx4] at hPlan; simp only [↓reduceIte] at hPlan
            cases hSig4 : ai4.is_signer with
            | true =>
              rw [hSig4] at hPlan; simp only [↓reduceIte] at hPlan
              obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
            | false =>
              rw [hSig4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
              cases hWr4 : ai4.is_writable with
              | true =>
                rw [hWr4] at hPlan; simp only [↓reduceIte] at hPlan
                obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
              | false =>
                rw [hWr4] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                obtain ⟨expMint, _, hPlan⟩ := bind_ok_inv hPlan
                obtain ⟨b2, hb2, hPlan⟩ := bind_ok_inv hPlan
                cases b2 with
                | true =>
                  simp only [↓reduceIte] at hPlan
                  obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                | false =>
                  have hAi0Mint : ai0.key = expMint := pubkey_ne_false_imp_eq sdk.pubkeyEq hb2
                  simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                  obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr1 _hvr1
                  obtain ⟨⟨r2, back2⟩, hr2, hPlan⟩ := bind_ok_inv hPlan
                  cases r2 with
                  | Err _ => exact False.elim (ok_err_ne_ok hPlan)
                  | Ok data0 =>
                    obtain ⟨s0, hs0, hPlan⟩ := bind_ok_inv hPlan
                    obtain ⟨rM, hrM, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val0 hval0
                    obtain ⟨r4, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr4 _hvr4
                    obtain ⟨r5, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr5 _hvr5
                    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
                    obtain ⟨r6, _, hPlan⟩ := bind_ok_inv hPlan
                    cases r6 with
                    | Err _ => exact False.elim (ok_err_ne_ok hPlan)
                    | Ok pAuth =>
                      obtain ⟨expAuth, authBump⟩ := pAuth
                      obtain ⟨b4, _, hPlan⟩ := bind_ok_inv hPlan
                      cases b4 with
                      | true =>
                        simp only [↓reduceIte] at hPlan
                        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                        obtain ⟨⟨r7, back7⟩, hr7, hPlan⟩ := bind_ok_inv hPlan
                        cases r7 with
                        | Err _ => exact False.elim (ok_err_ne_ok hPlan)
                        | Ok data1 =>
                          obtain ⟨s1, hs1, hPlan⟩ := bind_ok_inv hPlan
                          obtain ⟨r8, hr8, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val1 hval1
                          obtain ⟨⟨r9, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
                          cases r9 with
                          | Err _ => exact False.elim (ok_err_ne_ok hPlan)
                          | Ok data2 =>
                            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
                            obtain ⟨r10, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val2 _hval2
                            obtain ⟨b5, _, hPlan⟩ := bind_ok_inv hPlan
                            cases b5 with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                              obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                            | true =>
                              simp only [↓reduceIte] at hPlan
                              obtain ⟨b6, hb6, hPlan⟩ := bind_ok_inv hPlan
                              cases b6 with
                              | true =>
                                simp only [↓reduceIte] at hPlan
                                obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                              | false =>
                                have hVal1Mint : val1.mint = expMint := pubkey_ne_false_imp_eq sdk.pubkeyEq hb6
                                simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                obtain ⟨b7, _, hPlan⟩ := bind_ok_inv hPlan
                                cases b7 with
                                | true =>
                                  simp only [↓reduceIte] at hPlan
                                  obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                  obtain ⟨b8, _, hPlan⟩ := bind_ok_inv hPlan
                                  cases b8 with
                                  | true =>
                                    simp only [↓reduceIte] at hPlan
                                    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                    cases hHd : val1.has_delegate with
                                    | true =>
                                      rw [hHd] at hPlan; simp only [↓reduceIte] at hPlan
                                      obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                    | false =>
                                      rw [hHd] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                      cases hIn1 : val1.is_native with
                                      | true =>
                                        rw [hIn1] at hPlan; simp only [↓reduceIte] at hPlan
                                        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                      | false =>
                                        rw [hIn1] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                        by_cases hDel : (val1.delegated_amount != 0#u64) = true
                                        · rw [ite_eq_left hDel] at hPlan
                                          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                        · rw [ite_eq_right hDel] at hPlan
                                          cases hHca : val1.has_close_authority with
                                          | true =>
                                            rw [hHca] at hPlan; simp only [↓reduceIte] at hPlan
                                            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                          | false =>
                                            rw [hHca] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                            cases hIn2 : val2.is_native with
                                            | true =>
                                              rw [hIn2] at hPlan; simp only [↓reduceIte] at hPlan
                                              obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
                                            | false =>
                                              rw [hIn2] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                              have hSnd := withdrawal_plan_from_checked_values_v1_sound
                                                _ _ _ _ _ _ _ _ _ _ hPlan
                                              have hAi1Vault : ai1.key = sv.vaultKey :=
                                                hSnd.2.2.2.2.2.2.2.2.1.symm.trans hVaultKey
                                              obtain ⟨p0, p1, hp0, hp1, hf0, hf1⟩ := exact_five_first_two hFive
                                              cases Result.ok_injective (hAi0.symm.trans hf0)
                                              cases Result.ok_injective (hAi1.symm.trans hf1)
                                              have hMatch1 := indexed_match hEntry hp1
                                              have hS1Eq : s1.val = (sCur sv.vaultKey).copied_data.val := by
                                                have h1 := (sdk.borrowCarried.2.1 data1 s1 hs1).trans
                                                  (sdk.borrowCarried.1 ai1 data1 back7 hr7)
                                                rw [h1, ← hAi1Vault]
                                                exact hMatch1.2.2
                                              obtain ⟨arrTok, hArrTok, hNewTok⟩ :=
                                                parse_legacy_token_account_v1_mint (hval1 ▸ hr8)
                                              obtain ⟨arrInit, hArrInit, hNewInit⟩ := hMint.1
                                              have h165 : (sCur sv.vaultKey).copied_data.val.length = 165 := by
                                                simpa only [vec_deref_val] using hShape.2.2.1.1
                                              have hInitLen : 64 ≤ initial.copied_data.val.length := by
                                                have hCfgLen := congrArg List.length hShape.2.1
                                                unfold CustodyConfigBytes24 at hCfgLen
                                                simp only [vec_deref_val, List.length_append, List.length_take,
                                                  List.length_drop, h165] at hCfgLen
                                                omega
                                              have hTake32 := take32_eq_of_custodyConfigBytes24_eq
                                                (by omega) hInitLen hShape.2.1
                                              have hArrEq : arrTok = arrInit := array_ext_of_val_eq (by
                                                rw [← hArrTok, hS1Eq, hTake32, hArrInit])
                                              subst hArrEq
                                              have hMintKeyEq : val1.mint = sv.mintKey :=
                                                Result.ok_injective (hNewTok.symm.trans hNewInit)
                                              have hAi0Key : ai0.key = sv.mintKey :=
                                                hAi0Mint.trans (hVal1Mint.symm.trans hMintKeyEq)
                                              have hMatch0 := indexed_match hEntry hp0
                                              have hS0Eq : s0.val = (sCur sv.mintKey).copied_data.val := by
                                                have h0 := (sdk.borrowCarried.2.1 data0 s0 hs0).trans
                                                  (sdk.borrowCarried.1 ai0 data0 back2 hr2)
                                                rw [h0, ← hAi0Key]
                                                exact hMatch0.2.2
                                              have hDec0 := parse_legacy_mint_v1_decimals (hval0 ▸ hrM)
                                              rw [hS0Eq] at hDec0
                                              have hDecEq : val0.decimals = sv.decimals :=
                                                Option.some.inj (hDec0.symm.trans hMint.2.2.2.2)
                                              exact hSnd.2.2.2.2.2.2.2.2.2.2.2.1.trans hDecEq

/-- **Derived Legacy SPL `PoolSpendScaleMatch` from Pool Execution**:
for a legacy SPL vault (`.spl token sys incinerator sv initial`), given `SplVaultShape24` and
`SplMintDecimalsAt24 token sv initial sCur`, `PoolSpendScaleMatch` is DERIVED directly from
`processAtPhysicalW24` (`plan_custody_transfers_w24` + `plan_legacy_withdrawal_transfer_from_identity_v1`
+ `parse_legacy_token_account_v1` + `parse_legacy_mint_v1` + `AdoptedV1SdkRows24`). -/
theorem spl_poolSpendScaleMatch_of_processAtPhysicalW24
    {p token sys incinerator cb rb cl sCur sNext q} {sv : SplVaultSpec24} {initial : Copy}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hStep : processAtPhysicalW24 p sys (.spl token sys incinerator sv initial) cb cl sCur sNext (.spend q))
    (hShape : SplVaultShape24 p token sys sv initial sCur)
    (hMint : SplMintDecimalsAt24 token sv initial sCur) :
    PoolSpendScaleMatch (p := p) (.spl token sys incinerator sv initial) q := by
  obtain ⟨_, accounts, data, top, entry, link⟩ := hStep
  obtain ⟨_, length, dispatched⟩ :=
    V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  cases tag : classifyPoolMagic data <;> rw [tag] at link route <;> try exact False.elim link
  case as2i =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
    obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
      r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
      _, _, _, _, _, _, _, _, _, _⟩ :=
      write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
      link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
    cases he
  case as2d =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
      deposit_calls_exact h
    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
    cases he
  case as2c =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
      checkpoint_calls_exact h
    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
    cases he
  case asq2 =>
    obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact h
    obtain ⟨he, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, leg1, leg2, _⟩ :=
      link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
    cases he
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPlan, _, _, _, _, _, _, _⟩ := calls
    have hLegVault : ∀ {s1 s2 x}, SplLeg24 p token sys sv initial accounts m s1 s2 (some (.Spl x)) →
        x.vault = sv.vaultKey := by
      intro s1 s2 x hL
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hW⟩ := hL.1
      exact (withdrawal_plan_from_checked_values_v1_sound _ _ _ _ _ _ _ _ _ _ hW).2.2.2.2.2.2.2.2.1
    have hNatImpossible : ∀ {s1 s2 x},
        SplLeg24 p token sys sv initial accounts m s1 s2 (some (.Native x)) → False :=
      fun hL => hL.2
    unfold plan_custody_transfers_w24 at hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨feeAmt, hFeeAmt, hPlan⟩ := bind_ok_inv hPlan
    cases hPay : req.payment with
    | PrivateTransfer pt =>
      rw [hPay] at hPlan hFeeAmt
      have hFeeVal : feeAmt = pt.fee_amount := by
        unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hFeeAmt
        exact (Result.ok_injective hFeeAmt).symm
      subst hFeeVal
      by_cases hPos : pt.fee_amount > 0#u32
      · rw [ite_eq_left hPos] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        cases native with
        | true =>
          simp only [↓reduceIte] at hPlan
          split at hPlan
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨r0, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _v _hv
            cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
            exact False.elim (hNatImpossible leg2)
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨r0, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _v _hv
            cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
            exact False.elim (hNatImpossible leg2)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a0, ha0, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c0, _⟩, hc0, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a1, ha1, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c1, _⟩, hc1, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a2, ha2, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c2, _⟩, hc2, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a3, ha3, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c3, _⟩, hc3, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a4, ha4, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c4, _⟩, hc4, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r0, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr _hvr
          obtain ⟨sPart, hsPart, hPlan⟩ := bind_ok_inv hPlan
          have hsPartEq : sPart = Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4]) :=
            (Result.ok_injective hsPart).symm
          subst hsPartEq
          obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val hval
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          have hMatch5 : AccountsMatchState24 cb cl sCur
              (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) :=
            accountsMatch_make5
              ((sdk.accountClone a0 c0 _ hc0) ▸ indexed_match entry ha0)
              ((sdk.accountClone a1 c1 _ hc1) ▸ indexed_match entry ha1)
              ((sdk.accountClone a2 c2 _ hc2) ▸ indexed_match entry ha2)
              ((sdk.accountClone a3 c3 _ hc3) ▸ indexed_match entry ha3)
              ((sdk.accountClone a4 c4 _ hc4) ▸ indexed_match entry ha4)
          have hDec := plan_legacy_withdrawal_decimals_eq sdk hMatch5
            (hval ▸ hr1) (hLegVault leg2) hShape hMint
          exact ⟨rfl, by simp [planUnitScale, VaultCustodySpec.unitScale, hDec]⟩
      · rw [ite_eq_right hPos] at hPlan
        cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
        exact ⟨rfl, rfl⟩
    | Withdrawal ww =>
      rw [hPay] at hPlan hFeeAmt
      have hFeeVal : feeAmt = ww.fee_amount := by
        unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hFeeAmt
        exact (Result.ok_injective hFeeAmt).symm
      subst hFeeVal
      cases native with
      | true =>
        simp only [↓reduceIte] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r0, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _v _hv
        by_cases hPos : ww.fee_amount > 0#u32
        · rw [ite_eq_left hPos] at hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          split at hPlan
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _v1 _hv1
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            stepTry hPlan _vchk _hvchk
            split at hPlan
            · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
            · cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
              exact False.elim (hNatImpossible leg1)
          · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _v1 _hv1
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
            stepTry hPlan _vchk _hvchk
            split at hPlan
            · obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; exact False.elim (ok_err_ne_ok hPlan)
            · cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
              exact False.elim (hNatImpossible leg1)
        · rw [ite_eq_right hPos] at hPlan
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          exact False.elim (hNatImpossible leg1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨part0, hPart0, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r0, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr0 _hvr0
        obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
        obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val0 hval0
        by_cases hPos : ww.fee_amount > 0#u32
        · rw [ite_eq_left hPos] at hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a0, ha0, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c0, _⟩, hc0, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a1, ha1, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c1, _⟩, hc1, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a2, ha2, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c2, _⟩, hc2, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a3, ha3, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c3, _⟩, hc3, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨a4, ha4, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨⟨c4, _⟩, hc4, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨r2, _, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan _vr2 _hvr2
          obtain ⟨sPart1, hsPart1, hPlan⟩ := bind_ok_inv hPlan
          have hsPart1Eq : sPart1 = Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4]) :=
            (Result.ok_injective hsPart1).symm
          subst hsPart1Eq
          obtain ⟨r3, hr3, hPlan⟩ := bind_ok_inv hPlan; stepTry hPlan val1 hval1
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
          stepTry hPlan _vchk2 _hvchk2
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          have hDec0 := plan_legacy_withdrawal_decimals_eq sdk (slice_index_range_match entry hPart0)
            (hval0 ▸ hr1) (hLegVault leg1) hShape hMint
          have hMatch5 : AccountsMatchState24 cb cl sCur
              (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) :=
            accountsMatch_make5
              ((sdk.accountClone a0 c0 _ hc0) ▸ indexed_match entry ha0)
              ((sdk.accountClone a1 c1 _ hc1) ▸ indexed_match entry ha1)
              ((sdk.accountClone a2 c2 _ hc2) ▸ indexed_match entry ha2)
              ((sdk.accountClone a3 c3 _ hc3) ▸ indexed_match entry ha3)
              ((sdk.accountClone a4 c4 _ hc4) ▸ indexed_match entry ha4)
          have hVal1Vault : val1.vault = sv.vaultKey := by
            have := hLegVault leg2; simpa using this
          have hDec1 := plan_legacy_withdrawal_decimals_eq sdk hMatch5
            (hval1 ▸ hr3) hVal1Vault hShape hMint
          exact ⟨by simp [planUnitScale, VaultCustodySpec.unitScale, hDec0],
            by simp [planUnitScale, VaultCustodySpec.unitScale, hDec1]⟩
        · rw [ite_eq_right hPos] at hPlan
          cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
          have hDec0 := plan_legacy_withdrawal_decimals_eq sdk (slice_index_range_match entry hPart0)
            (hval0 ▸ hr1) (hLegVault leg1) hShape hMint
          exact ⟨by simp [planUnitScale, VaultCustodySpec.unitScale, hDec0], rfl⟩

private theorem if_prop_direct_err_inv {α ε : Type} {P : Prop} [Decidable P] {err : ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if P then ok (.Err err) else rest) = .ok (.Ok v)) :
    ¬ P ∧ rest = .ok (.Ok v) := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hP] at h; exact ⟨hP, h⟩

private theorem if_prop_err_inv {α ε : Type} {P : Prop} [Decidable P] {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if P then (do let pe ← peCall; ok (.Err pe)) else rest) = .ok (.Ok v)) :
    ¬ P ∧ rest = .ok (.Ok v) := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hP] at h
    exact ⟨hP, h⟩

private theorem if_bool_direct_err_inv {α ε : Type} {b : Bool} {err : ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then ok (.Err err) else rest) = .ok (.Ok v)) :
    b = false ∧ rest = .ok (.Ok v) := by
  cases b with
  | true => simp only [↓reduceIte] at h; exact False.elim (ok_err_ne_ok h)
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ⟨rfl, h⟩

private theorem if_bool_err_inv {α ε : Type} {b : Bool} {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then (do let pe ← peCall; ok (.Err pe)) else rest) = .ok (.Ok v)) :
    b = false ∧ rest = .ok (.Ok v) := by
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨rfl, h⟩

private theorem if_bool_ok_inv {α ε : Type} {b : Bool} {peCall : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then rest else (do let pe ← peCall; ok (.Err pe))) = .ok (.Ok v)) :
    b = true ∧ rest = .ok (.Ok v) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨rfl, h⟩

/-- Unfold `load_deposit_inputs_24` to expose the decoded `PairForestDepositW24Request`
(`dep.lane_id`, `dep.owner_key`, `dep.amount`), the lane account `a[1]`, and the
`compute_deposit_append_w24` call producing `(inputs.next_seq, inputs.next_root, inputs.next_lane_image)`. -/
theorem load_deposit_inputs_24_extract {p : PK} {a : Slice AI} {ix : Bytes}
    {inputs : pair_forest_w24.DepositInputs24}
    (hLoad : load_deposit_inputs_24 p a ix = .ok (.Ok inputs)) :
    ∃ (dep : pair_forest_w24.PairForestDepositW24Request) (masterAI : AI),
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok dep) ∧
      Slice.index_usize a 0#usize = .ok masterAI ∧
      inputs.amount = dep.amount ∧
      compute_deposit_append_w24 masterAI.key inputs.lane dep.lane_id dep.owner_key
        dep.amount inputs.master.identity.asset_id =
        .ok (.Ok (inputs.next_seq, inputs.next_root, inputs.next_lane_image)) := by
  unfold load_deposit_inputs_24 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv hLoad
  stepTry hLoad dep hDepOk
  obtain ⟨_, hLoad⟩ := if_prop_direct_err_inv hLoad
  obtain ⟨ai, hAi0, hLoad⟩ := bind_ok_inv hLoad
  obtain ⟨ai1, _, hLoad⟩ := bind_ok_inv hLoad
  obtain ⟨r1, _, hLoad⟩ := bind_ok_inv hLoad
  stepTry hLoad _v1 _h1
  obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv hLoad
  obtain ⟨⟨r2, _⟩, _, hLoad⟩ := bind_ok_inv hLoad
  cases r2 with
  | Err _ => exact False.elim (ok_err_ne_ok hLoad)
  | Ok v =>
    obtain ⟨s, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨r3, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨r4, _, hLoad⟩ := bind_ok_inv hLoad
    stepTry hLoad val1 _hVal1
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨b, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, hLoad⟩ := if_bool_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨b1, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
    obtain ⟨r5, _, hLoad⟩ := bind_ok_inv hLoad
    stepTry hLoad _v5 _h5
    obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv hLoad
    obtain ⟨⟨r6, _⟩, _, hLoad⟩ := bind_ok_inv hLoad
    cases r6 with
    | Err _ => exact False.elim (ok_err_ne_ok hLoad)
    | Ok v1 =>
      obtain ⟨s4, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨r7, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨r8, _, hLoad⟩ := bind_ok_inv hLoad
      stepTry hLoad val2 _hVal2
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨b2, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_ok_inv hLoad
      obtain ⟨b3, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
      obtain ⟨r9, hr9, hLoad⟩ := bind_ok_inv hLoad
      stepTry hLoad val3 hVal3
      obtain ⟨next_seq, next_root, next_lane_image⟩ := val3
      cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
      exact ⟨dep, ai, hDepOk ▸ hr, hAi0, rfl, hVal3 ▸ hr9⟩

/-- Executed `AS2D` Pool deposit provenance witness derived directly from `processAtPhysicalW24`:
exposes the decoded `PairForestDepositW24Request`, the `compute_deposit_append_w24` output,
and the `WriteAccountDataEffect24` writing `inputs.next_lane_image` to the lane account `a[1]`. -/
structure As2dExecution24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (amt : ℕ) : Type where
  a : Slice AI
  ix : Bytes
  dep : pair_forest_w24.PairForestDepositW24Request
  inputs : pair_forest_w24.DepositInputs24
  masterAI : AI
  laneAI : AI
  pgAI : AI
  adjusted : pair_forest_w24.DepositTransferPlan24
  wPage : pair_forest_w24.RootPageWrite24
  settled : State
  u : State
  entry : AccountsMatchState24 cb cl sCur a
  decDep : decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok dep)
  loadOk : load_deposit_inputs_24 p a ix = .ok (.Ok inputs)
  masterAt : Slice.index_usize a 0#usize = .ok masterAI
  laneAt : Slice.index_usize a 1#usize = .ok laneAI
  amtInEq : inputs.amount = dep.amount
  amtEq : amt = credits inputs.amount adjusted
  appendOk : compute_deposit_append_w24 masterAI.key inputs.lane dep.lane_id dep.owner_key
    dep.amount inputs.master.identity.asset_id =
    .ok (.Ok (inputs.next_seq, inputs.next_root, inputs.next_lane_image))
  preOwnerData : ∀ k, (sCur k).copied_owner = p →
    (settled k).copied_owner = p ∧ (settled k).copied_data = (sCur k).copied_data
  preNoForge : NonPoolNoPoolOwnedForgeRow24 p sCur settled
  pgWriteInfo : ∃ (page : Usize)
      (len : Option Usize) (mode : pair_forest_w24.DepositPageMode24)
      (j : Usize) (err : error.PoolV1ProgramError),
    write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) ∧
    (∀ hdr, mode = .SamePage hdr → len = none) ∧
    deposit_page_write_24 mode page laneAI.key inputs.lane.tree.root inputs.next_root
      inputs.next_seq = .ok (.Ok (j, wPage, err)) ∧
    Slice.index_usize a j = .ok pgAI
  laneWrite : WriteAccountDataEffect24 settled u laneAI 0#usize 928#usize
    (Array.to_slice inputs.next_lane_image)
  pageWrite : WriteRootPageEffectLink24 pgAI wPage u sNext

/-- Derive `As2dExecution24` directly from `processAtPhysicalW24 ... (.deposit amt)`. -/
theorem as2d_execution_of_processAtPhysicalW24 {p sys cb cl sCur sNext amt}
    {spec : VaultCustodySpec p}
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.deposit amt)) :
    Nonempty (As2dExecution24 p cb cl sCur sNext amt) := by
  have hComposeOD : ∀ {s0 s1 s2 : State},
      (∀ k, (s0 k).copied_owner = p → (s1 k).copied_owner = p ∧ (s1 k).copied_data = (s0 k).copied_data) →
      NonPoolNoPoolOwnedForgeRow24 p s0 s1 →
      (∀ k, (s1 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s1 k).copied_data) →
      NonPoolNoPoolOwnedForgeRow24 p s1 s2 →
      (∀ k, (s0 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s0 k).copied_data) ∧
      NonPoolNoPoolOwnedForgeRow24 p s0 s2 := by
    intro s0 s1 s2 h1 nf1 h2 nf2
    refine ⟨fun k h0 => ?_, fun k hNe0 hEq2 b hb => ?_⟩
    · obtain ⟨hO1, hD1⟩ := h1 k h0
      obtain ⟨hO2, hD2⟩ := h2 k hO1
      exact ⟨hO2, hD2.trans hD1⟩
    · by_cases hEq1 : (s1 k).copied_owner = p
      · obtain ⟨_, hD2⟩ := h2 k hEq1
        exact nf1 k hNe0 hEq1 b (hD2 ▸ hb)
      · exact nf2 k hEq1 hEq2 b hb
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, prep, settled, hA1, hNF1, hA2, hNF2, _, write⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
      obtain ⟨hLoad, hLaneAt, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls
      obtain ⟨dep, masterAI, hDecDep, hM0, hAmtIn, hApp⟩ := load_deposit_inputs_24_extract hLoad
      obtain ⟨ai, pg, j, wPage, hl, ⟨err, hDpw⟩, hpg, _, _, _⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ hWr
      cases Result.ok_injective (hLaneAt.symm.trans hl)
      obtain ⟨_, _, u, lw, pw⟩ := write _ _ _ _ hl ⟨err, hDpw⟩ hpg
      obtain ⟨hPreOD, hPreNF⟩ := hComposeOD
        (fun k hk => ⟨(hA1 k hk).1, (hA1 k hk).2.1⟩) hNF1
        (fun k hk => ⟨(hA2 k hk).1, (hA2 k hk).2.1⟩) hNF2
      have hSameNone : ∀ hdr, mode = .SamePage hdr → len = none := by
        intro hdr hM; subst hM
        unfold prepare_deposit_writable_page_24 at hPrepPage
        have hP := (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrepPage)).1)).2
        exact (Prod.mk.inj hP).1.symm
      exact ⟨⟨a, ix, dep, inp, masterAI, l, pg, adj, wPage, settled, u,
        entry, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,
        ⟨page, len, mode, j, err, hWr, hSameNone, hDpw, hpg⟩, lw, pw⟩⟩
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, prep, settled, hPrePhase, hSplPhase, _, write⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
      obtain ⟨hLoad, hLaneAt, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls
      obtain ⟨dep, masterAI, hDecDep, hM0, hAmtIn, hApp⟩ := load_deposit_inputs_24_extract hLoad
      obtain ⟨ai, pg, j, wPage, hl, ⟨err, hDpw⟩, hpg, _, _, _⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ hWr
      cases Result.ok_injective (hLaneAt.symm.trans hl)
      obtain ⟨_, _, u, lw, pw⟩ := write _ _ _ _ hl ⟨err, hDpw⟩ hpg
      have hPrepODNF : (∀ k, (sCur k).copied_owner = p → (prep k).copied_owner = p ∧ (prep k).copied_data = (sCur k).copied_data) ∧
          NonPoolNoPoolOwnedForgeRow24 p sCur prep := by
        cases mode with
        | SamePage _ =>
          have hEq : prep = sCur := hPrePhase
          subst hEq
          exact ⟨fun _ hk => ⟨hk, rfl⟩, fun _ hNe hEq' => False.elim (hNe hEq')⟩
        | FreshGenesis _ _ => exact ⟨fun k hk => ⟨(hPrePhase.1 k hk).1, (hPrePhase.1 k hk).2.1⟩, hPrePhase.2.1⟩
        | FreshRollover _ _ _ => exact ⟨fun k hk => ⟨(hPrePhase.1 k hk).1, (hPrePhase.1 k hk).2.1⟩, hPrePhase.2.1⟩
      cases adj with
      | Native _ => exact False.elim hSplPhase
      | Spl splPlan =>
        obtain ⟨_, _, hA2, hNF2, _, _, _⟩ := hSplPhase
        obtain ⟨hPreOD, hPreNF⟩ := hComposeOD hPrepODNF.1 hPrepODNF.2
          (fun k hk => ⟨(hA2 k hk).1, (hA2 k hk).2.1⟩) hNF2
        have hSameNone : ∀ hdr, mode = .SamePage hdr → len = none := by
          intro hdr hM; subst hM
          unfold prepare_deposit_writable_page_24 at hPrepPage
          have hP := (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrepPage)).1)).2
          exact (Prod.mk.inj hP).1.symm
        exact ⟨⟨a, ix, dep, inp, masterAI, l, pg, .Spl splPlan, wPage, settled, u,
          entry, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,
          ⟨page, len, mode, j, err, hWr, hSameNone, hDpw, hpg⟩, lw, pw⟩⟩

/-- Executed `AS2C` Pool checkpoint provenance witness derived directly from `processAtPhysicalW24`:
exposes `read_checkpoint_lanes_w24`, `encode_checkpoint_24 ck`, the pre-write CPI rows
(`AtomPoolOwnerWriteRow24`, `NonPoolNoPoolOwnedForgeRow24`), and the `WriteAccountDataEffect24`
writing the 200-byte encoded checkpoint `ckBytes` into `ckAI` (`a[9]`) and updating master `a[0]`. -/
structure As2cExecution24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) : Type where
  a : Slice AI
  ix : Bytes
  mAI : AI
  ckAI : AI
  master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  lanesSlice : Slice AI
  ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24
  ckBytes : Array U8 200#usize
  masterImage : Array U8 384#usize
  prep : State
  mid : State
  entry : AccountsMatchState24 cb cl sCur a
  masterAt : Slice.index_usize a 0#usize = .ok mAI
  ckAt : Slice.index_usize a 9#usize = .ok ckAI
  lanesAt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
    { start := 1#usize, «end» := 9#usize } = .ok lanesSlice
  readLanes : read_checkpoint_lanes_w24 p mAI.key master lanesSlice =
    .ok (.Ok (ck.global_root, ck.lane_sequences))
  masterBytesEq : AspisV2Pool.solana_pubkey.Pubkey.to_bytes mAI.key = .ok ck.master
  encCk : encode_checkpoint_24 ck = .ok ckBytes
  masterEnc : ∃ m' : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1,
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 m' =
      .ok (.Ok masterImage)
  preAtom : AtomPoolOwnerWriteRow24 p sCur prep
  preNoForge : NonPoolNoPoolOwnedForgeRow24 p sCur prep
  ckWrite : WriteAccountDataEffect24 prep mid ckAI 0#usize 200#usize (Array.to_slice ckBytes)
  masterWrite : WriteAccountDataEffect24 mid sNext mAI 0#usize 384#usize (Array.to_slice masterImage)

/-- Derive `As2cExecution24` directly from `processAtPhysicalW24 ... .checkpoint`. -/
theorem as2c_execution_of_processAtPhysicalW24 {p sys cb cl sCur sNext}
    {spec : VaultCustodySpec p}
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext .checkpoint) :
    Nonempty (As2cExecution24 p cb cl sCur sNext) := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨_, _, _, prep, mid, hAtom, hNoForge, _, cw, mw⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      obtain ⟨hm, hc, _, _, _, hLanesAt, hRead, hMBytes, _, _, _, hEnc, hMasterEnc, _⟩ := calls
      obtain ⟨_, _, hMEnc⟩ := hMasterEnc
      exact ⟨⟨a, ix, m, c, master, lanes, ck, bytes, image, prep, mid,
        entry, hm, hc, hLanesAt, hRead, hMBytes, hEnc, ⟨_, hMEnc⟩, hAtom, hNoForge, cw, mw⟩⟩
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨_, _, _, prep, mid, hAtom, hNoForge, _, _, cw, mw⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      obtain ⟨hm, hc, _, _, _, hLanesAt, hRead, hMBytes, _, _, _, hEnc, hMasterEnc, _⟩ := calls
      obtain ⟨_, _, hMEnc⟩ := hMasterEnc
      exact ⟨⟨a, ix, m, c, master, lanes, ck, bytes, image, prep, mid,
        entry, hm, hc, hLanesAt, hRead, hMBytes, hEnc, ⟨_, hMEnc⟩, hAtom, hNoForge, cw, mw⟩⟩

private theorem require_program_account_owner {ai : AI} {p : PK} {wr : Bool}
    (hEq : PoolPubkeyEqRow)
    (h : history.require_program_account ai p wr = .ok (.Ok ())) :
    ai.owner = p := by
  unfold history.require_program_account at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨hbFalse, _⟩ := if_bool_direct_err_inv h
  rw [hbFalse] at hb
  unfold core.cmp.impls.PartialEqShared.ne at hb
  dsimp only [solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey] at hb
  unfold core.cmp.PartialEq.ne.default at hb
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv hb
  have hEqFalse : (!eqB) = false := Result.ok_injective hNot
  have hEqTrue : eqB = true := by cases eqB <;> simp at hEqFalse ⊢
  obtain ⟨r, hr, hIff⟩ := hEq ai.owner p
  cases Result.ok_injective (hr.symm.trans hEqB)
  exact hIff.mp hEqTrue

private theorem m31_ne_default (a b : aspis_core.field.M31) :
    core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq a b =
      Result.ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private theorem all_eq_m31 (xs ys : List aspis_core.field.M31) (h : xs.length = ys.length) :
    List.allM (fun x : aspis_core.field.M31 × aspis_core.field.M31 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEq.ne.default
          aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq a b
        ok (!r)) (xs.zip ys) = Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons]
      rw [m31_ne_default a b, bind_ok]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem array_m31_ne_false_imp_eq {a b : Array aspis_core.field.M31 10#usize}
    (h : core.array.equality.PartialEqArray.ne
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv h
  have heq : core.array.equality.PartialEqArray.eq
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = Result.ok (decide (a.val = b.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hlen : a.length = b.length := by
      change a.val.length = b.val.length
      rw [a.property, b.property]
    rw [ite_eq_left hlen]
    exact all_eq_m31 a.val b.val (by rw [a.property, b.property])
  rw [heq] at hEqB
  cases Result.ok_injective hEqB
  have hDec : decide (¬decide (a.val = b.val) = true) = false := Result.ok_injective hNot
  have hVal : a.val = b.val := by
    by_contra hne
    simp [hne] at hDec
  exact array_ext_of_val_eq hVal

private theorem all_eq_u8_pool (xs ys : List U8) (h : xs.length = ys.length) :
    List.allM (fun x : U8 × U8 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEqU8.ne a b
        Result.ok (decide (¬ r = true))) (xs.zip ys) =
      Result.ok (decide (xs = ys)) := by
  have hfn : (fun x : U8 × U8 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEqU8.ne a b
        Result.ok (decide (¬ r = true))) = (fun p => Result.ok (decide (p.1 = p.2))) := by
    funext ⟨a, b⟩
    dsimp only
    simp only [core.cmp.impls.PartialEqU8.ne, liftFun2]
    by_cases h1 : a = b <;> simp [h1]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem array_u8_ne_false_imp_eq {n : Usize} {a b : Array U8 n}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv h
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hlen : a.length = b.length := by
      change a.val.length = b.val.length
      rw [a.property, b.property]
    rw [ite_eq_left hlen]
    exact all_eq_u8_pool a.val b.val (by rw [a.property, b.property])
  rw [heq] at hEqB
  cases Result.ok_injective hEqB
  have hDec : decide (¬decide (a.val = b.val) = true) = false := Result.ok_injective hNot
  have hVal : a.val = b.val := by
    by_contra hne
    simp [hne] at hDec
  exact array_ext_of_val_eq hVal

private theorem check_inputs_identity_w24_extract
    {masterKey ckptKey : PK}
    {master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    {ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    {lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {expectedLane : U8}
    (h : check_inputs_identity_w24 masterKey ckptKey master ckpt lane req expectedLane = .ok (.Ok ())) :
    aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root ∧
    lane.lane_id = expectedLane ∧
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ckpt.master ∧
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok lane.master := by
  unfold check_inputs_identity_w24 at h
  obtain ⟨pool, _, h⟩ := bind_ok_inv h
  obtain ⟨dep, _, h⟩ := bind_ok_inv h
  obtain ⟨aseq, _, h⟩ := bind_ok_inv h
  obtain ⟨anc, hAnc, h⟩ := bind_ok_inv h
  obtain ⟨aid, _, h⟩ := bind_ok_inv h
  obtain ⟨bad, _, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨hbFalse, h⟩ := if_bool_err_inv h
  have hPoolEq : pool = a := array_u8_ne_false_imp_eq (hbFalse ▸ hb)
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b2, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b3, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨a1, _, h⟩ := bind_ok_inv h
  obtain ⟨b4, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨hb5False, h⟩ := if_bool_err_inv h
  have hCkMasterEq : ckpt.master = pool := array_u8_ne_false_imp_eq (hb5False ▸ hb5)
  obtain ⟨b6, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b7, hb7, h⟩ := bind_ok_inv h
  obtain ⟨hb7False, h⟩ := if_bool_err_inv h
  have hRootEq : ckpt.global_root = anc := array_m31_ne_false_imp_eq (hb7False ▸ hb7)
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  obtain ⟨hb8False, h⟩ := if_bool_err_inv h
  have hLaneMasterEq : lane.master = pool := array_u8_ne_false_imp_eq (hb8False ▸ hb8)
  obtain ⟨hLaneBne, _⟩ := if_bool_err_inv h
  exact ⟨hRootEq ▸ hAnc, bne_eq_false_iff_eq.mp hLaneBne,
    by rw [hCkMasterEq, hPoolEq]; exact ha,
    by rw [hLaneMasterEq, hPoolEq]; exact ha⟩

/-- Unfold `decode_and_validate_inputs_w24` to PROVE from Pool execution + `AccountsMatchState24`
+ `sdk.pubkeyEq` + `sdk.borrowCarried`:
1. `a[0] = masterAI`, `a[1] = ckptAI`, `a[2] = laneAI`;
2. `(sCur masterAI.key).copied_owner = p` and physical bytes decode to `master`;
3. `(sCur ckptAI.key).copied_owner = p` and physical bytes decode to `ckpt : PairForestCheckpoint24`;
4. `(sCur laneAI.key).copied_owner = p`, `laneAI` borrows/derefs to `sLane` matching physical bytes
   and decoding to `lane : PairForestLaneState24`, with `Pubkey.to_bytes masterAI.key = .ok lane.master`;
5. `PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root`,
   `lane.lane_id = req.output_lane`, and `Pubkey.to_bytes masterAI.key = .ok ckpt.master`. -/
theorem decode_and_validate_inputs_w24_ckpt_and_lane
    {p sys cb rb cl sCur a req master lane}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hDec : decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane))) :
    ∃ (masterAI ckptAI laneAI : AI)
      (ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
      (vLane : core.cell.Ref (Slice U8))
      (bLane : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
      (sLane : Slice U8),
      Slice.index_usize a 0#usize = .ok masterAI ∧
      Slice.index_usize a 1#usize = .ok ckptAI ∧
      Slice.index_usize a 2#usize = .ok laneAI ∧
      (sCur masterAI.key).copied_owner = p ∧
      (∃ mSlice : Slice U8,
        mSlice.val = (sCur masterAI.key).copied_data.val ∧
        aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 mSlice =
          .ok (.Ok master)) ∧
      (sCur ckptAI.key).copied_owner = p ∧
      (∃ ckSlice : Slice U8,
        ckSlice.val = (sCur ckptAI.key).copied_data.val ∧
        aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode ckSlice = .ok (.Ok ckpt)) ∧
      (sCur laneAI.key).copied_owner = p ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data laneAI = .ok (.Ok vLane, bLane) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref vLane = .ok sLane ∧
      sLane.val = (sCur laneAI.key).copied_data.val ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLane = .ok (.Ok lane) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root ∧
      lane.lane_id = req.output_lane ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterAI.key = .ok ckpt.master ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterAI.key = .ok lane.master := by
  unfold decode_and_validate_inputs_w24 at hDec
  dsimp only at hDec
  obtain ⟨_, hDec⟩ := if_prop_direct_err_inv hDec
  obtain ⟨a0, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨b0, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_err_inv hDec
  obtain ⟨nf0, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨r0, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨r1, _, hDec⟩ := bind_ok_inv hDec
  stepTry hDec expLane _hExpLane
  obtain ⟨hOutBne, hDec⟩ := if_bool_err_inv hDec
  have hOutEq : req.output_lane = expLane := bne_eq_false_iff_eq.mp hOutBne
  obtain ⟨ai, hAi0, hDec⟩ := bind_ok_inv hDec
  obtain ⟨ai1, hAi1, hDec⟩ := bind_ok_inv hDec
  obtain ⟨ai2, hAi2, hDec⟩ := bind_ok_inv hDec
  obtain ⟨r2, hr2, hDec⟩ := bind_ok_inv hDec
  stepTry hDec _v2 hr2Ok
  have hMasterOwnAI : ai.owner = p := require_program_account_owner sdk.pubkeyEq (hr2Ok ▸ hr2)
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨⟨r3, back3⟩, hr3, hDec⟩ := bind_ok_inv hDec
  cases r3 with
  | Err _ => exact False.elim (ok_err_ne_ok hDec)
  | Ok v =>
    obtain ⟨s, hs, hDec⟩ := bind_ok_inv hDec
    obtain ⟨r4, hr4, hDec⟩ := bind_ok_inv hDec
    obtain ⟨r5, hr5, hDec⟩ := bind_ok_inv hDec
    stepTry hDec val1 hVal1
    have hMasterDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok val1) := by
      have hMap := map_err_ok_of_try (hVal1 ▸ hr5)
      rw [hMap] at hr4
      exact hr4
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨b1, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨b2, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_err_inv hDec
    obtain ⟨r6, hr6, hDec⟩ := bind_ok_inv hDec
    stepTry hDec _v6 hr6Ok
    have hCkOwnAI : ai1.owner = p := require_program_account_owner sdk.pubkeyEq (hr6Ok ▸ hr6)
    obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
    obtain ⟨⟨r7, back7⟩, hr7, hDec⟩ := bind_ok_inv hDec
    cases r7 with
    | Err _ => exact False.elim (ok_err_ne_ok hDec)
    | Ok v1 =>
      obtain ⟨s4, hs4, hDec⟩ := bind_ok_inv hDec
      obtain ⟨r8, hr8, hDec⟩ := bind_ok_inv hDec
      obtain ⟨r9, hr9, hDec⟩ := bind_ok_inv hDec
      stepTry hDec ckpt hCkptOk
      have hCkDec : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode s4 =
          .ok (.Ok ckpt) := by
        have hMap := map_err_ok_of_try (hCkptOk ▸ hr9)
        rw [hMap] at hr8
        exact hr8
      obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨b3, _, hDec⟩ := bind_ok_inv hDec
      obtain ⟨_, hDec⟩ := if_bool_ok_inv hDec
      obtain ⟨r10, hr10, hDec⟩ := bind_ok_inv hDec
      stepTry hDec _v10 hr10Ok
      have hLaneOwnAI : ai2.owner = p := require_program_account_owner sdk.pubkeyEq (hr10Ok ▸ hr10)
      obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
      obtain ⟨⟨r11, back11⟩, hr11, hDec⟩ := bind_ok_inv hDec
      cases r11 with
      | Err _ => exact False.elim (ok_err_ne_ok hDec)
      | Ok v2 =>
        obtain ⟨s9, hs9, hDec⟩ := bind_ok_inv hDec
        obtain ⟨r12, hr12, hDec⟩ := bind_ok_inv hDec
        obtain ⟨r13, hr13, hDec⟩ := bind_ok_inv hDec
        stepTry hDec val3 hVal3
        have hLaneDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s9 =
            .ok (.Ok val3) := by
          have hMap := map_err_ok_of_try (hVal3 ▸ hr13)
          rw [hMap] at hr12
          exact hr12
        obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
        obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
        obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
        obtain ⟨b4, _, hDec⟩ := bind_ok_inv hDec
        obtain ⟨_, hDec⟩ := if_bool_ok_inv hDec
        obtain ⟨r14, hr14, hDec⟩ := bind_ok_inv hDec
        stepTry hDec _v14 hr14Ok
        have hPairEq := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hDec))
        cases hPairEq.1
        cases hPairEq.2
        obtain ⟨hAncEq, hLaneEq, hMBytes, hLaneMBytes⟩ :=
          check_inputs_identity_w24_extract (hr14Ok ▸ hr14)
        have hMatchM := indexed_match hEntry hAi0
        have hMDataEq : s.val = (sCur ai.key).copied_data.val := by
          have hRefEq : rb v = cb ai.data := sdk.borrowCarried.1 ai v back3 hr3
          have hSliceEq : s = cb ai.data := (sdk.borrowCarried.2.1 v s hs).trans hRefEq
          rw [hSliceEq]; exact hMatchM.2.2
        have hMatchCk := indexed_match hEntry hAi1
        have hRefEq : rb v1 = cb ai1.data := sdk.borrowCarried.1 ai1 v1 back7 hr7
        have hSliceEq : s4 = cb ai1.data := (sdk.borrowCarried.2.1 v1 s4 hs4).trans hRefEq
        have hDataEq : s4.val = (sCur ai1.key).copied_data.val := by
          rw [hSliceEq]; exact hMatchCk.2.2
        have hMatchLane := indexed_match hEntry hAi2
        have hLaneDataEq : s9.val = (sCur ai2.key).copied_data.val := by
          have hRefEqL : rb v2 = cb ai2.data := sdk.borrowCarried.1 ai2 v2 back11 hr11
          have hSliceEqL : s9 = cb ai2.data := (sdk.borrowCarried.2.1 v2 s9 hs9).trans hRefEqL
          rw [hSliceEqL]; exact hMatchLane.2.2
        exact ⟨ai, ai1, ai2, ckpt, v2, back11, s9, hAi0, hAi1, hAi2,
          hMatchM.1.symm.trans hMasterOwnAI, ⟨s, hMDataEq, hMasterDec⟩,
          hMatchCk.1.symm.trans hCkOwnAI, ⟨s4, hDataEq, hCkDec⟩,
          hMatchLane.1.symm.trans hLaneOwnAI, hr11, hs9, hLaneDataEq, hLaneDec,
          hAncEq, hLaneEq.trans hOutEq.symm, hMBytes, hLaneMBytes⟩

/-- Executed `ASQ2` Pool spend provenance witness derived directly from `processAtPhysicalW24`:
exposes `masterAI` (`masterAI.key = q.master`), Pool-owned checkpoint account `ckptAI` decoding
to `ckpt` in `sCur` with `PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root`,
Pool-owned lane account `laneAI` with `lane.lane_id = req.output_lane` and borrowed slice `sLane`,
the adopted `Asq2VerifierCpiRow24` and `TerminalVerifierCpiReturn24`, and `WriteAccountDataEffect24`
writing the updated 928-byte `laneBytes` to `laneAI`. -/
structure Asq2Execution24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (q : Query) : Type where
  a : Slice AI
  ix : Bytes
  req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
  master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1
  ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24
  lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24
  layout : SpendLayout24
  masterAI : AI
  ckptAI : AI
  laneAI : AI
  vLane : core.cell.Ref (Slice U8)
  bLane : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit
  sLane : Slice U8
  laneBytes : Array U8 928#usize
  root : Array aspis_core.field.M31 10#usize
  idx : U64
  pgAI : AI
  wPage : pair_forest_w24.RootPageWrite24
  markAI : AI
  markImg : Slice U8
  settled : State
  u : State
  rSt : State
  entry : AccountsMatchState24 cb cl sCur a
  decReq : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode q.data = .ok (.Ok req)
  masterAt : Slice.index_usize a 0#usize = .ok masterAI
  masterEq : masterAI.key = q.master
  masterOwned : (sCur masterAI.key).copied_owner = p
  masterDecoded : ∃ mSlice : Slice U8,
    mSlice.val = (sCur masterAI.key).copied_data.val ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 mSlice =
      .ok (.Ok master)
  ckptAt : Slice.index_usize a 1#usize = .ok ckptAI
  ckptOwned : (sCur ckptAI.key).copied_owner = p
  ckptDecoded : ∃ ckSlice : Slice U8,
    ckSlice.val = (sCur ckptAI.key).copied_data.val ∧
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode ckSlice = .ok (.Ok ckpt)
  anchorEq : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root
  laneAt : Slice.index_usize a 2#usize = .ok laneAI
  laneOwned : (sCur laneAI.key).copied_owner = p
  laneBorrow : AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data laneAI =
    .ok (.Ok vLane, bLane)
  laneDeref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vLane = .ok sLane
  laneSliceVal : sLane.val = (sCur laneAI.key).copied_data.val
  laneDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLane = .ok (.Ok lane)
  laneIdEq : lane.lane_id = req.output_lane
  masterBytesEq : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterAI.key = .ok ckpt.master
  laneMasterBytesEq : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterAI.key = .ok lane.master
  cpiRow : Asq2VerifierCpiRow24 a layout q.data q.ret
  verCpi : TerminalVerifierCpiReturn24 a q.data layout q.ret
  verifyRet : verify_return_data_w24 req q.master lane q.ret = .ok (.Ok (laneBytes, root, idx))
  preOwnerData : ∀ k, (sCur k).copied_owner = p →
    (settled k).copied_owner = p ∧ (settled k).copied_data = (sCur k).copied_data
  preNoForge : NonPoolNoPoolOwnedForgeRow24 p sCur settled
  pgWriteInfo : ∃ (oldRoot : Array aspis_core.field.M31 10#usize)
      (mode : pair_forest_w24.SpendPageMode24) (nfB : Array U8 40#usize)
      (mIdx : Usize) (cLen : Option Usize) (j : Usize) (err : error.PoolV1ProgramError),
    write_terminal_state_w24 a oldRoot laneBytes root idx mode nfB mIdx cLen = .ok (.Ok ()) ∧
    terminal_page_write_24 mode laneAI.key oldRoot root idx = .ok (.Ok (j, wPage, err)) ∧
    Slice.index_usize a j = .ok pgAI
  laneWrite : WriteAccountDataEffect24 settled u laneAI 0#usize 928#usize (Array.to_slice laneBytes)
  pageWrite : WriteRootPageEffectLink24 pgAI wPage u rSt
  markLen : (rSt markAI.key).copied_data.val.length = 48
  markWrite : WriteAccountDataEffect24 rSt sNext markAI 0#usize 48#usize markImg

/-- Derive `Asq2Execution24` directly from `processAtPhysicalW24 ... (.spend q)` and adopted SDK rows. -/
theorem asq2_execution_of_processAtPhysicalW24 {p sys cb rb cl sCur sNext q}
    {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.spend q)) :
    Nonempty (Asq2Execution24 p cb cl sCur sNext q) := by
  have hComposeOD : ∀ {s0 s1 s2 : State},
      (∀ k, (s0 k).copied_owner = p → (s1 k).copied_owner = p ∧ (s1 k).copied_data = (s0 k).copied_data) →
      NonPoolNoPoolOwnedForgeRow24 p s0 s1 →
      (∀ k, (s1 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s1 k).copied_data) →
      NonPoolNoPoolOwnedForgeRow24 p s1 s2 →
      (∀ k, (s0 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s0 k).copied_data) ∧
      NonPoolNoPoolOwnedForgeRow24 p s0 s2 := by
    intro s0 s1 s2 h1 nf1 h2 nf2
    refine ⟨fun k h0 => ?_, fun k hNe0 hEq2 b hb => ?_⟩
    · obtain ⟨hO1, hD1⟩ := h1 k h0
      obtain ⟨hO2, hD2⟩ := h2 k hO1
      exact ⟨hO2, hD2.trans hD1⟩
    · by_cases hEq1 : (s1 k).copied_owner = p
      · obtain ⟨_, hD2⟩ := h2 k hEq1
        exact nf1 k hNe0 hEq1 b (hD2 ▸ hb)
      · exact nf2 k hEq1 hEq2 b hb
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, hCpiRow, prep, mid, settled, hAtom, hNoForge, _, hLeg1, hLeg2, writes⟩ :=
        link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
          m marker payer system w f nf serial len ret bytes root idx calls
      cases he
      obtain ⟨_, _, _, _, _, _, _, hDecReq, hDecVal, _, _, _, _, _, hM0, _, _, _, _, _, _, _,
        hVerCpi, hVerRet, _, hWrite⟩ := calls
      obtain ⟨masterAI, ckptAI, laneAI, ckpt, vLane, bLane, sLane,
        hAi0, hAi1, hAi2, hMOwn, hMDec, hCkOwn, hCkDec,
        hLOwn, hLBor, hLDer, hLVal, hLDec, hAncEq, hLaneEq, hMBytes, hLaneMBytes⟩ :=
        decode_and_validate_inputs_w24_ckpt_and_lane sdk entry hDecVal
      cases Result.ok_injective (hM0.symm.trans hAi0)
      obtain ⟨l, pg, m', j, wPage, bMark, hl, ⟨err, hTpw⟩, hpg, hm', img, _, _, mwCall, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ hWrite
      cases Result.ok_injective (hAi2.symm.trans hl)
      obtain ⟨_, _, _, u, rSt, lw, pw, _, hMarkLen, mw⟩ :=
        writes _ _ _ _ _ _ hl ⟨err, hTpw⟩ hpg hm' img mwCall
      have hLegNat : ∀ {s1 s2 x}, Leg p m ⟨vaultKey, true⟩ s1 s2 x →
          (∀ k, (s1 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s1 k).copied_data) ∧
          NonPoolNoPoolOwnedForgeRow24 p s1 s2 := by
        intro s1 s2 x hL
        rcases x with _ | (spl | nat)
        · change s1 = s2 at hL; subst hL
          exact ⟨fun _ hk => ⟨hk, rfl⟩, fun _ hNe hEq => False.elim (hNe hEq)⟩
        · exact False.elim (Bool.noConfusion hL.1)
        · obtain ⟨_, vAI, dAI, _, _, _, hTr⟩ := hL
          have hAll : ∀ k, (s2 k).copied_owner = (s1 k).copied_owner ∧ (s2 k).copied_data = (s1 k).copied_data := by
            intro k
            by_cases h1 : k = vAI.key
            · subst h1; exact ⟨hTr.2.2.1, hTr.2.2.2.1⟩
            · by_cases h2 : k = dAI.key
              · subst h2; exact ⟨hTr.2.2.2.2.2.1, hTr.2.2.2.2.2.2.1⟩
              · rw [hTr.2.2.2.2.2.2.2.2 k h1 h2]; exact ⟨rfl, rfl⟩
          exact ⟨fun k hk => ⟨(hAll k).1.trans hk, (hAll k).2⟩,
                 fun k hNe hEq => False.elim (hNe ((hAll k).1.symm.trans hEq))⟩
      obtain ⟨hL1OD, hL1NF⟩ := hLegNat hLeg1
      obtain ⟨hL2OD, hL2NF⟩ := hLegNat hLeg2
      obtain ⟨hMidOD, hMidNF⟩ := hComposeOD (fun k hk => ⟨(hAtom k hk).1, (hAtom k hk).2.1⟩) hNoForge hL1OD hL1NF
      obtain ⟨hPreOD, hPreNF⟩ := hComposeOD hMidOD hMidNF hL2OD hL2NF
      exact ⟨⟨a, ix, req, master, ckpt, lane, layout, m, ckptAI, laneAI, vLane, bLane, sLane,
        bytes, root, idx, pg, wPage, m', bMark, settled, u, rSt,
        entry, hDecReq, hM0, rfl, hMOwn, hMDec, hAi1, hCkOwn, hCkDec, hAncEq,
        hAi2, hLOwn, hLBor, hLDer, hLVal, hLDec, hLaneEq, hMBytes, hLaneMBytes,
        hCpiRow, hVerCpi, hVerRet, hPreOD, hPreNF,
        ⟨lane.tree.root, layout.page, serial, layout.marker_index, len, j, err, hWrite, hTpw, hpg⟩,
        lw, pw, hMarkLen, mw⟩⟩
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      cases he
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨he, hCpiRow, prep0, verInfos, prep, mid, settled, hAtom, hNoForge,
        _, _, _, _, _, _, _, _, hLeg1, hLeg2, writes⟩ :=
        link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
          m marker payer system w f nf serial len ret bytes root idx calls
      cases he
      obtain ⟨_, _, _, _, _, _, _, hDecReq, hDecVal, _, _, _, _, _, hM0, _, _, _, _, _, _, _,
        hVerCpi, hVerRet, _, hWrite⟩ := calls
      obtain ⟨masterAI, ckptAI, laneAI, ckpt, vLane, bLane, sLane,
        hAi0, hAi1, hAi2, hMOwn, hMDec, hCkOwn, hCkDec,
        hLOwn, hLBor, hLDer, hLVal, hLDec, hAncEq, hLaneEq, hMBytes, hLaneMBytes⟩ :=
        decode_and_validate_inputs_w24_ckpt_and_lane sdk entry hDecVal
      cases Result.ok_injective (hM0.symm.trans hAi0)
      obtain ⟨l, pg, m', j, wPage, bMark, hl, ⟨err, hTpw⟩, hpg, hm', img, _, _, mwCall, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ hWrite
      cases Result.ok_injective (hAi2.symm.trans hl)
      obtain ⟨_, _, _, u, rSt, lw, pw, _, hMarkLen, mw⟩ :=
        writes _ _ _ _ _ _ hl ⟨err, hTpw⟩ hpg hm' img mwCall
      have hLegSpl : ∀ {s1 s2 x}, SplLeg24 p token sys' sv initial a m s1 s2 x →
          (∀ k, (s1 k).copied_owner = p → (s2 k).copied_owner = p ∧ (s2 k).copied_data = (s1 k).copied_data) ∧
          NonPoolNoPoolOwnedForgeRow24 p s1 s2 := by
        intro s1 s2 x hL
        rcases x with _ | (spl | nat)
        · have hEq : s1 = s2 := hL.1; subst hEq
          exact ⟨fun _ hk => ⟨hk, rfl⟩, fun _ hNe hEq' => False.elim (hNe hEq')⟩
        · exact ⟨fun k hk => ⟨(hL.1.2.1 k hk).1, (hL.1.2.1 k hk).2.1⟩, hL.2.2.1⟩
        · exact False.elim hL.2
      obtain ⟨hL1OD, hL1NF⟩ := hLegSpl hLeg1
      obtain ⟨hL2OD, hL2NF⟩ := hLegSpl hLeg2
      obtain ⟨hMidOD, hMidNF⟩ := hComposeOD (fun k hk => ⟨(hAtom k hk).1, (hAtom k hk).2.1⟩) hNoForge hL1OD hL1NF
      obtain ⟨hPreOD, hPreNF⟩ := hComposeOD hMidOD hMidNF hL2OD hL2NF
      exact ⟨⟨a, ix, req, master, ckpt, lane, layout, m, ckptAI, laneAI, vLane, bLane, sLane,
        bytes, root, idx, pg, wPage, m', bMark, settled, u, rSt,
        entry, hDecReq, hM0, rfl, hMOwn, hMDec, hAi1, hCkOwn, hCkDec, hAncEq,
        hAi2, hLOwn, hLBor, hLDer, hLVal, hLDec, hLaneEq, hMBytes, hLaneMBytes,
        hCpiRow, hVerCpi, hVerRet, hPreOD, hPreNF,
        ⟨lane.tree.root, layout.page, serial, layout.marker_index, len, j, err, hWrite, hTpw, hpg⟩,
        lw, pw, hMarkLen, mw⟩⟩

/-- Combine `Asq2Execution24` with `E.authorised`: proves directly from translated Pool +
Verifier code that the validated model `anchorRoot` matches `exec.ckpt.global_root` of the
Pool-owned checkpoint account `exec.ckptAI` read from `sCur`. -/
theorem authorised_anchor_matches_pool_checkpoint {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {s : Sample R h Q} {sCur sNext : State}
    {q : Query} {i : Fin k}
    (exec : Asq2Execution24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q)
    (auth : E.authorised s q i)
    (hVal : V2.Sound.IOP.Payment.validate (E.offer s i).pay =
      some (E.offer s i).pay.toStatement) :
    V2.Refine.OnlineProof.DigestM31Match exec.ckpt.global_root
      (publicPaymentOfValidated (E.offer s i).pay _ hVal).anchorRoot :=
  authorised_anchor_matches_pool_req auth hVal exec.decReq exec.anchorEq

/-- Executed `AS2D` Pool-to-ledger deposit anchor: ties `(masterKey, laneId, owner, val, assetId, salt)`
directly to the decoded `PairForestDepositW24Request`, master `identity.asset_id`, deterministic
Faerie Gold deposit salt `v2FaerieSaltSpec.depositSalt`, and `WriteAccountDataEffect24` of
`exec.inputs.next_lane_image` from `as2d_execution_of_processAtPhysicalW24`.
Owner-key canonicality (`DigestM31Match exec.dep.owner_key owner`) and full Poseidon2-24
commitment/append refinement (`compute_deposit_append_w24`) are NOT assumed here: both are
proved in `as2d_deposit_link_refines_model`. -/
def As2dDepositLink24 {p : PK} (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (masterKey : PK) (sCur sNext : State) (amt : ℕ)
    (laneId : Fin 8) (owner : Digest24) (val : Fin (2 ^ 30))
    (assetId : M24) (salt : Digest24) : Prop :=
  ∃ exec : As2dExecution24 p cb cl sCur sNext amt,
    exec.masterAI.key = masterKey ∧
    exec.dep.lane_id.val = laneId.val ∧
    exec.dep.amount.val = val.val ∧
    digest24OfArray exec.dep.owner_key = owner ∧
    (exec.inputs.master.identity.asset_id.val : M24) = assetId ∧
    v2FaerieSaltSpec.depositSalt laneId.val exec.inputs.lane.tree.next_leaf_index.val = salt ∧
    amt = val.val * spec.unitScale

/-- **Derived `AS2D` Byte-Level Poseidon2-24 Deposit Refinement**:
from `As2dDepositLink24`, PROVES owner-key `DigestM31Match` and full byte-level refinement of
`compute_deposit_append_w24` (salt derivation matching `salt`, note commitment matching
`modelPoseidon24Ops.noteCommitment owner val assetId salt`, Option B3 pair-leaf compression
matching `pairLeafCompress24 ... zeroDigest24 false`, `append_one_24_pool` preserving
`TreeFrontierInv24` with canonical `next_root`, and exact 928-byte `PairForestLaneState24.encode`). -/
theorem as2d_deposit_link_refines_model {p : PK} {spec : VaultCustodySpec p}
    {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {masterKey : PK} {sCur sNext : State} {amt : ℕ}
    {laneId : Fin 8} {owner : Digest24} {val : Fin (2 ^ 30)}
    {assetId : M24} {salt : Digest24}
    (hDep : As2dDepositLink24 spec cb cl masterKey sCur sNext amt laneId owner val assetId salt) :
    let modelCm : Digest24 :=
      modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt
    let modelLeaf : Digest24 := pairLeafCompress24 modelPoseidon24Ops modelCm zeroDigest24 false
    ∃ exec : As2dExecution24 p cb cl sCur sNext amt,
      exec.masterAI.key = masterKey ∧
      V2.Refine.OnlineProof.DigestM31Match exec.dep.owner_key owner ∧
      exec.inputs.lane.tree.next_leaf_index.val < 2 ^ 20 ∧
      exec.inputs.next_seq.val = exec.inputs.lane.tree.next_leaf_index.val + 1 ∧
      DigestCanonical exec.inputs.next_root ∧
      ∃ (saltArr cmArr leafArr : Array aspis_core.field.M31 10#usize)
        (tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24)
        (masterBytes : Array U8 32#usize),
        pair_forest_w24.derive_deposit_salt_24_pool exec.dep.lane_id
          exec.inputs.lane.tree.next_leaf_index = .ok saltArr ∧
        V2.Refine.OnlineProof.DigestM31Match saltArr salt ∧
        pair_forest_w24.note_commitment_24_pool exec.dep.owner_key exec.dep.amount
          exec.inputs.master.identity.asset_id saltArr = .ok cmArr ∧
        V2.Refine.OnlineProof.DigestM31Match cmArr modelCm ∧
        pair_forest_w24.pair_leaf_compress_24_pool cmArr
          (Array.repeat 10#usize aspis_core.field.M31.ZERO) false = .ok leafArr ∧
        V2.Refine.OnlineProof.DigestM31Match leafArr modelLeaf ∧
        pair_forest_w24.append_one_24_pool exec.inputs.lane.tree leafArr = .ok (.Ok tree') ∧
        tree'.next_leaf_index = exec.inputs.next_seq ∧
        tree'.root = exec.inputs.next_root ∧
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes exec.masterAI.key = .ok masterBytes ∧
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { exec.inputs.lane with master := masterBytes, lane_id := exec.dep.lane_id, tree := tree' } =
          .ok exec.inputs.next_lane_image ∧
        (∀ leaves, TreeFrontierInv24 leaves exec.inputs.lane.tree →
          TreeFrontierInv24 (leaves ++ [modelLeaf]) tree' ∧
          V2.Refine.OnlineProof.DigestM31Match exec.inputs.next_root
            (subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [modelLeaf]))) := by
  dsimp only
  obtain ⟨exec, hMasterEq, hLaneId, hAmtVal, hOwnerEq, hAssetEq, hSaltEq, _⟩ := hDep
  obtain ⟨hOwnerCan, _, hAmtLt30, _, _⟩ := decode_pair_forest_deposit_w24_bounds exec.decDep
  have hAmtCan : exec.dep.amount.val < P24 := by unfold P24; omega
  have hAssetCan : exec.inputs.master.identity.asset_id.val < P24 :=
    load_deposit_inputs_24_asset_can exec.loadOk
  have hRef := compute_deposit_append_w24_refines_model hAmtCan hAssetCan exec.appendOk
  rw [hLaneId, hAmtVal, hOwnerEq, hAssetEq, hSaltEq] at hRef
  exact ⟨exec, hMasterEq, digestM31Match_of_canonical hOwnerCan hOwnerEq, hRef⟩

/-- **Cross-transaction lane persistence invariant (`AllPoolLanesAuthentic24`)**:
1. Every Pool-owned account whose bytes decode via `PairForestLaneState24.decode` to `ln`
   for `masterKey` (`Pubkey.to_bytes masterKey = .ok ln.master`) satisfies `ln.lane_id < 8`
   and `TreeFrontierInv24 (lanes ln.lane_id) ln.tree`;
2. Lane-account key uniqueness per `(masterKey, lane_id)`: two Pool-owned lane accounts for
   `masterKey` with the same `lane_id` have identical account keys;
3. Master-initialized guard: if any Pool-owned lane account for `masterKey` exists or any
   model lane `lanes l` is nonempty, then `masterKey` is Pool-owned with byte 0 `'A'` (`65#u8`,
   preventing `AS2I`'s `plan_fresh_program_pda` from re-initializing `masterKey`).

Derived inductively across `AS2I`, `AS2D`, `AS2C`, `ASQ2` (via adopted `Asq2VerifierCpiRow24`),
interleaved non-Pool roots (`AtomPoolOwnerWriteRow24` + `NonPoolNoPoolOwnedForgeRow24`),
fee preprocessing (`PreprocessFeePayerOwnerRow24`), and rollbacks (`FailedTransactionRollbackRow24`),
discharging `CheckpointLanesRootMatch24` as a premise of `As2cCheckpointLink24`. -/
def AllPoolLanesAuthentic24 (p masterKey : PK)
    (lanes : Fin 8 → List Digest24) (st : State) : Prop :=
  (∀ (k : PK) (sl : Slice U8) (ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
    (st k).copied_owner = p →
    sl.val = (st k).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master →
    ∃ hlt : ln.lane_id.val < 8, TreeFrontierInv24 (lanes ⟨ln.lane_id.val, hlt⟩) ln.tree) ∧
  (∀ (k1 k2 : PK) (sl1 sl2 : Slice U8)
      (ln1 ln2 : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
    (st k1).copied_owner = p → sl1.val = (st k1).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl1 = .ok (.Ok ln1) →
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln1.master →
    (st k2).copied_owner = p → sl2.val = (st k2).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl2 = .ok (.Ok ln2) →
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln2.master →
    ln1.lane_id = ln2.lane_id → k1 = k2) ∧
  ((∃ (k : PK) (sl : Slice U8) (ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
      (st k).copied_owner = p ∧ sl.val = (st k).copied_data.val ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master) ∨
    (∃ l : Fin 8, lanes l ≠ []) →
    (st masterKey).copied_owner = p ∧ (st masterKey).copied_data.val[0]? = some 65#u8)

/-- Genesis base-state condition matching `lanes = fun _ => []`: either no Pool-owned lane
accounts exist yet (pre-`AS2I`), or `AS2I` has already initialized empty genesis lanes for
`masterKey` (`TreeFrontierInv24 []`, unique keys per lane, and initialized master). -/
def EmptyPoolLanesAt24 (p masterKey : PK) (st : State) : Prop :=
  AllPoolLanesAuthentic24 p masterKey (fun _ => []) st

/-- Pre-`AS2I` genesis condition: no Pool-owned account in `st` decodes as `PairForestLaneState24`. -/
def NoPoolLanesAt24 (p : PK) (st : State) : Prop :=
  ∀ (k : PK) (sl : Slice U8) (ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24),
    (st k).copied_owner = p →
    sl.val = (st k).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl ≠ .ok (.Ok ln)

theorem emptyPoolLanesAt24_of_noPoolLanes {p masterKey sInit}
    (hNoLanes : NoPoolLanesAt24 p sInit) :
    EmptyPoolLanesAt24 p masterKey sInit :=
  ⟨fun k sl ln hOwn hSl hDec _ => False.elim (hNoLanes k sl ln hOwn hSl hDec),
   fun k1 _ sl1 _ ln1 _ hOwn1 hSl1 hDec1 _ _ _ _ _ _ => False.elim (hNoLanes k1 sl1 ln1 hOwn1 hSl1 hDec1),
   fun h => by
     rcases h with ⟨k, sl, ln, hOwn, hSl, hDec, _⟩ | ⟨_, hNe⟩
     · exact False.elim (hNoLanes k sl ln hOwn hSl hDec)
     · exact False.elim (hNe rfl)⟩

private theorem slice_ext_of_val_eq_oh {s1 s2 : Slice U8} (h : s1.val = s2.val) : s1 = s2 := by
  cases s1 with
  | mk len1 list1 h1 =>
    cases s2 with
    | mk len2 list2 h2 =>
      have hLenOf : ∀ {m : Nat} (x : Data.ListN.ListN U8 m), x.toList.length = m := by
        intro m x; induction x with
        | nil => rfl
        | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
      have hList : list1.toList = list2.toList := h
      have hLen : len1 = len2 := by
        have hEqL := congrArg List.length hList
        rw [hLenOf list1, hLenOf list2] at hEqL
        exact hEqL
      subst hLen
      have hLN : ∀ {m : Nat} (x y : Data.ListN.ListN U8 m), x.toList = y.toList → x = y := by
        intro m x y hxy
        induction m with
        | zero => cases x; cases y; rfl
        | succ k ih =>
          cases x with
          | cons hx tx =>
            cases y with
            | cons hy ty =>
              cases List.cons.inj hxy with
              | intro ha hb => subst ha; rw [ih tx ty hb]
      cases hLN list1 list2 hList
      rfl

/-- **Derived `CheckpointLanesRootMatch24`**: from `AllPoolLanesAuthentic24 p masterKey lanes sCur`
and an executed `read_checkpoint_lanes_w24 p masterKey master lanesSlice = .ok (.Ok (globalRoot, seqs))`,
PROVES `CheckpointLanesRootMatch24 sCur lanesSlice lanes` directly (discharging it as a premise). -/
theorem checkpointLanesRootMatch_of_allPoolLanesAuthentic
    {p sys cb rb cl sCur masterKey master lanesSlice globalRoot seqs}
    {lanes : Fin 8 → List Digest24}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hSubEntry : AccountsMatchState24 cb cl sCur lanesSlice)
    (hRead : read_checkpoint_lanes_w24 p masterKey master lanesSlice = .ok (.Ok (globalRoot, seqs)))
    (hLaneAuth : AllPoolLanesAuthentic24 p masterKey lanes sCur) :
    CheckpointLanesRootMatch24 sCur lanesSlice lanes := by
  have hOne : ∀ (l : Fin 8) (idx : Usize) (ai : AI) (s : Slice U8)
      (st : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
      (r : Array aspis_core.field.M31 10#usize) (seq : U64) (exp : U8),
      idx.val = l.val → exp.val = l.val →
      Slice.index_usize lanesSlice idx = .ok ai →
      decode_checkpoint_lane_one_24 p masterKey ai exp = .ok (.Ok (r, seq)) →
      s.val = (sCur ai.key).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok st) →
      digest24OfArray st.tree.root =
        subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (lanes l) := by
    intro l idx ai s st r seq exp _ hExpVal hIdx hDecOne hSlVal hDecSt
    obtain ⟨hOwn, s0, st0, hS0Val, hDec0, hMasterBytes, hLaneIdEq, _, _⟩ :=
      decode_checkpoint_lane_one_24_extract sdk hSubEntry hIdx hDecOne
    have hSlEq : s = s0 := slice_ext_of_val_eq_oh (hSlVal.trans hS0Val.symm)
    subst hSlEq
    have hStEq : st = st0 := core.result.Result.Ok.inj (Result.ok_injective (hDecSt.symm.trans hDec0))
    subst hStEq
    obtain ⟨hlt, hInv⟩ := hLaneAuth.1 ai.key s st hOwn hS0Val hDec0 hMasterBytes
    have hFinEq : (⟨st.lane_id.val, hlt⟩ : Fin 8) = l := Fin.ext (by simp [hLaneIdEq, hExpVal])
    rw [hFinEq] at hInv
    exact hInv.2.2.1
  unfold read_checkpoint_lanes_w24 at hRead
  obtain ⟨ai0, hai0, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r0, hr0, hRead⟩ := bind_ok_inv hRead
  cases r0 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v0 =>
  obtain ⟨root0, seq0⟩ := v0
  dsimp only at hRead
  obtain ⟨ai1, hai1, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r1, hr1, hRead⟩ := bind_ok_inv hRead
  cases r1 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v1 =>
  obtain ⟨root1, seq1⟩ := v1
  dsimp only at hRead
  obtain ⟨ai2, hai2, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r2, hr2, hRead⟩ := bind_ok_inv hRead
  cases r2 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v2 =>
  obtain ⟨root2, seq2⟩ := v2
  dsimp only at hRead
  obtain ⟨ai3, hai3, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r3, hr3, hRead⟩ := bind_ok_inv hRead
  cases r3 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v3 =>
  obtain ⟨root3, seq3⟩ := v3
  dsimp only at hRead
  obtain ⟨ai4, hai4, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r4, hr4, hRead⟩ := bind_ok_inv hRead
  cases r4 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v4 =>
  obtain ⟨root4, seq4⟩ := v4
  dsimp only at hRead
  obtain ⟨ai5, hai5, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r5, hr5, hRead⟩ := bind_ok_inv hRead
  cases r5 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v5 =>
  obtain ⟨root5, seq5⟩ := v5
  dsimp only at hRead
  obtain ⟨ai6, hai6, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r6, hr6, hRead⟩ := bind_ok_inv hRead
  cases r6 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v6 =>
  obtain ⟨root6, seq6⟩ := v6
  dsimp only at hRead
  obtain ⟨ai7, hai7, hRead⟩ := bind_ok_inv hRead
  obtain ⟨r7, hr7, hRead⟩ := bind_ok_inv hRead
  cases r7 with
  | Err _ => exact False.elim (ok_err_ne_ok hRead)
  | Ok v7 =>
  obtain ⟨root7, seq7⟩ := v7
  intro l idx ai s st hIdxVal hIdxAt hSlVal hDecSt
  fin_cases l
  · have hEq : idx = 0#usize := UScalar.val_eq_imp idx 0#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai0)
    exact hOne 0 0#usize ai0 s st root0 seq0 0#u8 rfl rfl hai0 hr0 hSlVal hDecSt
  · have hEq : idx = 1#usize := UScalar.val_eq_imp idx 1#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai1)
    exact hOne 1 1#usize ai1 s st root1 seq1 1#u8 rfl rfl hai1 hr1 hSlVal hDecSt
  · have hEq : idx = 2#usize := UScalar.val_eq_imp idx 2#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai2)
    exact hOne 2 2#usize ai2 s st root2 seq2 2#u8 rfl rfl hai2 hr2 hSlVal hDecSt
  · have hEq : idx = 3#usize := UScalar.val_eq_imp idx 3#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai3)
    exact hOne 3 3#usize ai3 s st root3 seq3 3#u8 rfl rfl hai3 hr3 hSlVal hDecSt
  · have hEq : idx = 4#usize := UScalar.val_eq_imp idx 4#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai4)
    exact hOne 4 4#usize ai4 s st root4 seq4 4#u8 rfl rfl hai4 hr4 hSlVal hDecSt
  · have hEq : idx = 5#usize := UScalar.val_eq_imp idx 5#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai5)
    exact hOne 5 5#usize ai5 s st root5 seq5 5#u8 rfl rfl hai5 hr5 hSlVal hDecSt
  · have hEq : idx = 6#usize := UScalar.val_eq_imp idx 6#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai6)
    exact hOne 6 6#usize ai6 s st root6 seq6 6#u8 rfl rfl hai6 hr6 hSlVal hDecSt
  · have hEq : idx = 7#usize := UScalar.val_eq_imp idx 7#usize hIdxVal
    subst hEq; cases Result.ok_injective (hIdxAt.symm.trans hai7)
    exact hOne 7 7#usize ai7 s st root7 seq7 7#u8 rfl rfl hai7 hr7 hSlVal hDecSt

/-- Executed `AS2C` Pool-to-ledger checkpoint anchor: links the master account
`exec.mAI.key = masterKey`. Both `CheckpointLanesRootMatch24 sCur exec.lanesSlice lanes`
(from `AllPoolLanesAuthentic24`) and `DigestM31Match exec.ck.global_root (forestGlobalRoot ... lanes)`
are derived in `as2c_checkpoint_link_global_root_matches`. -/
def As2cCheckpointLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (masterKey : PK) (sCur sNext : State) : Prop :=
  ∃ exec : As2cExecution24 p cb cl sCur sNext,
    exec.mAI.key = masterKey

/-- **Derived `AS2C` Checkpoint Global-Root Theorem** (ZERO `CheckpointLanesRootMatch24` premise):
derives `CheckpointLanesRootMatch24 sCur exec.lanesSlice lanes` from `AllPoolLanesAuthentic24`
and proves `DigestM31Match exec.ck.global_root (forestGlobalRoot ... lanes)` via
`read_checkpoint_lanes_w24_refines_model` and symbolic width-24 Poseidon2 refinement. -/
theorem as2c_checkpoint_link_global_root_matches
    {p sys cb rb cl masterKey sCur sNext lanes}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hLaneAuth : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hCk : As2cCheckpointLink24 p cb cl masterKey sCur sNext) :
    ∃ exec : As2cExecution24 p cb cl sCur sNext,
      exec.mAI.key = masterKey ∧
      CheckpointLanesRootMatch24 sCur exec.lanesSlice lanes ∧
      V2.Refine.OnlineProof.DigestM31Match exec.ck.global_root
        (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes) := by
  obtain ⟨exec, hMaster⟩ := hCk
  have hSubEntry : AccountsMatchState24 cb cl sCur exec.lanesSlice :=
    accountsMatchState24_subslice exec.entry exec.lanesAt
  have hLanes : CheckpointLanesRootMatch24 sCur exec.lanesSlice lanes :=
    checkpointLanesRootMatch_of_allPoolLanesAuthentic sdk hSubEntry
      (hMaster ▸ exec.readLanes) hLaneAuth
  exact ⟨exec, hMaster, hLanes,
    read_checkpoint_lanes_w24_refines_model sdk hSubEntry (hMaster ▸ exec.readLanes) hLanes⟩

/-- **Derived `ASQ2` `verify_return_data_w24` Refinement on `Asq2Execution24`** (zero proposed rows):
every executed `ASQ2` spend satisfies `verify_return_data_w24_refines_model` on `exec.verifyRet`,
binding `exec.laneBytes`, canonical `exec.root`, and checked increment
`exec.idx.val = exec.lane.tree.next_leaf_index.val + 1`. -/
theorem asq2_execution_verify_return_data_refines_model
    {p cb cl sCur sNext q}
    (exec : Asq2Execution24 p cb cl sCur sNext q) :
    ∃ (res : aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
      (payBytes : Array U8 316#usize)
      (dom : Array U8 32#usize)
      (expectedBinding : Array U8 32#usize)
      (masterBytes : Array U8 32#usize),
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode q.ret = .ok (.Ok res) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode exec.req.payment = .ok (.Ok payBytes) ∧
      aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain exec.req.payment = .ok dom ∧
      pair_forest_w24.binding_24 exec.req.verifier_profile exec.req.verifier_release exec.req.pool dom
        exec.req.output_lane exec.req.checkpoint_sequence exec.lane.tree.next_leaf_index
        (Array.to_slice payBytes) = .ok expectedBinding ∧
      res.binding_hash = expectedBinding ∧
      res.afterstate.next_root = exec.root ∧
      res.afterstate.next_pair_index = exec.idx ∧
      exec.idx.val = exec.lane.tree.next_leaf_index.val + 1 ∧
      DigestCanonical exec.root ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes q.master = .ok masterBytes ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
        { exec.lane with
          master := masterBytes,
          lane_id := exec.req.output_lane,
          tree :=
            { next_leaf_index := exec.idx,
              root := exec.root,
              frontier := res.afterstate.next_frontier } } = .ok exec.laneBytes :=
  verify_return_data_w24_refines_model exec.verifyRet

/-- Cross-transaction checkpoint provenance property: a Pool-owned `PairForestCheckpoint24`
account belongs to `masterKey` and records a `global_root` matching an earlier checkpoint
`ck ∈ cks`.
DERIVED inductively along `AuthenticatedHistoryW24` from the 23 Dec adopted
`NonPoolNoPoolOwnedForgeRow24` via `allPoolCheckpointsAuthentic_preserved_*` (no longer a
premise of `Asq2SpendLink24` or headline soundness). Proved impossible without
`NonPoolNoPoolOwnedForgeRow24` in `checkpoint_provenance_impossible_without_no_forge`. -/
def CheckpointProvenance24 (masterKey : PK)
    (ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
    (cks : List (Fin 8 → List Digest24)) : Prop :=
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ckpt.master ∧
  ∃ ck ∈ cks,
    V2.Refine.OnlineProof.DigestM31Match ckpt.global_root
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck)

/-- **Derived `exec.masterAI.key = masterKey` from Pool execution and adopted `sdk.pubkeyBytes`**:
`check_inputs_identity_w24` proves `Pubkey.to_bytes exec.masterAI.key = .ok exec.ckpt.master`,
and `CheckpointProvenance24` gives `Pubkey.to_bytes masterKey = .ok exec.ckpt.master`;
injectivity of `Pubkey.to_bytes` (`sdk.pubkeyBytes`) yields `exec.masterAI.key = masterKey`
and `q.master = masterKey`. -/
theorem asq2_master_eq_of_checkpoint_provenance
    {p sys cb rb cl masterKey sCur sNext q cks}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (exec : Asq2Execution24 p cb cl sCur sNext q)
    (hProv : CheckpointProvenance24 masterKey exec.ckpt cks) :
    exec.masterAI.key = masterKey ∧ q.master = masterKey := by
  obtain ⟨bs1, hTo1, hNew1⟩ := sdk.pubkeyBytes.1 exec.masterAI.key
  obtain ⟨bs2, hTo2, hNew2⟩ := sdk.pubkeyBytes.1 masterKey
  cases Result.ok_injective (hTo1.symm.trans exec.masterBytesEq)
  cases Result.ok_injective (hTo2.symm.trans hProv.1)
  have hKey : exec.masterAI.key = masterKey := Result.ok_injective (hNew1.symm.trans hNew2)
  exact ⟨hKey, exec.masterEq.symm.trans hKey⟩

/-- Executed `ASQ2` Pool-to-ledger spend anchor: ties `laneId` directly to
`asq2_execution_of_processAtPhysicalW24`. Does NOT assume `exec.masterAI.key = masterKey`
or `CheckpointProvenance24` (both are derived inductively from `AuthenticatedHistoryW24`
via `AllPoolCheckpointsAuthentic24` and the 23 Dec adopted `NonPoolNoPoolOwnedForgeRow24`). -/
def Asq2SpendLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (q : Query) (laneId : Fin 8) : Prop :=
  ∃ exec : Asq2Execution24 p cb cl sCur sNext q,
    exec.lane.lane_id.val = laneId.val

/-! ## 5a. Cross-Transaction Checkpoint Provenance Invariant (Derived from Adopted `NonPoolNoPoolOwnedForgeRow24`) -/

private theorem any_ne_u8_pool (xs ys : List U8) (h : xs.length = ys.length) :
    List.anyM (fun x : U8 × U8 => core.cmp.PartialEqU8.ne x.1 x.2) (xs.zip ys) =
      Result.ok (decide (xs ≠ ys)) := by
  have hfn : (fun x : U8 × U8 => core.cmp.PartialEqU8.ne x.1 x.2) =
      (fun p => Result.ok (decide (p.1 ≠ p.2))) := by
    funext ⟨a, b⟩
    simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.anyM_cons]
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
          List.cons.injEq, true_and]
        exact ih ys h
      · simp [hab, bind_tc_ok, Pure.pure]

/-- Any slice accepted by `PairForestCheckpoint24.decode` has length `200` and its first
8 bytes equal `MAGIC_CHECKPOINT_24 = "ASPF24C3"`. -/
theorem checkpoint_decode_magic_take8 {s : Slice U8}
    {ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode s = .ok (.Ok ck)) :
    s.val.length = 200 ∧
      s.val.take 8 = (aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val := by
  unfold aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode at h
  by_cases hLen : (Slice.len s != aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES) = true
  · rw [ite_eq_left hLen] at h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hLen] at h
    have h200 : s.val.length = 200 := by
      have hne : Slice.len s = aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES :=
        bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hLen)
      have hv := congrArg UScalar.val hne
      simpa [Slice.len, aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES] using hv
    obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b with
    | true => simp only [↓reduceIte] at h; exact False.elim (ok_err_ne_ok h)
    | false =>
      have hs0Val : s0.val = s.val.take 8 := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hs0
        split at hs0
        · have heq := Result.ok_injective hs0
          rw [← heq]; simp [Slice.from_val, List.slice]
        · exact False.elim (fail_eq_ok_false hs0)
      unfold core.cmp.impls.PartialEqShared.ne at hb
      dsimp only [Slice.Insts.CoreCmpPartialEqArray] at hb
      unfold Slice.Insts.CoreCmpPartialEqArray.ne at hb
      unfold core.slice.cmp.PartialEqSlice.ne at hb
      have hS0Len : s0.val.length = 8 := by
        rw [hs0Val, List.length_take, h200]; decide
      have hMagicLen : (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val.length = 8 := by
        unfold aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24; rfl
      have hLenEq : s0.length = (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).length := by
        change s0.val.length = (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val.length
        rw [hS0Len, hMagicLen]
      rw [ite_eq_left hLenEq] at hb
      have hany := any_ne_u8_pool s0.val (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val
        (by rw [hS0Len, hMagicLen])
      have hDec : decide (s0.val ≠ (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val) = false :=
        Result.ok_injective (hany.symm.trans hb)
      have hEqVal : s0.val = (aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val := by
        have hNotNe : ¬ (s0.val ≠ (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val) :=
          of_decide_eq_false hDec
        simpa [Array.val_to_slice] using Classical.not_not.mp hNotNe
      exact ⟨h200, hs0Val.symm.trans hEqVal⟩

/-- Any slice accepted by `PairForestCheckpoint24.decode` has length `200` and begins with
`'A' = 65#u8` (first byte of `MAGIC_CHECKPOINT_24 = "ASPF24C3"`). -/
theorem checkpoint_decode_size_and_magic {s : Slice U8}
    {ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode s = .ok (.Ok ck)) :
    s.val.length = 200 ∧ s.val[0]? = some 65#u8 := by
  obtain ⟨h200, hTake⟩ := checkpoint_decode_magic_take8 h
  have h0 : s.val[0]? = some 65#u8 := by
    have hT := congrArg (fun l : List U8 => l[0]?) hTake
    simp only [List.getElem?_take_of_lt (by decide : 0 < 8)] at hT
    simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24] using hT
  exact ⟨h200, h0⟩

private theorem checkpoint_decode_byte3 {s : Slice U8}
    {ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode s = .ok (.Ok ck)) :
    s.val[3]? = some 70#u8 := by
  obtain ⟨_, hTake⟩ := checkpoint_decode_magic_take8 h
  have hT := congrArg (fun l : List U8 => l[3]?) hTake
  simp only [List.getElem?_take_of_lt (by decide : 3 < 8)] at hT
  simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24] using hT

/-- Zero-filled account data can NEVER decode as `PairForestCheckpoint24`. -/
theorem checkpoint_decode_zero_false {s : Slice U8}
    {ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    (hZero : ∀ b ∈ s.val, b = 0#u8)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode s = .ok (.Ok ck)) :
    False := by
  obtain ⟨_, h0⟩ := checkpoint_decode_size_and_magic hDec
  have hMem : (65#u8 : U8) ∈ s.val := List.mem_of_getElem? h0
  exact (by decide : (65#u8 : U8) ≠ 0#u8) (hZero 65#u8 hMem)

/-- Genesis base-state condition matching `cks = []`: no Pool-owned account in `st` decodes
via `PairForestCheckpoint24.decode`. -/
def NoPoolCheckpointsAt24 (p : PK) (st : State) : Prop :=
  ∀ (k : PK) (sl : Slice U8) (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    (st k).copied_owner = p →
    sl.val = (st k).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode sl ≠ .ok (.Ok ck)

/-- **Cross-transaction checkpoint provenance invariant (derived using adopted
`NonPoolNoPoolOwnedForgeRow24`)**: every Pool-owned account whose bytes decode as
`PairForestCheckpoint24` satisfies `CheckpointProvenance24 masterKey ck cks`.
Preserved inductively across all four Pool instructions (`AS2I`, `AS2D`, `AS2C`, `ASQ2`),
arbitrary interleaved non-Pool roots (`AtomPoolOwnerWriteRow24` + `NonPoolNoPoolOwnedForgeRow24`),
fee preprocessing (`PreprocessFeePayerOwnerRow24`), and rollbacks (`FailedTransactionRollbackRow24`). -/
def AllPoolCheckpointsAuthentic24 (p masterKey : PK)
    (cks : List (Fin 8 → List Digest24)) (st : State) : Prop :=
  ∀ (k : PK) (sl : Slice U8) (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    (st k).copied_owner = p →
    sl.val = (st k).copied_data.val →
    aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode sl = .ok (.Ok ck) →
    CheckpointProvenance24 masterKey ck cks

theorem allPoolCheckpointsAuthentic_of_noPoolCheckpoints {p masterKey sInit}
    (hNoCk : NoPoolCheckpointsAt24 p sInit) :
    AllPoolCheckpointsAuthentic24 p masterKey [] sInit :=
  fun k sl ck hOwn hSl hDec => False.elim (hNoCk k sl ck hOwn hSl hDec)

theorem allPoolCheckpointsAuthentic_preserved_nonPool {p masterKey sPre sPost cks}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  by_cases hOwnPre : (sPre k).copied_owner = p
  · obtain ⟨_, hData, _⟩ := hAtom k hOwnPre
    exact hInv k sl ck hOwnPre (hSl.trans (congrArg (fun v => v.val) hData)) hDec
  · have hZero : ∀ b ∈ sl.val, b = 0#u8 := fun b hb =>
      hNoForge k hOwnPre hOwnPost b (hSl ▸ hb)
    exact False.elim (checkpoint_decode_zero_false hZero hDec)

theorem allPoolCheckpointsAuthentic_preserved_fees {p sys masterKey sPre sPost cks}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hFees : PreprocessFeePayerOwnerRow24 sys sPre sPost) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  exact hInv k sl ck ((hFees.1 k).symm.trans hOwnPost)
    (hSl.trans (congrArg (fun v => v.val) (hFees.2.1 k))) hDec

theorem allPoolCheckpointsAuthentic_preserved_rollback {p sys masterKey sPre sPost cks}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hRb : FailedTransactionRollbackRow24 sys sPre sPost) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  exact hInv k sl ck ((hRb.1 k).symm.trans hOwnPost)
    (hSl.trans (congrArg (fun v => v.val) (hRb.2.1 k))) hDec

private theorem transferLamports_owner_data_eq {sPre sPost src dst amt}
    (hTr : TransferLamportsEffect24 sPre sPost src dst amt) (k : PK) :
    (sPost k).copied_owner = (sPre k).copied_owner ∧
    (sPost k).copied_data = (sPre k).copied_data := by
  by_cases h1 : k = src.key
  · subst h1; exact ⟨hTr.2.2.1, hTr.2.2.2.1⟩
  · by_cases h2 : k = dst.key
    · subst h2; exact ⟨hTr.2.2.2.2.2.1, hTr.2.2.2.2.2.2.1⟩
    · have hSame := hTr.2.2.2.2.2.2.2.2 k h1 h2
      rw [hSame]; exact ⟨rfl, rfl⟩

private theorem allPoolCheckpointsAuthentic_preserved_transferLamports
    {p masterKey sPre sPost cks src dst amt}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hTr : TransferLamportsEffect24 sPre sPost src dst amt) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  obtain ⟨hOwnEq, hDataEq⟩ := transferLamports_owner_data_eq hTr k
  exact hInv k sl ck (hOwnEq.symm.trans hOwnPost)
    (hSl.trans (congrArg (fun v => v.val) hDataEq)) hDec

theorem allPoolCheckpointsAuthentic_preserved_nonCkWrite {p masterKey sPre sPost cks ai len src}
    (hLenEq : (sPre ai.key).copied_data.val.length ≠ 200)
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hWr : WriteAccountDataEffect24 sPre sPost ai 0#usize len src) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  by_cases hk : k = ai.key
  · subst hk
    obtain ⟨_, hLe, hSub, _, _, hData, _⟩ := hWr
    obtain ⟨h200, _⟩ := checkpoint_decode_size_and_magic hDec
    have hPostLen : (sPost ai.key).copied_data.val.length = (sPre ai.key).copied_data.val.length := by
      rw [hData]
      unfold spliceBytes
      simp only [List.length_append, List.length_take, List.length_drop]
      have h0 : (0#usize).val = 0 := rfl
      omega
    have : (sPre ai.key).copied_data.val.length = 200 := by
      rw [← hPostLen, ← congrArg List.length hSl]; exact h200
    exact False.elim (hLenEq this)
  · have hSame := hWr.2.2.2.2.2.2 k hk
    exact hInv k sl ck (hSame ▸ hOwnPost) (by rw [← hSame]; exact hSl) hDec

private theorem allPoolCheckpointsAuthentic_preserved_hi_gt200
    {p masterKey sPre sPost cks ai lo hi src}
    (hGt : 200 < hi.val)
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sPre)
    (hWr : WriteAccountDataEffect24 sPre sPost ai lo hi src) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sPost := by
  intro k sl ck hOwnPost hSl hDec
  by_cases hk : k = ai.key
  · subst hk
    obtain ⟨hLoHi, hHiLe, hSub, _, _, hData, _⟩ := hWr
    obtain ⟨h200, _⟩ := checkpoint_decode_size_and_magic hDec
    have hPostLen : (sPost ai.key).copied_data.val.length = (sPre ai.key).copied_data.val.length := by
      rw [hData]; unfold spliceBytes
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have : (sPre ai.key).copied_data.val.length = 200 := by
      rw [← hPostLen, ← congrArg List.length hSl]; exact h200
    omega
  · have hSame := hWr.2.2.2.2.2.2 k hk
    exact hInv k sl ck (hSame ▸ hOwnPost) (by rw [← hSame]; exact hSl) hDec

private theorem write_preserves_owner_and_len {sPre sPost ai lo hi src}
    (hWr : WriteAccountDataEffect24 sPre sPost ai lo hi src) (k : PK) :
    (sPost k).copied_owner = (sPre k).copied_owner ∧
    (sPost k).copied_data.val.length = (sPre k).copied_data.val.length := by
  by_cases hk : k = ai.key
  · subst hk
    obtain ⟨hLoHi, hHiLe, hSub, hOwn, _, hData, _⟩ := hWr
    refine ⟨hOwn, ?_⟩
    rw [hData]; unfold spliceBytes
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  · have hSame := hWr.2.2.2.2.2.2 k hk
    rw [hSame]; exact ⟨rfl, rfl⟩

private theorem write_preserves_byte0_of_lo_pos {sPre sPost ai lo hi src}
    (hPos : 0 < lo.val)
    (hWr : WriteAccountDataEffect24 sPre sPost ai lo hi src) (k : PK) :
    (sPost k).copied_data.val[0]? = (sPre k).copied_data.val[0]? := by
  by_cases hk : k = ai.key
  · subst hk
    obtain ⟨hLoHi, hHiLe, _, _, _, hData, _⟩ := hWr
    rw [hData]; unfold spliceBytes
    have hTakeLen : ((sPre ai.key).copied_data.val.take lo.val).length = lo.val := by
      rw [List.length_take]; omega
    rw [List.getElem?_append_left (by rw [List.length_append, hTakeLen]; omega)]
    rw [List.getElem?_append_left (by omega)]
    exact List.getElem?_take_of_lt hPos
  · rw [hWr.2.2.2.2.2.2 k hk]

private theorem write_sets_byte3_of_zero {sPre sPost ai hi src}
    (hHi : 4 ≤ hi.val)
    (hWr : WriteAccountDataEffect24 sPre sPost ai 0#usize hi src) :
    (sPost ai.key).copied_data.val[3]? = src.val[3]? := by
  obtain ⟨_, hHiLe, hSub, _, _, hData, _⟩ := hWr
  have h0 : (0#usize).val = 0 := rfl
  rw [hData]; unfold spliceBytes
  rw [h0, List.take_zero, List.nil_append]
  rw [List.getElem?_append_left (by omega)]

private theorem list_setSlice_getElem?_local {α : Type} (l sub : List α) (st k : Nat)
    (hFit : st + sub.length ≤ l.length) :
    (l.setSlice! st sub)[k]? =
      if st ≤ k ∧ k < st + sub.length then sub[k - st]? else l[k]? := by
  unfold List.setSlice!
  dsimp only
  have hMin : min sub.length (l.length - st) = sub.length := Nat.min_eq_left (by omega)
  rw [hMin, List.take_of_length_le (le_refl _)]
  have hTakeLen : (l.take st).length = st := by rw [List.length_take]; omega
  by_cases h1 : k < st
  · rw [ite_eq_right (by omega)]
    rw [List.getElem?_append_left (by rw [List.length_append, hTakeLen]; omega)]
    rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left h1]
  · by_cases h2 : k < st + sub.length
    · rw [ite_eq_left ⟨by omega, h2⟩]
      rw [List.getElem?_append_left (by rw [List.length_append, hTakeLen]; exact h2)]
      rw [List.getElem?_append_right (by omega), hTakeLen]
    · rw [ite_eq_right (by omega)]
      rw [List.getElem?_append_right (by rw [List.length_append, hTakeLen]; omega)]
      rw [List.length_append, hTakeLen, List.getElem?_drop]
      congr 1; omega

private theorem slice_index_mut_rangeTo_copy_props {dst s s2 src : Slice U8}
    {back : Slice U8 → Slice U8} {en : Usize}
    (hIdx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) dst { «end» := en } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    (back s2).val.length = dst.val.length ∧
    ∀ k, k < en.val → (back s2).val[k]? = src.val[k]? := by
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at hIdx
  dsimp only at hIdx
  split at hIdx
  · rename_i hLe
    have hPair := Result.ok_injective hIdx
    have hsEq := (Prod.mk.inj hPair).1
    have hBackEq := (Prod.mk.inj hPair).2
    unfold core.slice.Slice.copy_from_slice at hCopy
    split at hCopy
    · rename_i hLenEq
      have hs2Eq : s2 = src := (Result.ok_injective hCopy).symm
      rw [hs2Eq]
      have hEnLe : en.val ≤ dst.val.length := hLe
      have hSrcLen : src.val.length = en.val := by
        have h1 : s.len.val = src.len.val := congrArg UScalar.val hLenEq
        rw [← hsEq] at h1
        simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice, List.drop_zero,
          List.length_take] at h1
        omega
      rw [← hBackEq]
      refine ⟨by simp [Slice.from_val, List.length_setSlice!], fun k hk => ?_⟩
      simp only [Slice.from_val]
      rw [list_setSlice_getElem?_local dst.val src.val 0 k (by omega), hSrcLen]
      simp [hk]
    · exact False.elim (fail_eq_ok_false hCopy)
  · exact False.elim (fail_eq_ok_false hIdx)

private theorem slice_index_mut_range_copy_lt_props {dst s s2 src : Slice U8}
    {back : Slice U8 → Slice U8} {st en : Usize}
    (hIdx : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) dst { start := st, «end» := en } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    (back s2).val.length = dst.val.length ∧
    ∀ k, k < st.val → (back s2).val[k]? = dst.val[k]? := by
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hIdx
  dsimp only at hIdx
  split at hIdx
  · rename_i hCond
    have hPair := Result.ok_injective hIdx
    have hsEq := (Prod.mk.inj hPair).1
    have hBackEq := (Prod.mk.inj hPair).2
    unfold core.slice.Slice.copy_from_slice at hCopy
    split at hCopy
    · rename_i hLenEq
      have hs2Eq : s2 = src := (Result.ok_injective hCopy).symm
      rw [hs2Eq]
      have hStEn : st.val ≤ en.val := hCond.1
      have hEnLe : en.val ≤ dst.val.length := hCond.2
      have hSrcLen : src.val.length = en.val - st.val := by
        have h1 : s.len.val = src.len.val := congrArg UScalar.val hLenEq
        rw [← hsEq] at h1
        simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice, List.length_take,
          List.length_drop] at h1
        omega
      rw [← hBackEq]
      refine ⟨by simp [Slice.from_val, List.length_setSlice!], fun k hk => ?_⟩
      simp only [Slice.from_val]
      rw [list_setSlice_getElem?_local dst.val src.val st.val k (by omega)]
      rw [ite_eq_right (by omega)]
    · exact False.elim (fail_eq_ok_false hCopy)
  · exact False.elim (fail_eq_ok_false hIdx)

private theorem slice_update_props {dst dst' : Slice U8} {idx : Usize} {v : U8}
    (hUpd : Slice.update dst idx v = .ok dst') :
    dst'.val.length = dst.val.length ∧
    ∀ k, k ≠ idx.val → dst'.val[k]? = dst.val[k]? := by
  unfold Slice.update at hUpd
  split at hUpd
  · exact False.elim (fail_eq_ok_false hUpd)
  · have hEq := Result.ok_injective hUpd
    rw [← hEq]
    refine ⟨by simp [Slice.from_val], fun k hk => ?_⟩
    simp only [Slice.from_val, List.getElem?_set_ne hk.symm]

private theorem write_root_page_header_24_byte3
    {dst dst' : Slice U8} {laneKey : PK} {pn fseq : U64} {filled : U16}
    (h : write_root_page_header_24 dst laneKey pn fseq filled = .ok dst') :
    dst'.val.length = dst.val.length ∧ dst'.val[0]? = some 65#u8 ∧ dst'.val[3]? = some 50#u8 := by
  unfold write_root_page_header_24 at h
  obtain ⟨⟨s, back0⟩, h0, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨s2, hc0, h⟩ := bind_ok_inv h
  have hs1Eq : s1 = Array.to_slice aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_MAGIC :=
    (Result.ok_injective hs1).symm
  rw [hs1Eq] at hc0
  obtain ⟨hL0, hB0⟩ := slice_index_mut_rangeTo_copy_props h0 hc0
  have h0_0 : (back0 s2).val[0]? = some 65#u8 := by
    rw [hB0 0 (by decide)]
    unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_MAGIC; rfl
  have h3_0 : (back0 s2).val[3]? = some 50#u8 := by
    rw [hB0 3 (by decide)]
    unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_MAGIC; rfl
  obtain ⟨dst2, hu2, h⟩ := bind_ok_inv h
  obtain ⟨hL2, hB2⟩ := slice_update_props hu2
  obtain ⟨dst3, hu3, h⟩ := bind_ok_inv h
  obtain ⟨hL3, hB3⟩ := slice_update_props hu3
  obtain ⟨dst4, hu4, h⟩ := bind_ok_inv h
  obtain ⟨hL4, hB4⟩ := slice_update_props hu4
  obtain ⟨dst5, hu5, h⟩ := bind_ok_inv h
  obtain ⟨hL5, hB5⟩ := slice_update_props hu5
  obtain ⟨⟨s3, back1⟩, h1, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s5, hc1, h⟩ := bind_ok_inv h
  obtain ⟨hL6, hB6⟩ := slice_index_mut_range_copy_lt_props h1 hc1
  obtain ⟨⟨s6, back2⟩, h2, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s8, hc2, h⟩ := bind_ok_inv h
  obtain ⟨hL7, hB7⟩ := slice_index_mut_range_copy_lt_props h2 hc2
  obtain ⟨⟨s9, back3⟩, h3, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s11, hc3, h⟩ := bind_ok_inv h
  obtain ⟨hL8, hB8⟩ := slice_index_mut_range_copy_lt_props h3 hc3
  obtain ⟨⟨s12, back4⟩, h4, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s14, hc4, h⟩ := bind_ok_inv h
  obtain ⟨hL9, hB9⟩ := slice_index_mut_range_copy_lt_props h4 hc4
  obtain ⟨⟨s15, back5⟩, h5, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s17, hc5, h⟩ := bind_ok_inv h
  obtain ⟨hL10, hB10⟩ := slice_index_mut_range_copy_lt_props h5 hc5
  have hDstEq := Result.ok_injective h
  rw [← hDstEq]
  have hOff1 : 3 < pair_forest_w24.PAGE_POOL_OFFSET.val := by
    unfold pair_forest_w24.PAGE_POOL_OFFSET; decide
  have hOff2 : 3 < pair_forest_w24.PAGE_NUMBER_OFFSET.val := by
    unfold pair_forest_w24.PAGE_NUMBER_OFFSET; decide
  have hOff3 : 3 < pair_forest_w24.PAGE_FIRST_SEQUENCE_OFFSET.val := by
    unfold pair_forest_w24.PAGE_FIRST_SEQUENCE_OFFSET; decide
  have hOff4 : 3 < pair_forest_w24.PAGE_FILLED_OFFSET.val := by
    unfold pair_forest_w24.PAGE_FILLED_OFFSET; decide
  refine ⟨by omega, ?_, ?_⟩
  · rw [hB10 0 (by decide), hB9 0 (by omega), hB8 0 (by omega), hB7 0 (by omega), hB6 0 (by omega),
      hB5 0 (by decide), hB4 0 (by decide), hB3 0 (by decide), hB2 0 (by decide), h0_0]
  · rw [hB10 3 (by decide), hB9 3 hOff4, hB8 3 hOff3, hB7 3 hOff2, hB6 3 hOff1,
      hB5 3 (by decide), hB4 3 (by decide), hB3 3 (by decide), hB2 3 (by decide), h3_0]

private theorem array_index_mut_range_copy_lt_props {N : Usize} {a : Array U8 N}
    {s s2 src : Slice U8} {back : Slice U8 → Array U8 N} {st en : Usize}
    (hIdx : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      a { start := st, «end» := en } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    ∀ k, k < st.val → (back s2).val[k]? = a.val[k]? := by
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice at hIdx
  dsimp only at hIdx
  obtain ⟨⟨s', backS⟩, hSIdx, hPair⟩ := bind_ok_inv hIdx
  have hPair' := Result.ok_injective hPair
  have hsEq := (Prod.mk.inj hPair').1
  have hBackEq := (Prod.mk.inj hPair').2
  rw [← hsEq] at hCopy
  obtain ⟨hSLen, hSB⟩ := slice_index_mut_range_copy_lt_props hSIdx hCopy
  intro k hk
  rw [← hBackEq]
  dsimp only
  have hLenN : (backS s2).val.length = N.val := by
    rw [hSLen]; simp [Array.to_slice, a.property]
  rw [Array.from_slice_val a (backS s2) hLenN, hSB k hk]
  simp [Array.to_slice]

private theorem deposit_page_write_24_prefix_byte3
    {mode page laneKey oldRoot nextRoot nextSeq j w err}
    (h : deposit_page_write_24 mode page laneKey oldRoot nextRoot nextSeq = .ok (.Ok (j, w, err))) :
    (∀ pref, w = .TwoRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8) ∧
    (∀ pref, w = .OneRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8) ∧
    (∀ rs rb nf, w = .AppendOne rs rb nf → ∃ hdr, mode = .SamePage hdr ∧ 64 ≤ rs.val) := by
  have hBnd := deposit_page_write_24_appendOne_bounds h
  unfold deposit_page_write_24 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases mode with
  | FreshGenesis _ _ =>
    obtain ⟨⟨s, back0⟩, h0, h⟩ := bind_ok_inv h
    obtain ⟨s1, hHdr, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s2, back1⟩, h1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hc1, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s5, back2⟩, h2, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s7, hc2, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
    · rw [hW] at hEq; cases hEq
      have h0Eq := Result.ok_injective h0
      have hBack0 := (Prod.mk.inj h0Eq).2
      have hsEq := (Prod.mk.inj h0Eq).1
      obtain ⟨hLen1, hByte0, hByte3⟩ := write_root_page_header_24_byte3 hHdr
      have hOff64 : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hDig40 : aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES.val = 40 := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES; rfl
      have hAdd104 : (Usize.wrapping_add pair_forest_w24.PAGE_ROOTS_OFFSET
          aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES).val = 104 := by
        rw [Usize.wrapping_add_val_eq, hOff64, hDig40]
        have hS : 2 ^ 32 ≤ UScalar.size .Usize := by
          rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
          cases System.Platform.numBits_eq with
          | inl h32 => rw [h32]
          | inr h64 => rw [h64]; decide
        exact Nat.mod_eq_of_lt (by omega)
      have hLt2 : 3 < i1.val := by
        have := Result.ok_injective hi1
        rw [← this, hAdd104]; decide
      have hLen144 : s1.val.length = (144#usize).val := by
        rw [hLen1, ← hsEq]; simp [Array.to_slice]
      constructor
      · rw [array_index_mut_range_copy_lt_props h2 hc2 0 (by omega),
            array_index_mut_range_copy_lt_props h1 hc1 0 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen144, hByte0]
      · rw [array_index_mut_range_copy_lt_props h2 hc2 3 hLt2,
            array_index_mut_range_copy_lt_props h1 hc1 3 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen144, hByte3]
    · rw [hW] at hEq; cases hEq
    · rw [hW] at hEq; cases hEq
  | FreshRollover _ _ _ =>
    obtain ⟨⟨s, back0⟩, h0, h⟩ := bind_ok_inv h
    obtain ⟨s1, hHdr, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s2, back1⟩, h1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hc1, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
    · rw [hW] at hEq; cases hEq
    · rw [hW] at hEq; cases hEq
      have h0Eq := Result.ok_injective h0
      have hBack0 := (Prod.mk.inj h0Eq).2
      have hsEq := (Prod.mk.inj h0Eq).1
      obtain ⟨hLen1, hByte0, hByte3⟩ := write_root_page_header_24_byte3 hHdr
      have hOff64 : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hLen104 : s1.val.length = (104#usize).val := by
        rw [hLen1, ← hsEq]; simp [Array.to_slice]
      constructor
      · rw [array_index_mut_range_copy_lt_props h1 hc1 0 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen104, hByte0]
      · rw [array_index_mut_range_copy_lt_props h1 hc1 3 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen104, hByte3]
    · rw [hW] at hEq; cases hEq
  | SamePage hdr =>
    obtain ⟨i, _, h⟩ := bind_ok_inv h
    obtain ⟨cap, _, h⟩ := bind_ok_inv h
    by_cases hGe : i ≥ cap
    · rw [ite_eq_left hGe] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact False.elim (ok_err_ne_ok h)
    · rw [ite_eq_right hGe] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
      refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
      · rw [hW] at hEq; cases hEq
      · rw [hW] at hEq; cases hEq
      · exact ⟨hdr, rfl, (hBnd rs rb nf hW).1⟩

private theorem terminal_page_write_24_prefix_byte3
    {mode laneKey oldRoot nextRoot nextIdx j w err}
    (h : terminal_page_write_24 mode laneKey oldRoot nextRoot nextIdx = .ok (.Ok (j, w, err))) :
    (∀ pref, w = .TwoRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8) ∧
    (∀ pref, w = .OneRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8) ∧
    (∀ rs rb nf, w = .AppendOne rs rb nf → 64 ≤ rs.val) := by
  have hBnd := terminal_page_write_24_appendOne_bounds h
  unfold terminal_page_write_24 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases mode with
  | Genesis =>
    obtain ⟨⟨s, back0⟩, h0, h⟩ := bind_ok_inv h
    obtain ⟨s1, hHdr, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s2, back1⟩, h1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hc1, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s5, back2⟩, h2, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s7, hc2, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
    · rw [hW] at hEq; cases hEq
      have h0Eq := Result.ok_injective h0
      have hBack0 := (Prod.mk.inj h0Eq).2
      have hsEq := (Prod.mk.inj h0Eq).1
      obtain ⟨hLen1, hByte0, hByte3⟩ := write_root_page_header_24_byte3 hHdr
      have hOff64 : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hDig40 : aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES.val = 40 := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES; rfl
      have hAdd104 : (Usize.wrapping_add pair_forest_w24.PAGE_ROOTS_OFFSET
          aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES).val = 104 := by
        rw [Usize.wrapping_add_val_eq, hOff64, hDig40]
        have hS : 2 ^ 32 ≤ UScalar.size .Usize := by
          rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
          cases System.Platform.numBits_eq with
          | inl h32 => rw [h32]
          | inr h64 => rw [h64]; decide
        exact Nat.mod_eq_of_lt (by omega)
      have hLt2 : 3 < i1.val := by
        have := Result.ok_injective hi1
        rw [← this, hAdd104]; decide
      have hLen144 : s1.val.length = (144#usize).val := by
        rw [hLen1, ← hsEq]; simp [Array.to_slice]
      constructor
      · rw [array_index_mut_range_copy_lt_props h2 hc2 0 (by omega),
            array_index_mut_range_copy_lt_props h1 hc1 0 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen144, hByte0]
      · rw [array_index_mut_range_copy_lt_props h2 hc2 3 hLt2,
            array_index_mut_range_copy_lt_props h1 hc1 3 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen144, hByte3]
    · rw [hW] at hEq; cases hEq
    · rw [hW] at hEq; cases hEq
  | Rollover _ _ =>
    obtain ⟨⟨s, back0⟩, h0, h⟩ := bind_ok_inv h
    obtain ⟨s1, hHdr, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s2, back1⟩, h1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hc1, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
    · rw [hW] at hEq; cases hEq
    · rw [hW] at hEq; cases hEq
      have h0Eq := Result.ok_injective h0
      have hBack0 := (Prod.mk.inj h0Eq).2
      have hsEq := (Prod.mk.inj h0Eq).1
      obtain ⟨hLen1, hByte0, hByte3⟩ := write_root_page_header_24_byte3 hHdr
      have hOff64 : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hLen104 : s1.val.length = (104#usize).val := by
        rw [hLen1, ← hsEq]; simp [Array.to_slice]
      constructor
      · rw [array_index_mut_range_copy_lt_props h1 hc1 0 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen104, hByte0]
      · rw [array_index_mut_range_copy_lt_props h1 hc1 3 (by omega), ← hBack0,
            Array.from_slice_val _ s1 hLen104, hByte3]
    · rw [hW] at hEq; cases hEq
  | SamePage hdr =>
    obtain ⟨i, _, h⟩ := bind_ok_inv h
    obtain ⟨cap, _, h⟩ := bind_ok_inv h
    by_cases hGe : i ≥ cap
    · rw [ite_eq_left hGe] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact False.elim (ok_err_ne_ok h)
    · rw [ite_eq_right hGe] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
      refine ⟨fun pref hW => ?_, fun pref hW => ?_, fun rs rb nf hW => ?_⟩
      · rw [hW] at hEq; cases hEq
      · rw [hW] at hEq; cases hEq
      · exact (hBnd rs rb nf hW).1

private theorem root_page_24_account_bytes_val {n : Usize}
    (h : aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_ACCOUNT_BYTES = .ok n) :
    n.val = 5184 := by
  unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_ACCOUNT_BYTES at h
  obtain ⟨cap, hCap, h⟩ := bind_ok_inv h
  obtain ⟨prod, hProd, hAdd⟩ := bind_ok_inv h
  have hCapVal : cap.val = 128 := by
    unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_CAPACITY
      aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_CAPACITY_LOG2 at hCap
    have h7 : (7#u8).val < UScalarTy.Usize.numBits := by
      have hv : (7#u8).val = 7 := rfl
      rw [hv, UScalarTy.Usize_numBits_eq]
      cases System.Platform.numBits_eq with
      | inl h32 => rw [h32]; decide
      | inr h64 => rw [h64]; decide
    have hShl : (1#usize <<< 7#u8) = Result.ok 128#usize := by
      change UScalar.shiftLeft 1#usize 7#u8 = Result.ok 128#usize
      unfold UScalar.shiftLeft
      rw [ite_eq_left h7]
      apply congrArg Result.ok
      apply UScalar.eq_of_val_eq
      change ((1#usize).bv <<< (7#u8).val).toNat = (128#usize).val
      have h128 : (128#usize).val = 128 := rfl
      have h1 : (1#usize).bv.toNat = 1 := rfl
      have h7v : (7#u8).val = 7 := rfl
      rw [h128, h7v, BitVec.toNat_shiftLeft, h1]
      have hS : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        cases System.Platform.numBits_eq with
        | inl h32 => rw [h32]
        | inr h64 => rw [h64]; decide
      exact Nat.mod_eq_of_lt (by omega)
    cases Result.ok_injective (hShl.symm.trans hCap)
    rfl
  have hDig : aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES.val = 40 := by
    unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES; rfl
  have hHdr : aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES.val = 64 := by
    unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
  have hSizeGe : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]
    | inr h64 => rw [h64]; decide
  have hProdVal : prod.val = 5120 := by
    change UScalar.mul aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES cap = .ok prod at hProd
    unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at hProd
    split at hProd
    · simp only [ofOption] at hProd
      have hEq := Result.ok_injective hProd
      rw [← hEq, UScalar.ofNatCore_val_eq, hDig, hCapVal]
    · simp only [ofOption] at hProd
      exact False.elim (fail_eq_ok_false hProd)
  change UScalar.add aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES prod = .ok n at hAdd
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hAdd
  split at hAdd
  · simp only [ofOption] at hAdd
    have hEq := Result.ok_injective hAdd
    rw [← hEq, UScalar.ofNatCore_val_eq, hHdr, hProdVal]
  · simp only [ofOption] at hAdd
    exact False.elim (fail_eq_ok_false hAdd)

private theorem root_page_write_fits_24_len {w : RootPageWrite24} {len : Usize}
    (h : root_page_write_fits_24 w len = .ok true) :
    len.val = 5184 := by
  unfold root_page_write_fits_24 at h
  obtain ⟨rp, hRp, h⟩ := bind_ok_inv h
  by_cases hNe : (len != rp) = true
  · rw [ite_eq_left hNe] at h; cases Result.ok_injective h
  · have hEq : len = rp := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hNe)
    rw [hEq]; exact root_page_24_account_bytes_val hRp

private theorem account_data_len_24_eq {p sys cb rb cl s ai len}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountMatchesState24 cb cl s ai)
    (hLen : account_data_len_24 ai = .ok (.Ok len)) :
    (s ai.key).copied_data.val.length = len.val := by
  unfold account_data_len_24 at hLen
  obtain ⟨⟨r, back⟩, hB, hLen⟩ := bind_ok_inv hLen
  cases r with
  | Err _ => exact False.elim (ok_err_ne_ok hLen)
  | Ok ref =>
    obtain ⟨sl, hD, hLen⟩ := bind_ok_inv hLen
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hLen)
    have hBytes := (sdk.borrowCarried.2.1 ref sl hD).trans (sdk.borrowCarried.1 ai ref back hB)
    rw [← hEq]
    have hS : sl.val = (s ai.key).copied_data.val := (congrArg Slice.val hBytes).trans hMatch.2.2
    rw [← hS]; simp [Slice.len]

private theorem write_deposit_accounts_24_samePage_len
    {p sys cb rb cl s a page hdr inp l j w err pg}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl s a)
    (hWr : write_deposit_accounts_24 a page none (.SamePage hdr) inp = .ok (.Ok ()))
    (hl : Slice.index_usize a 1#usize = .ok l)
    (hDpw : deposit_page_write_24 (.SamePage hdr) page l.key inp.lane.tree.root inp.next_root inp.next_seq =
      .ok (.Ok (j, w, err)))
    (hpg : Slice.index_usize a j = .ok pg) :
    (s pg.key).copied_data.val.length = 5184 := by
  unfold write_deposit_accounts_24 at hWr
  obtain ⟨ai, hAi, hWr⟩ := bind_ok_inv hWr
  cases Result.ok_injective (hl.symm.trans hAi)
  obtain ⟨r, hr, hWr⟩ := bind_ok_inv hWr
  stepTry hWr val hVal
  rw [hVal] at hr
  cases core.result.Result.Ok.inj (Result.ok_injective (hDpw.symm.trans hr))
  obtain ⟨ai1, hAi1, hWr⟩ := bind_ok_inv hWr
  cases Result.ok_injective (hpg.symm.trans hAi1)
  obtain ⟨r1, _, hWr⟩ := bind_ok_inv hWr
  cases r1 with
  | Err _ => exact False.elim (ok_err_ne_ok hWr)
  | Ok len0 =>
    obtain ⟨r2, hr2, hWr⟩ := bind_ok_inv hWr
    cases r2 with
    | Err _ => exact False.elim (ok_err_ne_ok hWr)
    | Ok len1 =>
      obtain ⟨_, _, hWr⟩ := bind_ok_inv hWr
      obtain ⟨_, hWr⟩ := if_bool_err_inv hWr
      obtain ⟨_, _, hWr⟩ := bind_ok_inv hWr
      obtain ⟨b, _, hWr⟩ := bind_ok_inv hWr
      obtain ⟨_, hWr⟩ := if_bool_ok_inv hWr
      obtain ⟨b1, hb1, hWr⟩ := bind_ok_inv hWr
      obtain ⟨hb1True, _⟩ := if_bool_ok_inv hWr
      have h5184 := root_page_write_fits_24_len (hb1True ▸ hb1)
      have hLenPg : account_data_len_24 pg = .ok (.Ok len1) := by
        simpa [created_or_account_data_len_24] using hr2
      rw [account_data_len_24_eq sdk (indexed_match hEntry hpg) hLenPg, h5184]

private theorem write_terminal_state_w24_page_len
    {p sys cb rb cl s a old laneBytes root idx mode nfBytes mIdx cLen l j w err pg}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl s a)
    (hWr : write_terminal_state_w24 a old laneBytes root idx mode nfBytes mIdx cLen = .ok (.Ok ()))
    (hl : Slice.index_usize a 2#usize = .ok l)
    (hTpw : terminal_page_write_24 mode l.key old root idx = .ok (.Ok (j, w, err)))
    (hpg : Slice.index_usize a j = .ok pg) :
    (s pg.key).copied_data.val.length = 5184 := by
  unfold write_terminal_state_w24 at hWr
  obtain ⟨ai, hAi, hWr⟩ := bind_ok_inv hWr
  cases Result.ok_injective (hl.symm.trans hAi)
  obtain ⟨r, hr, hWr⟩ := bind_ok_inv hWr
  stepTry hWr val hVal
  rw [hVal] at hr
  cases core.result.Result.Ok.inj (Result.ok_injective (hTpw.symm.trans hr))
  obtain ⟨ai1, hAi1, hWr⟩ := bind_ok_inv hWr
  cases Result.ok_injective (hpg.symm.trans hAi1)
  obtain ⟨_, _, hWr⟩ := bind_ok_inv hWr
  obtain ⟨r1, _, hWr⟩ := bind_ok_inv hWr
  cases r1 with
  | Err _ => exact False.elim (ok_err_ne_ok hWr)
  | Ok len0 =>
    obtain ⟨r2, hr2, hWr⟩ := bind_ok_inv hWr
    cases r2 with
    | Err _ => exact False.elim (ok_err_ne_ok hWr)
    | Ok len1 =>
      obtain ⟨r3, _, hWr⟩ := bind_ok_inv hWr
      cases r3 with
      | Err _ => exact False.elim (ok_err_ne_ok hWr)
      | Ok len2 =>
        obtain ⟨_, _, hWr⟩ := bind_ok_inv hWr
        obtain ⟨_, hWr⟩ := if_bool_err_inv hWr
        obtain ⟨_, _, hWr⟩ := bind_ok_inv hWr
        obtain ⟨b, _, hWr⟩ := bind_ok_inv hWr
        obtain ⟨_, hWr⟩ := if_bool_ok_inv hWr
        obtain ⟨b1, hb1, hWr⟩ := bind_ok_inv hWr
        obtain ⟨hb1True, _⟩ := if_bool_ok_inv hWr
        have h5184 := root_page_write_fits_24_len (hb1True ▸ hb1)
        rw [account_data_len_24_eq sdk (indexed_match hEntry hpg) hr2, h5184]

/-- Preserving `AllPoolCheckpointsAuthentic24` across `WriteRootPageEffectLink24 pg wPage u post`,
given: (1) `TwoRootPrefix` / `OneRootPrefix` have `byte 3 = 50#u8 ≠ 70#u8`, and
(2) on `AppendOne rs _ _`, `rs ≥ 64` and `(u pg.key).copied_owner = p` implies
`(u pg.key).copied_data.val.length ≠ 200 ∨ (u pg.key).copied_data.val[0]? = some 0#u8`. -/
private theorem allPoolCheckpointsAuthentic_preserved_rootPage
    {p masterKey cks pg wPage u post}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks u)
    (hPw : WriteRootPageEffectLink24 pg wPage u post)
    (hTwo : ∀ pref, wPage = .TwoRootPrefix pref → pref.val[3]? = some 50#u8)
    (hOne : ∀ pref, wPage = .OneRootPrefix pref → pref.val[3]? = some 50#u8)
    (hApp : ∀ rs rb nf, wPage = .AppendOne rs rb nf →
      64 ≤ rs.val ∧
      ((u pg.key).copied_owner = p →
        (u pg.key).copied_data.val.length ≠ 200 ∨ (u pg.key).copied_data.val[0]? = some 0#u8)) :
    AllPoolCheckpointsAuthentic24 p masterKey cks post := by
  cases wPage with
  | TwoRootPrefix pref =>
    intro k sl ck hOwn hSl hDec
    by_cases hk : k = pg.key
    · subst hk
      have h3Post := write_sets_byte3_of_zero (by decide) hPw
      have h3Dec := checkpoint_decode_byte3 hDec
      rw [hSl, h3Post, Array.val_to_slice, hTwo pref rfl] at h3Dec
      exact False.elim ((by decide : (some 50#u8 : Option U8) ≠ some 70#u8) h3Dec)
    · have hSame := hPw.2.2.2.2.2.2 k hk
      exact hInv k sl ck (hSame ▸ hOwn) (by rw [← hSame]; exact hSl) hDec
  | OneRootPrefix pref =>
    intro k sl ck hOwn hSl hDec
    by_cases hk : k = pg.key
    · subst hk
      have h3Post := write_sets_byte3_of_zero (by decide) hPw
      have h3Dec := checkpoint_decode_byte3 hDec
      rw [hSl, h3Post, Array.val_to_slice, hOne pref rfl] at h3Dec
      exact False.elim ((by decide : (some 50#u8 : Option U8) ≠ some 70#u8) h3Dec)
    · have hSame := hPw.2.2.2.2.2.2 k hk
      exact hInv k sl ck (hSame ▸ hOwn) (by rw [← hSame]; exact hSl) hDec
  | AppendOne rs rb nf =>
    obtain ⟨hRs64, hNotCk⟩ := hApp rs rb nf rfl
    obtain ⟨mid, hW1, hW2⟩ := hPw
    intro k sl ck hOwn hSl hDec
    by_cases hk : k = pg.key
    · subst hk
      have hOwnU : (u pg.key).copied_owner = p := by
        have h2 := (write_preserves_owner_and_len hW2 pg.key).1
        have h1 := (write_preserves_owner_and_len hW1 pg.key).1
        rw [← h1, ← h2]; exact hOwn
      rcases hNotCk hOwnU with hLenNe | hByte0Zero
      · obtain ⟨h200, _⟩ := checkpoint_decode_size_and_magic hDec
        have h2 := (write_preserves_owner_and_len hW2 pg.key).2
        have h1 := (write_preserves_owner_and_len hW1 pg.key).2
        have hLenEq : (u pg.key).copied_data.val.length = 200 := by
          rw [← h1, ← h2, ← congrArg List.length hSl]; exact h200
        exact False.elim (hLenNe hLenEq)
      · obtain ⟨_, hByte0A⟩ := checkpoint_decode_size_and_magic hDec
        have h2 := write_preserves_byte0_of_lo_pos (by decide : 0 < (56#usize).val) hW2 pg.key
        have h1 := write_preserves_byte0_of_lo_pos (by omega : 0 < rs.val) hW1 pg.key
        rw [hSl, h2, h1, hByte0Zero] at hByte0A
        exact False.elim ((by decide : (some 0#u8 : Option U8) ≠ some 65#u8) hByte0A)
    · have hS2 := hW2.2.2.2.2.2.2 k hk
      have hS1 := hW1.2.2.2.2.2.2 k hk
      exact hInv k sl ck (by rw [← hS1, ← hS2]; exact hOwn)
        (by rw [← hS1, ← hS2]; exact hSl) hDec

private theorem nonPool_page_len_or_zero {p sPre sPost k}
    (hLen : (sPre k).copied_data.val.length = 5184)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    (sPost k).copied_owner = p →
      (sPost k).copied_data.val.length ≠ 200 ∨ ∀ b ∈ (sPost k).copied_data.val, b = 0#u8 := by
  intro hOwnPost
  by_cases hOwnPre : (sPre k).copied_owner = p
  · left
    have hData := (hAtom k hOwnPre).2.1
    rw [congrArg (fun v => v.val.length) hData, hLen]; decide
  · right
    exact hNoForge k hOwnPre hOwnPost

private theorem nonPool_step_preserves_len_or_zero {p sPre sPost k}
    (hPre : (sPre k).copied_owner = p →
      (sPre k).copied_data.val.length ≠ 200 ∨ ∀ b ∈ (sPre k).copied_data.val, b = 0#u8)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    (sPost k).copied_owner = p →
      (sPost k).copied_data.val.length ≠ 200 ∨ ∀ b ∈ (sPost k).copied_data.val, b = 0#u8 := by
  intro hOwnPost
  by_cases hOwnPre : (sPre k).copied_owner = p
  · have hData := (hAtom k hOwnPre).2.1
    simpa [hData] using hPre hOwnPre
  · right
    exact hNoForge k hOwnPre hOwnPost

private theorem lane_write_preserves_len_or_zero {p settled u lane b k}
    (hPre : (settled k).copied_owner = p →
      (settled k).copied_data.val.length ≠ 200 ∨ ∀ b ∈ (settled k).copied_data.val, b = 0#u8)
    (hLw : WriteAccountDataEffect24 settled u lane 0#usize 928#usize b) :
    (u k).copied_owner = p →
      (u k).copied_data.val.length ≠ 200 ∨ (u k).copied_data.val[0]? = some 0#u8 := by
  intro hOwnU
  by_cases hk : k = lane.key
  · subst hk
    left
    have hLen := (write_preserves_owner_and_len hLw lane.key).2
    have h928 : (928#usize).val ≤ (settled lane.key).copied_data.val.length := hLw.2.1
    have h928v : (928#usize).val = 928 := rfl
    omega
  · have hSame := hLw.2.2.2.2.2.2 k hk
    rw [hSame] at hOwnU ⊢
    rcases hPre hOwnU with hNe | hZero
    · exact Or.inl hNe
    · cases hL : (settled k).copied_data.val with
      | nil => exact Or.inl (by simp)
      | cons x xs =>
        right
        have hx0 : x = 0#u8 := hZero x (by rw [hL]; exact List.mem_cons_self)
        simp [hx0]

private theorem u32_from_to_le_bytes_local (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  cases x with
  | mk bv =>
    unfold core.num.U32.from_le_bytes core.num.U32.to_le_bytes
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cast]
    have hV : (@Array.from U8 4#usize (List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes)
        (by simp [UScalarTy.U32_numBits_eq])).val = List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes :=
      Array.from_val _ _
    rw [hV, List.map_map]
    have hId : (U8.bv ∘ (@UScalar.mk UScalarTy.U8)) = id := rfl
    rw [hId, List.map_id, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem oh_usize_size_ge_32 : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32]
  | inr h64 => rw [h64]; decide

private theorem oh_usize_wadd (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have hS := oh_usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem oh_usize_wmul (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have hS := oh_usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem oh_array_index_usize_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (h : a.val[i.val]? = some v) : Array.index_usize a i = .ok v := by
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok v
  rw [h]

private theorem oh_array_update_spec {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i v = .ok a' ∧
      ∀ k, a'.val[k]? = if k = i.val then some v else a.val[k]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  refine ⟨_, rfl, fun k => ?_⟩
  rw [Array.from_val]
  by_cases hk : k = i.val
  · subst hk; simp [List.getElem?_set_self hlt]
  · simp [hk, List.getElem?_set_ne (Ne.symm hk)]

private theorem digest24_encode_decode_roundtrip_local (d : Array aspis_core.field.M31 10#usize)
    (hCan : ∀ k : Nat, k < 10 → ∀ m, d.val[k]? = some m → m.val < P24) :
    ∃ bs : Array U8 40#usize,
      aspis_statement.poseidon24.encode_digest24_canonical d = .ok bs ∧
      aspis_statement.poseidon24.decode_digest24_canonical bs = .ok (.Ok d) := by
  have hDigElems : aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
    unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS; rfl
  have hEnc := aeneas_loop_spec
    (fun (st : Array U8 40#usize × Usize) =>
      aspis_statement.poseidon24.encode_digest24_canonical_loop.body d st.1 st.2)
    (fun rem st => rem + st.2.val = 10 ∧ st.2.val ≤ 10 ∧
      ∀ j < st.2.val, ∀ m, d.val[j]? = some m →
        ∀ r < 4, st.1.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
    (fun out => ∀ j < 10, ∀ m, d.val[j]? = some m →
      ∀ r < 4, out.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hInv⟩ := hP
      have hi : st.2.val < 10 := by omega
      unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
      have hLt : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
        show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
      rw [ite_eq_left hLt]
      have hdLen : d.val.length = 10 := d.property
      obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
        ⟨d.val[st.2.val]'(by omega), List.getElem?_eq_getElem _⟩
      rw [oh_array_index_usize_eq d st.2 m hm, bind_ok]
      set b := core.num.U32.to_le_bytes m
      have hbLen : b.val.length = 4 := b.property
      obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
      have h4 : (4#usize).val = 4 := rfl
      have h1 : (1#usize).val = 1 := rfl
      have h2 : (2#usize).val = 2 := rfl
      have h3 : (3#usize).val = 3 := rfl
      have h40 : (40#usize).val = 40 := rfl
      have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val := by
        rw [oh_usize_wmul 4#usize st.2 (by rw [h4]; omega), h4]
      have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
        rw [oh_usize_wadd _ 1#usize (by rw [h0v, h1]; omega), h0v, h1]
      have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
        rw [oh_usize_wadd _ 2#usize (by rw [h0v, h2]; omega), h0v, h2]
      have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
        rw [oh_usize_wadd _ 3#usize (by rw [h0v, h3]; omega), h0v, h3]
      obtain ⟨o1, ho1, hget1⟩ := oh_array_update_spec st.1 _ b0 (by rw [h0v, h40]; omega)
      obtain ⟨o2, ho2, hget2⟩ := oh_array_update_spec o1 _ b1 (by rw [h1v, h40]; omega)
      obtain ⟨o3, ho3, hget3⟩ := oh_array_update_spec o2 _ b2 (by rw [h2v, h40]; omega)
      obtain ⟨o4, ho4, hget4⟩ := oh_array_update_spec o3 _ b3 (by rw [h3v, h40]; omega)
      have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := by
        rw [oh_usize_wadd st.2 1#usize (by rw [h1]; omega), h1]
      refine ⟨(o4, Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · simp only [lift, bind_ok]
        rw [oh_array_index_usize_eq b 0#usize b0 hb0, bind_ok, ho1, bind_ok,
            oh_array_index_usize_eq b 1#usize b1 hb1, bind_ok, ho2, bind_ok,
            oh_array_index_usize_eq b 2#usize b2 hb2, bind_ok, ho3, bind_ok,
            oh_array_index_usize_eq b 3#usize b3 hb3, bind_ok, ho4, bind_ok]
      · intro j hj m' hm' r hr
        rw [hget4, hget3, hget2, hget1, h3v, h2v, h1v, h0v]
        by_cases hjeq : j = st.2.val
        · subst hjeq
          have hmEq : m' = m := Option.some.inj (hm'.symm.trans hm)
          subst hmEq
          interval_cases r
          · simpa [b] using hb0.symm
          · simpa [b] using hb1.symm
          · simpa [b] using hb2.symm
          · simpa [b] using hb3.symm
        · dsimp only at hj
          have hjLt : j < st.2.val := by omega
          have hNe0 : 4 * j + r ≠ 4 * st.2.val := by omega
          have hNe1 : 4 * j + r ≠ 4 * st.2.val + 1 := by omega
          have hNe2 : 4 * j + r ≠ 4 * st.2.val + 2 := by omega
          have hNe3 : 4 * j + r ≠ 4 * st.2.val + 3 := by omega
          simp only [hNe0, hNe1, hNe2, hNe3, ↓reduceIte]
          exact hInv j hjLt m' hm' r hr)
    (fun st h0 => by
      have hi : st.2.val = 10 := by omega
      unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
      have hNot : ¬ (st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        show ¬ (st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
      rw [ite_eq_right hNot]
      exact ⟨st.1, rfl, by simpa [hi] using h0.2.2⟩)
    10 (Array.repeat 40#usize 0#u8, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨bs, hBsLoop, hBsSpec⟩ := hEnc
  have hEncEq : aspis_statement.poseidon24.encode_digest24_canonical d = .ok bs := hBsLoop
  have hDec := aeneas_loop_spec
    (fun (st : Array aspis_core.field.M31 10#usize × Usize) =>
      aspis_statement.poseidon24.decode_digest24_canonical_loop.body bs st.1 st.2)
    (fun rem st => rem + st.2.val = 10 ∧ st.2.val ≤ 10 ∧
      ∀ j < st.2.val, st.1.val[j]? = d.val[j]?)
    (fun res => res = .Ok d)
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hInv⟩ := hP
      have hi : st.2.val < 10 := by omega
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
      have hLt : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
        show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
      rw [ite_eq_left hLt]
      have hdLen : d.val.length = 10 := d.property
      obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
        ⟨d.val[st.2.val]'(by omega), List.getElem?_eq_getElem _⟩
      set b := core.num.U32.to_le_bytes m
      have hbLen : b.val.length = 4 := b.property
      obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
      have h4 : (4#usize).val = 4 := rfl
      have h1 : (1#usize).val = 1 := rfl
      have h2 : (2#usize).val = 2 := rfl
      have h3 : (3#usize).val = 3 := rfl
      have h10 : (10#usize).val = 10 := rfl
      have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val := by
        rw [oh_usize_wmul 4#usize st.2 (by rw [h4]; omega), h4]
      have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
        rw [oh_usize_wadd _ 1#usize (by rw [h0v, h1]; omega), h0v, h1]
      have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
        rw [oh_usize_wadd _ 2#usize (by rw [h0v, h2]; omega), h0v, h2]
      have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
        rw [oh_usize_wadd _ 3#usize (by rw [h0v, h3]; omega), h0v, h3]
      have hIdx0 : bs.val[(Usize.wrapping_mul 4#usize st.2).val]? = some b0 := by
        rw [h0v]; exact (hBsSpec st.2.val hi m hm 0 (by decide)).trans hb0
      have hIdx1 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val]? = some b1 := by
        rw [h1v]; exact (hBsSpec st.2.val hi m hm 1 (by decide)).trans hb1
      have hIdx2 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val]? = some b2 := by
        rw [h2v]; exact (hBsSpec st.2.val hi m hm 2 (by decide)).trans hb2
      have hIdx3 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val]? = some b3 := by
        rw [h3v]; exact (hBsSpec st.2.val hi m hm 3 (by decide)).trans hb3
      have hArrEq : Array.make 4#usize [b0, b1, b2, b3] = b := by
        apply array_ext_of_val_eq
        apply List.ext_getElem?
        intro r
        by_cases hr4 : r < 4
        · interval_cases r
          · simpa using hb0.symm
          · simpa using hb1.symm
          · simpa using hb2.symm
          · simpa using hb3.symm
        · have hL1 : (Array.make 4#usize [b0, b1, b2, b3]).val.length = 4 := rfl
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hWordEq : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = m := by
        rw [hArrEq]; exact u32_from_to_le_bytes_local m
      have hmLt : m.val < P24 := hCan st.2.val hi m hm
      have hNotGe : ¬ (m ≥ aspis_core.field.P) := by
        have hP : aspis_core.field.P.val = P24 := by unfold aspis_core.field.P P24; rfl
        change ¬ (aspis_core.field.P.val ≤ m.val); omega
      obtain ⟨out', hout', hget'⟩ := oh_array_update_spec st.1 st.2 m (by rw [h10]; omega)
      have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := by
        rw [oh_usize_wadd st.2 1#usize (by rw [h1]; omega), h1]
      refine ⟨(out', Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · simp only [lift, bind_ok]
        rw [oh_array_index_usize_eq bs _ b0 hIdx0, bind_ok,
            oh_array_index_usize_eq bs _ b1 hIdx1, bind_ok,
            oh_array_index_usize_eq bs _ b2 hIdx2, bind_ok,
            oh_array_index_usize_eq bs _ b3 hIdx3, bind_ok,
            hWordEq, ite_eq_right hNotGe, hout', bind_ok]
      · intro j hj
        rw [hget']
        by_cases hjeq : j = st.2.val
        · subst hjeq; simp [hm]
        · simp only [hjeq, ↓reduceIte]
          exact hInv j (by dsimp only at hj; omega))
    (fun st h0 => by
      have hi : st.2.val = 10 := by omega
      unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
      have hNot : ¬ (st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        show ¬ (st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
      rw [ite_eq_right hNot]
      refine ⟨.Ok st.1, rfl, congrArg core.result.Result.Ok ?_⟩
      apply array_ext_of_val_eq
      apply List.ext_getElem?
      intro j
      by_cases hj : j < 10
      · exact h0.2.2 j (by omega)
      · have hL1 : st.1.val.length = 10 := st.1.property
        have hL2 : d.val.length = 10 := d.property
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
    10 (Array.repeat 10#usize 0#u32, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨res, hResLoop, rfl⟩ := hDec
  have hDecEq : aspis_statement.poseidon24.decode_digest24_canonical bs = .ok (.Ok d) := by
    unfold aspis_statement.poseidon24.decode_digest24_canonical
      aspis_statement.poseidon24.decode_digest24_canonical_loop
    dsimp only
    unfold aspis_core.field.M31.ZERO
    exact hResLoop
  exact ⟨bs, hEncEq, hDecEq⟩

private theorem oh_array_splice_range_spec {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (st en : Usize) (hst : st.val ≤ en.val) (hen : en.val ≤ N.val) (hM : en.val - st.val = M.val) :
    ∃ (s : Slice U8) (back : Slice U8 → Array U8 N) (s2 : Slice U8),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        a { start := st, «end» := en } = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) = .ok s2 ∧
      ∀ k, (back s2).val[k]? =
        if st.val ≤ k ∧ k < en.val then src.val[k - st.val]? else a.val[k]? := by
  have haLen : a.val.length = N.val := a.property
  have hCond : st ≤ en ∧ en ≤ a.to_slice.length := by
    refine ⟨hst, ?_⟩
    simp only [Slice.length, Array.to_slice, Slice.from_val, haLen]
    exact hen
  have hSliceBound : (a.to_slice.val.slice st.val en.val).length ≤ Usize.max := by
    have h1 : (a.to_slice.val.slice st.val en.val).length ≤ a.to_slice.val.length := by
      unfold List.slice; rw [List.length_take, List.length_drop]; omega
    have h2 := a.to_slice.property
    omega
  refine ⟨Slice.from (a.to_slice.val.slice st.val en.val) hSliceBound,
    fun o => Array.from_slice a (Slice.from (List.setSlice! a.to_slice.val st.val o.val)
      (by rw [List.length_setSlice!]; exact a.to_slice.property)),
    Array.to_slice src, ?_, ?_, ?_⟩
  · unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    dsimp only
    rw [ite_eq_left hCond, bind_tc_ok]
  · unfold core.slice.Slice.copy_from_slice
    have hLenEq : (Slice.from (a.to_slice.val.slice st.val en.val) hSliceBound).len =
        (Array.to_slice src).len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val, List.slice,
        List.length_take, List.length_drop, haLen, src.property]
      omega
    rw [ite_eq_left hLenEq]
  · intro k
    have hSetLen : (Slice.from (List.setSlice! a.to_slice.val st.val (Array.to_slice src).val)
        (by rw [List.length_setSlice!]; exact a.to_slice.property)).val.length = N.val := by
      simp only [Slice.from_val, List.length_setSlice!, Array.to_slice]; exact haLen
    rw [Array.from_slice_val a _ hSetLen, Slice.from_val]
    simp only [Array.to_slice, Slice.from_val]
    have hFit : st.val + src.val.length ≤ a.val.length := by rw [src.property]; omega
    rw [list_setSlice_getElem?_local a.val src.val st.val k hFit, src.property]
    have hEn : st.val + M.val = en.val := by omega
    rw [hEn]

private theorem decode_encode_checkpoint_24_master_and_root
    {ck ck' : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    {ckBytes : Array U8 200#usize} {sl : Slice U8}
    (hCan : DigestCanonical ck.global_root)
    (hEnc : encode_checkpoint_24 ck = .ok ckBytes)
    (hSl : sl.val = ckBytes.val)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode sl = .ok (.Ok ck')) :
    ck'.master = ck.master ∧ ck'.global_root = ck.global_root := by
  obtain ⟨rootBytes, hEncRoot, hDecRoot⟩ := digest24_encode_decode_roundtrip_local ck.global_root
    (fun k hk m hm => by
      have h10 : (10#usize).val = 10 := rfl
      have hElem : ck.global_root.val[k]'(by have hp := ck.global_root.property; omega) = m :=
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hm)
      rw [← hElem]; exact hCan ⟨k, hk⟩)
  unfold encode_checkpoint_24 at hEnc
  dsimp only at hEnc
  obtain ⟨⟨s0, b0⟩, hIdx0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s0_, b0_, s0', hIdx0', hCp0', hSp0⟩ := oh_array_splice_range_spec
    (Array.repeat 200#usize 0#u8) aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24
    0#usize 8#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hIdx0'.symm.trans hIdx0)
  obtain ⟨_, hL0, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL0
  obtain ⟨s0'', hCp0, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hCp0'.symm.trans hCp0)
  obtain ⟨⟨s1, b1⟩, hIdx1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s1_, b1_, s1', hIdx1', hCp1', hSp1⟩ := oh_array_splice_range_spec
    (b0 s0') ck.master 8#usize 40#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hIdx1'.symm.trans hIdx1)
  obtain ⟨_, hL1, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL1
  obtain ⟨s1'', hCp1, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hCp1'.symm.trans hCp1)
  obtain ⟨⟨s2, b2⟩, hIdx2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s2_, b2_, s2', hIdx2', hCp2', hSp2⟩ := oh_array_splice_range_spec
    (b1 s1') ck.deployment_domain 40#usize 72#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hIdx2'.symm.trans hIdx2)
  obtain ⟨_, hL2, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL2
  obtain ⟨s2'', hCp2, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hCp2'.symm.trans hCp2)
  obtain ⟨⟨s3, b3⟩, hIdx3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s3_, b3_, s3', hIdx3', hCp3', hSp3⟩ := oh_array_splice_range_spec
    (b2 s2') (core.num.U64.to_le_bytes ck.sequence) 72#usize 80#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hIdx3'.symm.trans hIdx3)
  obtain ⟨_, hL3a, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL3a
  obtain ⟨_, hL3b, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL3b
  obtain ⟨s3'', hCp3, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hCp3'.symm.trans hCp3)
  obtain ⟨⟨s4, b4⟩, hIdx4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s4_, b4_, s4', hIdx4', hCp4', hSp4⟩ := oh_array_splice_range_spec
    (b3 s3') rootBytes 80#usize 120#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hIdx4'.symm.trans hIdx4)
  obtain ⟨_, hR4, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hEncRoot.symm.trans hR4)
  obtain ⟨_, hL4, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective hL4
  obtain ⟨s4'', hCp4, hEnc⟩ := bind_ok_inv hEnc
  cases Result.ok_injective (hCp4'.symm.trans hCp4)
  obtain ⟨⟨_, back5⟩, hIdx5, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c5, hCp5, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back6⟩, hIdx6, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c6, hCp6, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back7⟩, hIdx7, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c7, hCp7, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back8⟩, hIdx8, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c8, hCp8, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back9⟩, hIdx9, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c9, hCp9, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back10⟩, hIdx10, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c10, hCp10, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back11⟩, hIdx11, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c11, hCp11, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, back12⟩, hIdx12, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c12, hCp12, hEnc⟩ := bind_ok_inv hEnc
  have hTailLt : ∀ k < 120, ckBytes.val[k]? = (b4 s4').val[k]? := by
    intro k hk
    have hUpd : ckBytes.val = (back12 c12).val.set 184 ck.bump := by
      unfold Array.update at hEnc
      split at hEnc
      · exact False.elim (fail_eq_ok_false hEnc)
      · have hEq := Result.ok_injective hEnc
        rw [← hEq]; simp [Array.from_val]
    rw [hUpd, List.getElem?_set_ne (by omega)]
    rw [array_index_mut_range_copy_lt_props hIdx12 hCp12 k (by change k < 176; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx11 hCp11 k (by change k < 168; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx10 hCp10 k (by change k < 160; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx9 hCp9 k (by change k < 152; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx8 hCp8 k (by change k < 144; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx7 hCp7 k (by change k < 136; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx6 hCp6 k (by change k < 128; omega)]
    rw [array_index_mut_range_copy_lt_props hIdx5 hCp5 k (by change k < 120; omega)]
  have hMasterBytes : ∀ k < 32, sl.val[8 + k]? = ck.master.val[k]? := by
    intro k hk
    rw [hSl, hTailLt (8 + k) (by omega), hSp4 (8 + k),
      ite_eq_right (by change ¬ (80 ≤ 8 + k ∧ 8 + k < 120); omega),
      hSp3 (8 + k), ite_eq_right (by change ¬ (72 ≤ 8 + k ∧ 8 + k < 80); omega),
      hSp2 (8 + k), ite_eq_right (by change ¬ (40 ≤ 8 + k ∧ 8 + k < 72); omega),
      hSp1 (8 + k), ite_eq_left (by change 8 ≤ 8 + k ∧ 8 + k < 40; omega)]
    change ck.master.val[8 + k - 8]? = ck.master.val[k]?
    rw [Nat.add_sub_cancel_left]
  have hRootBytes : ∀ k < 40, sl.val[80 + k]? = rootBytes.val[k]? := by
    intro k hk
    rw [hSl, hTailLt (80 + k) (by omega), hSp4 (80 + k),
      ite_eq_left (by change 80 ≤ 80 + k ∧ 80 + k < 120; omega)]
    change rootBytes.val[80 + k - 80]? = rootBytes.val[k]?
    rw [Nat.add_sub_cancel_left]
  unfold aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode at hDec
  by_cases hLen : (Slice.len sl != aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES) = true
  · rw [ite_eq_left hLen] at hDec; exact False.elim (ok_err_ne_ok hDec)
  · rw [ite_eq_right hLen] at hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨b, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨b1, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
    obtain ⟨sM, hsM, hDec⟩ := bind_ok_inv hDec
    obtain ⟨rM, hrM, hDec⟩ := bind_ok_inv hDec
    obtain ⟨rM1, hrM1, hDec⟩ := bind_ok_inv hDec
    stepTry hDec valM hValM
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    stepTry hDec _valDom _hValDom
    obtain ⟨b2, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
    obtain ⟨b3, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    stepTry hDec _valSeq _hValSeq
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    obtain ⟨sR, hsR, hDec⟩ := bind_ok_inv hDec
    obtain ⟨rR, hrR, hDec⟩ := bind_ok_inv hDec
    obtain ⟨rR1, hrR1, hDec⟩ := bind_ok_inv hDec
    stepTry hDec valR hValR
    obtain ⟨rDig, hrDig, hDec⟩ := bind_ok_inv hDec
    stepTry hDec valDig hValDig
    obtain ⟨rLanes, _, hDec⟩ := bind_ok_inv hDec
    stepTry hDec _valLanes _hValLanes
    obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
    have hCkEq := core.result.Result.Ok.inj (Result.ok_injective hDec)
    have hsMVal : sM.val = sl.val.slice 8 40 := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsM
      split at hsM
      · rw [← Result.ok_injective hsM, Slice.from_val]; rfl
      · exact False.elim (fail_eq_ok_false hsM)
    have hMasterEq : valM = ck.master := by
      have hMap := map_err_ok_of_try (hValM ▸ hrM1)
      rw [hMap] at hrM
      unfold core.array.TryFromArrayCopySlice.try_from at hrM
      split at hrM
      · have hEq := core.result.Result.Ok.inj (Result.ok_injective hrM)
        apply array_ext_of_val_eq
        apply List.ext_getElem?
        intro k
        by_cases hk : k < 32
        · rw [← hEq]; simp only [Array.from_val, hsMVal, List.slice]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact hMasterBytes k hk
        · have hL1 : valM.val.length = 32 := valM.property
          have hL2 : ck.master.val.length = 32 := ck.master.property
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · exact False.elim (ok_err_ne_ok hrM)
    have hsRVal : sR.val = sl.val.slice 80 120 := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsR
      split at hsR
      · rw [← Result.ok_injective hsR, Slice.from_val]; rfl
      · exact False.elim (fail_eq_ok_false hsR)
    have hValREq : valR = rootBytes := by
      have hMap := map_err_ok_of_try (hValR ▸ hrR1)
      rw [hMap] at hrR
      unfold core.array.TryFromSharedArraySlice.try_from at hrR
      split at hrR
      · have hEq := core.result.Result.Ok.inj (Result.ok_injective hrR)
        apply array_ext_of_val_eq
        apply List.ext_getElem?
        intro k
        by_cases hk : k < 40
        · rw [← hEq]; simp only [Array.from_val, hsRVal, List.slice]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          exact hRootBytes k hk
        · have hL1 : valR.val.length = 40 := valR.property
          have hL2 : rootBytes.val.length = 40 := rootBytes.property
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · exact False.elim (ok_err_ne_ok hrR)
    have hDigEq : valDig = ck.global_root := by
      rw [hValREq, hValDig] at hrDig
      exact core.result.Result.Ok.inj (Result.ok_injective (hrDig.symm.trans hDecRoot))
    rw [← hCkEq]
    exact ⟨hMasterEq, hDigEq⟩

private theorem allPoolCheckpointsAuthentic_preserved_init
    {p sys cb cl masterKey cks sCur sNext funding} {spec : VaultCustodySpec p}
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sCur)
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.init funding)) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sNext := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, _, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, hAtom, hNoForge, _, _, _,
        _, w0, _, w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _, w8⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      have h0 := allPoolCheckpointsAuthentic_preserved_nonPool hInv hAtom hNoForge
      exact allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) h0 w0)
        w1) w2) w3) w4) w5) w6) w7) w8
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, _, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, _, hAtom, hNoForge, _, _, _, _,
        _, w0, _, w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _, w8⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      have h0 := allPoolCheckpointsAuthentic_preserved_nonPool hInv hAtom hNoForge
      exact allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide)
        (allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) h0 w0)
        w1) w2) w3) w4) w5) w6) w7) w8

private theorem allPoolCheckpointsAuthentic_preserved_deposit
    {p sys cb rb cl masterKey cks sCur sNext amt} {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sCur)
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.deposit amt)) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sNext := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h
      obtain ⟨_, prep, settled, hA1, hNF1, hA2, hNF2, _, hWrAt⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      obtain ⟨_, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls
      obtain ⟨ai, pg, j, wPage, hl, ⟨err, hDpw⟩, hpg, _, _, _⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ hWr
      obtain ⟨_, _, u, lw, pw⟩ := hWrAt ai j wPage pg hl ⟨err, hDpw⟩ hpg
      have hSettled := allPoolCheckpointsAuthentic_preserved_nonPool
        (allPoolCheckpointsAuthentic_preserved_nonPool hInv hA1 hNF1) hA2 hNF2
      have hU := allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) hSettled lw
      obtain ⟨hTwo, hOne, hApp⟩ := deposit_page_write_24_prefix_byte3 hDpw
      refine allPoolCheckpointsAuthentic_preserved_rootPage hU pw
        (fun pref hW => (hTwo pref hW).2) (fun pref hW => (hOne pref hW).2) (fun rs rb nf hW => ?_)
      obtain ⟨hdr, hModeEq, hRs64⟩ := hApp rs rb nf hW
      subst hModeEq
      unfold prepare_deposit_writable_page_24 at hPrepPage
      have hLenNone : len = none := by
        have hP := (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrepPage)).1)).2
        exact (Prod.mk.inj hP).1.symm
      subst hLenNone
      have h5184 := write_deposit_accounts_24_samePage_len sdk entry hWr hl hDpw hpg
      have hP1 := nonPool_page_len_or_zero h5184 hA1 hNF1
      have hP2 := nonPool_step_preserves_len_or_zero hP1 hA2 hNF2
      exact ⟨hRs64, lane_write_preserves_len_or_zero hP2 lw⟩
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h
      obtain ⟨_, prep, settled, hPrePhase, hSplPhase, _, hWrAt⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      obtain ⟨_, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls
      obtain ⟨ai, pg, j, wPage, hl, ⟨err, hDpw⟩, hpg, _, _, _⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ hWr
      obtain ⟨_, _, u, lw, pw⟩ := hWrAt ai j wPage pg hl ⟨err, hDpw⟩ hpg
      have hPrepAuth : AllPoolCheckpointsAuthentic24 p masterKey cks prep := by
        cases mode with
        | SamePage _ => exact hPrePhase ▸ hInv
        | FreshGenesis _ _ => exact allPoolCheckpointsAuthentic_preserved_nonPool hInv hPrePhase.1 hPrePhase.2.1
        | FreshRollover _ _ _ => exact allPoolCheckpointsAuthentic_preserved_nonPool hInv hPrePhase.1 hPrePhase.2.1
      cases adj with
      | Native _ => exact False.elim hSplPhase
      | Spl splPlan =>
        obtain ⟨_, _, hA2, hNF2, _, _, _⟩ := hSplPhase
        have hSettled := allPoolCheckpointsAuthentic_preserved_nonPool hPrepAuth hA2 hNF2
        have hU := allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) hSettled lw
        obtain ⟨hTwo, hOne, hApp⟩ := deposit_page_write_24_prefix_byte3 hDpw
        refine allPoolCheckpointsAuthentic_preserved_rootPage hU pw
          (fun pref hW => (hTwo pref hW).2) (fun pref hW => (hOne pref hW).2) (fun rs rb nf hW => ?_)
        obtain ⟨hdr, hModeEq, hRs64⟩ := hApp rs rb nf hW
        subst hModeEq
        have hPrepEq : prep = sCur := hPrePhase
        subst hPrepEq
        unfold prepare_deposit_writable_page_24 at hPrepPage
        have hLenNone : len = none := by
          have hP := (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrepPage)).1)).2
          exact (Prod.mk.inj hP).1.symm
        subst hLenNone
        have h5184 := write_deposit_accounts_24_samePage_len sdk entry hWr hl hDpw hpg
        have hP2 := nonPool_page_len_or_zero h5184 hA2 hNF2
        exact ⟨hRs64, lane_write_preserves_len_or_zero hP2 lw⟩

private theorem allPoolCheckpointsAuthentic_preserved_checkpoint
    {p sys cb rb cl masterKey cks sCur sNext lanes}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sCur)
    (hLaneAuth : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hCkLink : As2cCheckpointLink24 p cb cl masterKey sCur sNext) :
    AllPoolCheckpointsAuthentic24 p masterKey (cks ++ [lanes]) sNext := by
  obtain ⟨exec, hMasterKey, _, hRootMatch⟩ :=
    as2c_checkpoint_link_global_root_matches sdk hLaneAuth hCkLink
  have hCan : DigestCanonical exec.ck.global_root := fun j => by
    obtain ⟨m, hm, hCanM, _⟩ := hRootMatch j
    have h10 : (10#usize).val = 10 := rfl
    have hElem : exec.ck.global_root.val[j.val]'(by have hp := exec.ck.global_root.property; omega) = m :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hm)
    show (exec.ck.global_root.val[j.val]'(by have hp := exec.ck.global_root.property; omega)).val < P24
    rw [hElem]; exact hCanM
  have hPrep : AllPoolCheckpointsAuthentic24 p masterKey cks exec.prep :=
    allPoolCheckpointsAuthentic_preserved_nonPool hInv exec.preAtom exec.preNoForge
  have hMid : AllPoolCheckpointsAuthentic24 p masterKey (cks ++ [lanes]) exec.mid := by
    intro k sl ck' hOwnMid hSl hDec
    by_cases hk : k = exec.ckAI.key
    · subst hk
      obtain ⟨h200, _⟩ := checkpoint_decode_size_and_magic hDec
      obtain ⟨_, hHiLe, hSub, _, _, hData, _⟩ := exec.ckWrite
      have hMidLen : (exec.mid exec.ckAI.key).copied_data.val.length =
          (exec.prep exec.ckAI.key).copied_data.val.length := by
        rw [hData]; unfold spliceBytes
        simp only [List.length_append, List.length_take, List.length_drop]
        have h0 : (0#usize).val = 0 := rfl; omega
      have hPrepLen : (exec.prep exec.ckAI.key).copied_data.val.length = 200 := by
        rw [← hMidLen, ← congrArg List.length hSl]; exact h200
      have hSlEq : sl.val = exec.ckBytes.val := by
        rw [hSl, hData]
        unfold spliceBytes
        have h0 : (0#usize).val = 0 := rfl
        have hCkLen : exec.ckBytes.val.length = 200 := exec.ckBytes.property
        rw [h0, Array.val_to_slice, List.take_zero, List.nil_append,
          List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨hMasterEq, hRootEq⟩ :=
        decode_encode_checkpoint_24_master_and_root hCan exec.encCk hSlEq hDec
      refine ⟨?_, lanes, by simp, ?_⟩
      · rw [hMasterEq, ← hMasterKey]; exact exec.masterBytesEq
      · rw [hRootEq]; exact hRootMatch
    · have hSame := exec.ckWrite.2.2.2.2.2.2 k hk
      obtain ⟨hM, ck0, hMem0, hR0⟩ := hPrep k sl ck' (hSame ▸ hOwnMid) (by rw [← hSame]; exact hSl) hDec
      exact ⟨hM, ck0, List.mem_append_left _ hMem0, hR0⟩
  exact allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) hMid exec.masterWrite

private theorem allPoolCheckpointsAuthentic_preserved_spend
    {p sys cb rb cl masterKey cks sCur sNext q} {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hInv : AllPoolCheckpointsAuthentic24 p masterKey cks sCur)
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.spend q)) :
    AllPoolCheckpointsAuthentic24 p masterKey cks sNext := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨_, _, prep, mid, settled, hAtom, hNoForge, _, hLeg1, hLeg2, hWrAt⟩ :=
        link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
          m marker payer system w f nf serial len ret bytes root idx calls
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWr⟩ := calls
      obtain ⟨l, pg, mark, j, wPage, b, hl, ⟨err, hTpw⟩, hpg, hmark, img, _, _, hMwCall, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ hWr
      obtain ⟨_, _, _, u, rSt, lw, pw, _, hMarkLen, mw⟩ := hWrAt l j wPage pg mark b hl ⟨err, hTpw⟩ hpg hmark img hMwCall
      have hPrep := allPoolCheckpointsAuthentic_preserved_nonPool hInv hAtom hNoForge
      have hLegNative : ∀ {s1 s2 x}, Leg p m ⟨vaultKey, true⟩ s1 s2 x →
          (∀ k, (s2 k).copied_owner = (s1 k).copied_owner ∧ (s2 k).copied_data = (s1 k).copied_data) ∧
          (AllPoolCheckpointsAuthentic24 p masterKey cks s1 →
            AllPoolCheckpointsAuthentic24 p masterKey cks s2) := by
        intro s1 s2 x hL
        rcases x with _ | (spl | nat)
        · change s1 = s2 at hL; subst hL
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => h⟩
        · exact False.elim (Bool.noConfusion hL.1)
        · obtain ⟨_, _, _, _, _, _, hTr⟩ := hL
          exact ⟨fun k => transferLamports_owner_data_eq hTr k,
            fun h => allPoolCheckpointsAuthentic_preserved_transferLamports h hTr⟩
      obtain ⟨hL1Eq, hL1Auth⟩ := hLegNative hLeg1
      obtain ⟨hL2Eq, hL2Auth⟩ := hLegNative hLeg2
      have hSettled := hL2Auth (hL1Auth hPrep)
      have hU := allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) hSettled lw
      obtain ⟨hTwo, hOne, hApp⟩ := terminal_page_write_24_prefix_byte3 hTpw
      have hR : AllPoolCheckpointsAuthentic24 p masterKey cks rSt := by
        refine allPoolCheckpointsAuthentic_preserved_rootPage hU pw
          (fun pref hW => (hTwo pref hW).2) (fun pref hW => (hOne pref hW).2) (fun rs rb nf' hW => ?_)
        have h5184 := write_terminal_state_w24_page_len sdk entry hWr hl hTpw hpg
        have hP1 := nonPool_page_len_or_zero h5184 hAtom hNoForge
        have hP2 : (settled pg.key).copied_owner = p →
            (settled pg.key).copied_data.val.length ≠ 200 ∨ ∀ b ∈ (settled pg.key).copied_data.val, b = 0#u8 := by
          rw [(hL2Eq pg.key).1, (hL1Eq pg.key).1, (hL2Eq pg.key).2, (hL1Eq pg.key).2]
          exact hP1
        exact ⟨hApp rs rb nf' hW, lane_write_preserves_len_or_zero hP2 lw⟩
      exact allPoolCheckpointsAuthentic_preserved_nonCkWrite (by omega : (rSt mark.key).copied_data.val.length ≠ 200) hR mw
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      cases he
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨_, _, prep0, verInfos, prep, mid, settled, hAtom, hNoForge,
        _, _, _, _, _, _, _, _, hLeg1, hLeg2, hWrAt⟩ :=
        link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
          m marker payer system w f nf serial len ret bytes root idx calls
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWr⟩ := calls
      obtain ⟨l, pg, mark, j, wPage, b, hl, ⟨err, hTpw⟩, hpg, hmark, img, _, _, hMwCall, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ hWr
      obtain ⟨_, _, _, u, rSt, lw, pw, _, hMarkLen, mw⟩ := hWrAt l j wPage pg mark b hl ⟨err, hTpw⟩ hpg hmark img hMwCall
      have hPrep := allPoolCheckpointsAuthentic_preserved_nonPool hInv hAtom hNoForge
      have hLegSpl : ∀ {s1 s2 x}, SplLeg24 p token sys' sv initial a m s1 s2 x →
          (AtomPoolOwnerWriteRow24 p s1 s2 ∧ NonPoolNoPoolOwnedForgeRow24 p s1 s2) := by
        intro s1 s2 x hL
        rcases x with _ | (spl | nat)
        · have hEq : s1 = s2 := hL.1
          subst hEq
          exact ⟨fun _ hOwn => ⟨hOwn, rfl, le_rfl⟩, fun _ hNe hEq' => False.elim (hNe hEq')⟩
        · exact ⟨hL.1.2.1, hL.2.2.1⟩
        · exact False.elim hL.2
      obtain ⟨hA1, hNF1⟩ := hLegSpl hLeg1
      obtain ⟨hA2, hNF2⟩ := hLegSpl hLeg2
      have hSettled := allPoolCheckpointsAuthentic_preserved_nonPool
        (allPoolCheckpointsAuthentic_preserved_nonPool hPrep hA1 hNF1) hA2 hNF2
      have hU := allPoolCheckpointsAuthentic_preserved_hi_gt200 (by decide) hSettled lw
      obtain ⟨hTwo, hOne, hApp⟩ := terminal_page_write_24_prefix_byte3 hTpw
      have hR : AllPoolCheckpointsAuthentic24 p masterKey cks rSt := by
        refine allPoolCheckpointsAuthentic_preserved_rootPage hU pw
          (fun pref hW => (hTwo pref hW).2) (fun pref hW => (hOne pref hW).2) (fun rs rb nf' hW => ?_)
        have h5184 := write_terminal_state_w24_page_len sdk entry hWr hl hTpw hpg
        have hP0 := nonPool_page_len_or_zero h5184 hAtom hNoForge
        have hP1 := nonPool_step_preserves_len_or_zero hP0 hA1 hNF1
        have hP2 := nonPool_step_preserves_len_or_zero hP1 hA2 hNF2
        exact ⟨hApp rs rb nf' hW, lane_write_preserves_len_or_zero hP2 lw⟩
      exact allPoolCheckpointsAuthentic_preserved_nonCkWrite (by omega : (rSt mark.key).copied_data.val.length ≠ 200) hR mw

/-! ## 5b. Cross-Transaction Lane Persistence Invariant (Discharging `CheckpointLanesRootMatch24`) -/

/-- Any slice accepted by `PairForestLaneState24.decode` has length `928`, starts with
`MAGIC_LANE_24 = "ASPF24L1"`, and has `ln.lane_id.val < 8`. -/
private theorem oh_usize_add_val {a b c : Usize} (h : (a + b : Result Usize) = .ok c) : c.val = a.val + b.val := by
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h
  split at h
  · rw [← Result.ok_injective h]; rfl
  · exact False.elim (fail_eq_ok_false h)

private theorem oh_usize_mul_val {a b c : Usize} (h : (a * b : Result Usize) = .ok c) : c.val = a.val * b.val := by
  simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt] at h
  split at h
  · rw [← Result.ok_injective h]; rfl
  · exact False.elim (fail_eq_ok_false h)

private theorem oh_lane_account_24_bytes_val {i : Usize}
    (h : aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES = .ok i) : i.val = 928 := by
  unfold aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES
    aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
  obtain ⟨t, ht, h2⟩ := bind_ok_inv h
  obtain ⟨a, ha, ht⟩ := bind_ok_inv ht
  obtain ⟨b, hb, ht⟩ := bind_ok_inv ht
  have haV := oh_usize_add_val ha
  have hbV := oh_usize_mul_val hb
  have htV := oh_usize_add_val ht
  have hiV := oh_usize_add_val h2
  change a.val = 1 + 20 at haV
  change b.val = 40 * a.val at hbV
  change t.val = 8 + b.val at htV
  change i.val = 80 + t.val at hiV
  omega

theorem lane_decode_magic_take8 {s : Slice U8}
    {ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok ln)) :
    s.val.length = 928 ∧
    s.val.take 8 = (aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val ∧
    ln.lane_id.val < 8 := by
  unfold aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1Val : i1.val = 928 := oh_lane_account_24_bytes_val hi1
  obtain ⟨hLenFalse, h⟩ := if_bool_direct_err_inv h
  have h928 : s.val.length = 928 := by
    have hEq : Slice.len s = i1 := bne_eq_false_iff_eq.mp hLenFalse
    have hv := congrArg UScalar.val hEq
    simpa [Slice.len, hi1Val] using hv
  obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨hbFalse, h⟩ := if_bool_direct_err_inv h
  rw [hbFalse] at hb
  have hs0Val : s0.val = s.val.take 8 := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hs0
    split at hs0
    · rw [← Result.ok_injective hs0]; simp [Slice.from_val, List.slice]
    · exact False.elim (fail_eq_ok_false hs0)
  have hTake8 : s.val.take 8 = (aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val := by
    unfold core.cmp.impls.PartialEqShared.ne at hb
    dsimp only [Slice.Insts.CoreCmpPartialEqArray] at hb
    unfold Slice.Insts.CoreCmpPartialEqArray.ne core.slice.cmp.PartialEqSlice.ne at hb
    have hS0Len : s0.val.length = 8 := by rw [hs0Val, List.length_take, h928]; decide
    have hMLen : (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val.length = 8 := by
      unfold aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24; rfl
    have hLenEq : s0.length = (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).length := by
      change s0.val.length = (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val.length
      rw [hS0Len, hMLen]
    rw [ite_eq_left hLenEq] at hb
    have hany := any_ne_u8_pool s0.val (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val
      (by rw [hS0Len, hMLen])
    have hDec : decide (s0.val ≠ (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val) = false :=
      Result.ok_injective (hany.symm.trans hb)
    have hEqVal : s0.val = (aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val := by
      simpa [Array.val_to_slice] using Classical.not_not.mp (of_decide_eq_false hDec)
    exact hs0Val.symm.trans hEqVal
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv h
  obtain ⟨laneId, _, h⟩ := bind_ok_inv h
  obtain ⟨bump, _, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨hNotGe, h⟩ := if_prop_direct_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepTry h _m _hm
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_direct_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepTry h _tr _htr
  have hLnEq := core.result.Result.Ok.inj (Result.ok_injective h)
  have hi3Val : i3.val = laneId.val := by
    have hEq := Result.ok_injective hi3
    rw [← hEq]
    unfold core.convert.num.FromUsizeU8.from
    have hCast : (UScalar.cast .Usize laneId).val = laneId.val := by
      unfold UScalar.cast
      have hS := oh_usize_size_ge_32
      rw [UScalar.size_def] at hS
      have hLt : laneId.val < 2 ^ UScalarTy.Usize.numBits := by
        have h256 : laneId.val < 256 := laneId.hBounds
        omega
      change (BitVec.setWidth UScalarTy.Usize.numBits laneId.bv).toNat = laneId.val
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hLt
    exact hCast
  have hLt8 : laneId.val < 8 := by
    have hCnt : aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24.val = 8 := by
      unfold aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24; rfl
    have : ¬ (aspis_statement.pool_v1.f5w24_types.LANE_COUNT_24.val ≤ i3.val) := hNotGe
    omega
  rw [← hLnEq]
  exact ⟨h928, hTake8, hLt8⟩

theorem lane_decode_size_and_magic {s : Slice U8}
    {ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    (h : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok ln)) :
    s.val.length = 928 ∧ s.val[0]? = some 65#u8 ∧ s.val[2]? = some 80#u8 ∧
    s.val[3]? = some 70#u8 ∧ s.val[6]? = some 76#u8 ∧ ln.lane_id.val < 8 := by
  obtain ⟨h928, hTake, hLt8⟩ := lane_decode_magic_take8 h
  have hAt : ∀ k (hk : k < 8), s.val[k]? = (aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24).val[k]? := by
    intro k hk
    have hT := congrArg (fun l : List U8 => l[k]?) hTake
    simpa [List.getElem?_take_of_lt hk] using hT
  refine ⟨h928, ?_, ?_, ?_, ?_, hLt8⟩
  · simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24] using hAt 0 (by decide)
  · simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24] using hAt 2 (by decide)
  · simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24] using hAt 3 (by decide)
  · simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_LANE_24] using hAt 6 (by decide)

theorem lane_decode_zero_false {s : Slice U8}
    {ln : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    (hZero : ∀ b ∈ s.val, b = 0#u8)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s = .ok (.Ok ln)) :
    False := by
  obtain ⟨_, h0, _⟩ := lane_decode_size_and_magic hDec
  exact (by decide : (65#u8 : U8) ≠ 0#u8) (hZero 65#u8 (List.mem_of_getElem? h0))

private theorem decode_master_size_and_byte0 {s : Slice U8}
    {m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok m)) :
    s.val.length = 384 ∧ s.val[0]? = some 65#u8 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  obtain ⟨hLenFalse, h⟩ := if_bool_direct_err_inv h
  have h384 : s.val.length = 384 := by
    have hEq := bne_eq_false_iff_eq.mp hLenFalse
    have hv := congrArg UScalar.val hEq
    simpa [Slice.len, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hv
  obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨hbFalse, _⟩ := if_bool_direct_err_inv h
  rw [hbFalse] at hb
  have hs0Val : s0.val = s.val.take 4 := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs0
    split at hs0
    · rw [← Result.ok_injective hs0]; simp [Slice.from_val, List.slice]
    · exact False.elim (fail_eq_ok_false hs0)
  have hs1Val : s1.val = (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC).val := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice] at hs1
    rw [← Result.ok_injective hs1]; simp [Array.val_to_slice]
  have hTake4 : s0.val = s1.val := by
    unfold core.cmp.PartialEq.ne.trait_default at hb
    dsimp only [Slice.Insts.CoreCmpPartialEqSlice] at hb
    unfold core.cmp.PartialEq.ne.default core.slice.cmp.PartialEqSlice.eq at hb
    obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv hb
    have hL0 : s0.val.length = 4 := by rw [hs0Val, List.length_take, h384]; decide
    have hL1 : s1.val.length = 4 := by
      rw [hs1Val]; unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC; rfl
    have hLenEq : s0.length = s1.length := by change s0.val.length = s1.val.length; rw [hL0, hL1]
    rw [ite_eq_left hLenEq] at hEqB
    have hAllEq : ∀ xs ys : List U8, xs.length = ys.length →
        List.allM (fun x : U8 × U8 =>
          ok (decide (¬ core.cmp.impls.PartialEqU8.ne x.1 x.2 = true)))
          (xs.zip ys) = .ok (decide (xs = ys)) := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp at h
      | cons a xs ih =>
        intro ys h
        cases ys with
        | nil => simp at h
        | cons b ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp only [List.zip_cons_cons, List.allM_cons]
          by_cases hab : a = b
          · subst hab
            simp only [core.cmp.impls.PartialEqU8.ne, List.cons.injEq, true_and, bind_tc_ok]
            exact ih ys h
          · simp only [core.cmp.impls.PartialEqU8.ne, hab, not_false_eq_true,
              decide_true, not_true_eq_false, decide_false, List.cons.injEq, false_and,
              bind_tc_ok, Bool.false_eq_true, ↓reduceIte, Pure.pure]
    have hEqB' : List.allM (fun x : U8 × U8 =>
          ok (decide (¬ core.cmp.impls.PartialEqU8.ne x.1 x.2 = true)))
          (s0.val.zip s1.val) = .ok eqB := by
      simpa [liftFun2, bind_ok] using hEqB
    have hDecEq := Result.ok_injective ((hAllEq s0.val s1.val (by rw [hL0, hL1])).symm.trans hEqB')
    rw [← hDecEq] at hNot
    have hF := Result.ok_injective hNot
    by_contra hNe
    simp [hNe] at hF
  have h0 : s.val[0]? = some 65#u8 := by
    have hT := congrArg (fun l : List U8 => l[0]?) (hs0Val.symm.trans (hTake4.trans hs1Val))
    simp only [List.getElem?_take_of_lt (by decide : 0 < 4)] at hT
    simpa [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC] using hT
  exact ⟨h384, h0⟩

private theorem array_index_mut_rangeTo_copy_props {N : Usize} {a : Array U8 N}
    {s s2 src : Slice U8} {back : Slice U8 → Array U8 N} {en : Usize}
    (hIdx : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      a { «end» := en } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    ∀ k, k < en.val → (back s2).val[k]? = src.val[k]? := by
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice at hIdx
  dsimp only at hIdx
  obtain ⟨⟨s', backS⟩, hSIdx, hPair⟩ := bind_ok_inv hIdx
  have hPair' := Result.ok_injective hPair
  have hsEq := (Prod.mk.inj hPair').1
  have hBackEq := (Prod.mk.inj hPair').2
  rw [← hsEq] at hCopy
  obtain ⟨hSLen, hSB⟩ := slice_index_mut_rangeTo_copy_props hSIdx hCopy
  intro k hk
  rw [← hBackEq]
  dsimp only
  have hLenN : (backS s2).val.length = N.val := by rw [hSLen]; simp [Array.to_slice, a.property]
  rw [Array.from_slice_val a (backS s2) hLenN, hSB k hk]

private theorem encode_master_bytes_0_2
    {m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    {bs : Array U8 384#usize}
    (hEnc : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 m =
      .ok (.Ok bs)) :
    bs.val[0]? = some 65#u8 ∧ bs.val[2]? = some 77#u8 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 at hEnc
  obtain ⟨r, _, hEnc⟩ := bind_ok_inv hEnc
  stepTry hEnc _v _hv
  obtain ⟨⟨s, back0⟩, h0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s1, hs1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s2, hc0, hEnc⟩ := bind_ok_inv hEnc
  have hs1Eq : s1 = Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC :=
    (Result.ok_injective hs1).symm
  rw [hs1Eq] at hc0
  have hMagic := array_index_mut_rangeTo_copy_props h0 hc0
  obtain ⟨o2, ho2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨i, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o3, ho3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o4, ho4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o5, ho5, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨s3, back1⟩, h1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨a, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s4, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s5, hc1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨s6, back2⟩, h2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨a1, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s7, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s8, hc2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o8, ho8, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨i1, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o9, ho9, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨i2, hi2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨s9, back3⟩, h3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨a2, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s10, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s11, hc3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨s12, back4⟩, h4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨r1, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨r2, _, hEnc⟩ := bind_ok_inv hEnc
  stepTry hEnc val hVal
  obtain ⟨s13, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s14, hc4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s15, hs15, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨i3, hi3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨iter, hiter, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o12, ho12, hOk⟩ := bind_ok_inv hEnc
  have hBsEq : o12 = bs := core.result.Result.Ok.inj (Result.ok_injective hOk)
  subst hBsEq
  have hIterEq : iter = { iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩, count := 0#usize } := by
    have hs15Eq : s15 = Array.to_slice m.last_checkpoint_lane_sequences := (Result.ok_injective hs15).symm
    subst hs15Eq
    have hi3Eq : i3 = ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩ := (Result.ok_injective hi3).symm
    subst hi3Eq
    exact (Result.ok_injective hiter).symm
  subst hIterEq
  set o11 := back4 s14
  have hSeqLoop := aeneas_loop_spec
    (fun (st : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64) × Array U8 384#usize) =>
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop.body st.1 st.2)
    (fun rem st =>
      rem + st.1.count.val = 8 ∧ st.1.count.val ≤ 8 ∧
      st.1.iter = ⟨Array.to_slice m.last_checkpoint_lane_sequences, st.1.count.val⟩ ∧
      (∀ k < 4, st.2.val[k]? = o11.val[k]?))
    (fun out => ∀ k < 4, out.val[k]? = o11.val[k]?)
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hIt, hLow⟩ := hP
      have hc : st.1.count.val < 8 := by omega
      have hArrLen : m.last_checkpoint_lane_sequences.val.length = 8 :=
        m.last_checkpoint_lane_sequences.property
      have hIncCnt : (Usize.wrapping_add st.1.count 1#usize).val = st.1.count.val + 1 :=
        oh_usize_wadd st.1.count 1#usize (by change st.1.count.val + 1 < 2 ^ 32; omega)
      have hNext : ∃ seq iter1,
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter U64) st.1 =
            .ok (some (st.1.count, seq), iter1) ∧
          iter1.count.val = st.1.count.val + 1 ∧
          iter1.iter = ⟨Array.to_slice m.last_checkpoint_lane_sequences, iter1.count.val⟩ := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
        dsimp only
        rw [hIt]
        have hLtLen : st.1.count.val < (Array.to_slice m.last_checkpoint_lane_sequences).len.val := by
          simp [Slice.len, Array.to_slice, hArrLen]; exact hc
        rw [dite_eq_left hLtLen, bind_ok]
        dsimp only
        have hAdd : (st.1.count + 1#usize : Result Usize) = .ok (Usize.wrapping_add st.1.count 1#usize) := by
          have hS := oh_usize_size_ge_32
          rw [UScalar.size_def] at hS
          simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
          have hBnd : UScalar.check_bounds .Usize (Add.add st.1.count.val (1#usize).val) = true := by
            unfold UScalar.check_bounds
            simp only [decide_eq_true_eq]
            change st.1.count.val + 1 < 2 ^ UScalarTy.Usize.numBits
            omega
          rw [dite_eq_left hBnd]
          change Result.ok (UScalar.ofNatCore (Add.add st.1.count.val (1#usize).val) _) =
            Result.ok (Usize.wrapping_add st.1.count 1#usize)
          congr 1; apply UScalar.val_eq_imp
          rw [hIncCnt]; rfl
        rw [hAdd]
        exact ⟨m.last_checkpoint_lane_sequences.to_slice[st.1.count.val],
          { iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, st.1.count.val + 1⟩,
            count := Usize.wrapping_add st.1.count 1#usize },
          bind_tc_ok _ _, hIncCnt, by simp [hIncCnt]⟩
      obtain ⟨seq, iter1, hNextEq, hCnt1, hIt1⟩ := hNext
      set stOff := Usize.wrapping_add
        aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET
        (Usize.wrapping_mul 8#usize st.1.count)
      set enOff := Usize.wrapping_add stOff 8#usize
      have hMulV : (Usize.wrapping_mul 8#usize st.1.count).val = 8 * st.1.count.val :=
        oh_usize_wmul 8#usize st.1.count (by change 8 * st.1.count.val < 2 ^ 32; omega)
      have hOff320 : aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET.val = 320 := by
        unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_LAST_SEQUENCES_OFFSET; rfl
      have hStV : stOff.val = 320 + 8 * st.1.count.val := by
        rw [oh_usize_wadd _ _ (by rw [hOff320, hMulV]; omega), hOff320, hMulV]
      have hEnV : enOff.val = 320 + 8 * st.1.count.val + 8 := by
        rw [oh_usize_wadd _ _ (by rw [hStV]; change _ + 8 < 2 ^ 32; omega), hStV]; rfl
      obtain ⟨sL, bL, sL2, hIdxL, hCpL, hGetL⟩ :=
        oh_array_splice_range_spec st.2 (core.num.U64.to_le_bytes seq) stOff enOff
          (by omega) (by change enOff.val ≤ 384; omega) (by change enOff.val - stOff.val = 8; omega)
      refine ⟨(iter1, bL sL2), ?_, by dsimp only; omega, by dsimp only; omega, hIt1, ?_⟩
      · unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop.body
        rw [hNextEq, bind_ok]
        simp only [lift, bind_ok]
        change (do
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) st.2 { start := stOff, «end» := enOff }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s
            (Array.to_slice (core.num.U64.to_le_bytes seq))
          ok (ControlFlow.cont (iter1, index_mut_back s2))) = _
        rw [hIdxL, bind_tc_ok]; dsimp only; rw [hCpL, bind_tc_ok]
      · intro k hk; rw [hGetL, ite_eq_right (by omega)]; exact hLow k hk)
    (fun st h0 => by
      have hc : st.1.count.val = 8 := by omega
      unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop.body
      have hNext : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter U64) st.1 = .ok (none, st.1) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
        dsimp only
        rw [h0.2.2.1]
        have hNotLt : ¬ (st.1.count.val < (Array.to_slice m.last_checkpoint_lane_sequences).len.val) := by
          simp [Slice.len, Array.to_slice, m.last_checkpoint_lane_sequences.property, hc]
        rw [dite_eq_right hNotLt, bind_ok]
        rcases st with ⟨⟨it, cnt⟩, arr⟩
        have hIt' : it = ⟨Array.to_slice m.last_checkpoint_lane_sequences, cnt.val⟩ := h0.2.2.1
        rw [hIt']
        rfl
      rw [hNext, bind_ok]
      exact ⟨st.2, rfl, h0.2.2.2⟩)
    8 ({ iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩, count := 0#usize }, o11)
    ⟨by change 8 + 0 = 8; omega, by change 0 ≤ 8; omega, rfl, fun _ _ => rfl⟩
  obtain ⟨out12, hLoopEq, hOutLow⟩ := hSeqLoop
  have hLoopDef : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1_loop
      { iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩, count := 0#usize } o11 = .ok out12 :=
    hLoopEq
  cases Result.ok_injective (ho12.symm.trans hLoopDef)
  have hUpd : ∀ {N : Usize} {arr arr' : Array U8 N} {idx : Usize} {v : U8},
      Array.update arr idx v = .ok arr' → ∀ k, k ≠ idx.val → arr'.val[k]? = arr.val[k]? := by
    intro N arr arr' idx v hU k hk
    unfold Array.update at hU
    split at hU
    · exact False.elim (fail_eq_ok_false hU)
    · rw [← Result.ok_injective hU, Array.from_val, List.getElem?_set_ne hk.symm]
  have hi2Gt : 4 ≤ i2.val := by
    unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_POLICY_OFFSET
      aspis_statement.pool_v1.pair_forest_accounts.MASTER_IDENTITY_OFFSET
      aspis_statement.pool_v1.format.POOL_V1_IDENTITY_BYTES at hi2
    have hV := oh_usize_add_val hi2
    change i2.val = 64 + 144 at hV; omega
  have hLowEq : ∀ k < 4, o12.val[k]? = (Array.to_slice aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC).val[k]? := by
    intro k hk
    rw [hOutLow k hk]
    rw [array_index_mut_range_copy_lt_props h4 hc4 k (by omega)]
    rw [array_index_mut_range_copy_lt_props h3 hc3 k (by
      unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_IDENTITY_OFFSET; change k < 64; omega)]
    rw [hUpd ho9 k (by
      unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_HAS_CHECKPOINT_OFFSET; change k ≠ 49; omega)]
    rw [hUpd ho8 k (by
      unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_INITIALIZED_MASK_OFFSET; change k ≠ 48; omega)]
    rw [array_index_mut_range_copy_lt_props h2 hc2 k (by
      unfold aspis_statement.pool_v1.pair_forest_accounts.MASTER_NEXT_CHECKPOINT_OFFSET; change k < 40; omega)]
    rw [array_index_mut_range_copy_lt_props h1 hc1 k (by change k < 8; omega)]
    rw [hUpd ho5 k (by change k ≠ 7; omega)]
    rw [hUpd ho4 k (by change k ≠ 6; omega)]
    rw [hUpd ho3 k (by change k ≠ 5; omega)]
    rw [hUpd ho2 k (by change k ≠ 4; omega)]
    exact hMagic k (by change k < 4; omega)
  exact ⟨by simpa [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC] using hLowEq 0 (by decide),
         by simpa [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC] using hLowEq 2 (by decide)⟩

private theorem encode_checkpoint_24_byte0_byte6
    {ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24}
    {ckBytes : Array U8 200#usize}
    (hEnc : encode_checkpoint_24 ck = .ok ckBytes) :
    ckBytes.val[0]? = some 65#u8 ∧ ckBytes.val[6]? = some 67#u8 := by
  unfold encode_checkpoint_24 at hEnc
  obtain ⟨⟨s0, b0⟩, hI0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨sM, hsM, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s0', hC0, hEnc⟩ := bind_ok_inv hEnc
  have hsMEq : sM = Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24 :=
    (Result.ok_injective hsM).symm
  rw [hsMEq] at hC0
  obtain ⟨s0'', b0'', s0''', hI0', hC0', hGet0⟩ :=
    oh_array_splice_range_spec (Array.repeat 200#usize 0#u8)
      aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24 0#usize 8#usize
      (by decide) (by decide) (by decide)
  cases Result.ok_injective (hI0'.symm.trans hI0)
  cases Result.ok_injective (hC0'.symm.trans hC0)
  have hMagic : ∀ k < 8, (b0 s0').val[k]? =
      (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val[k]? := by
    intro k hk
    rw [hGet0 k, ite_eq_left (by change 0 ≤ k ∧ k < 8; omega)]
    simp [Array.val_to_slice]
  obtain ⟨⟨_, b1⟩, hI1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s1', hC1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b2⟩, hI2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s2', hC2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b3⟩, hI3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s3', hC3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b4⟩, hI4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s4', hC4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b5⟩, hI5, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c5, hC5, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b6⟩, hI6, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c6, hC6, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b7⟩, hI7, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c7, hC7, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b8⟩, hI8, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c8, hC8, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b9⟩, hI9, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c9, hC9, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b10⟩, hI10, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c10, hC10, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b11⟩, hI11, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c11, hC11, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨_, b12⟩, hI12, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨c12, hC12, hEnc⟩ := bind_ok_inv hEnc
  have hUpd : ckBytes.val = (b12 c12).val.set 184 ck.bump := by
    unfold Array.update at hEnc
    dsimp only at hEnc
    split at hEnc
    · exact False.elim (fail_eq_ok_false hEnc)
    · rw [← Result.ok_injective hEnc]; simp [Array.from_val]
  have hLt8 : ∀ k < 8, ckBytes.val[k]? = (Array.to_slice aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24).val[k]? := by
    intro k hk
    rw [hUpd, List.getElem?_set_ne (by omega)]
    rw [array_index_mut_range_copy_lt_props hI12 hC12 k (by change k < 176; omega)]
    rw [array_index_mut_range_copy_lt_props hI11 hC11 k (by change k < 168; omega)]
    rw [array_index_mut_range_copy_lt_props hI10 hC10 k (by change k < 160; omega)]
    rw [array_index_mut_range_copy_lt_props hI9 hC9 k (by change k < 152; omega)]
    rw [array_index_mut_range_copy_lt_props hI8 hC8 k (by change k < 144; omega)]
    rw [array_index_mut_range_copy_lt_props hI7 hC7 k (by change k < 136; omega)]
    rw [array_index_mut_range_copy_lt_props hI6 hC6 k (by change k < 128; omega)]
    rw [array_index_mut_range_copy_lt_props hI5 hC5 k (by change k < 120; omega)]
    rw [array_index_mut_range_copy_lt_props hI4 hC4 k (by change k < 80; omega)]
    rw [array_index_mut_range_copy_lt_props hI3 hC3 k (by change k < 72; omega)]
    rw [array_index_mut_range_copy_lt_props hI2 hC2 k (by change k < 40; omega)]
    rw [array_index_mut_range_copy_lt_props hI1 hC1 k (by change k < 8; omega)]
    exact hMagic k hk
  exact ⟨by simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24] using hLt8 0 (by decide),
         by simpa [aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24] using hLt8 6 (by decide)⟩

private theorem u64_from_to_le_bytes_local (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  cases x with
  | mk bv =>
    unfold core.num.U64.from_le_bytes core.num.U64.to_le_bytes
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cast]
    have hV : (@Array.from U8 8#usize (List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes)
        (by simp [UScalarTy.U64_numBits_eq])).val = List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes :=
      Array.from_val _ _
    rw [hV, List.map_map]
    have hId : (U8.bv ∘ (@UScalar.mk UScalarTy.U8)) = id := rfl
    rw [hId, List.map_id, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem decode_encode_digest24_canonical_eq {d d' : Array aspis_core.field.M31 10#usize}
    {bs : Array U8 40#usize}
    (hEnc : aspis_statement.poseidon24.encode_digest24_canonical d = .ok bs)
    (hDec : aspis_statement.poseidon24.decode_digest24_canonical bs = .ok (.Ok d')) :
    d' = d := by
  by_cases hCan : ∀ k : Nat, k < 10 → ∀ m, d.val[k]? = some m → m.val < P24
  · obtain ⟨bs0, hEnc0, hDec0⟩ := digest24_encode_decode_roundtrip_local d hCan
    cases Result.ok_injective (hEnc0.symm.trans hEnc)
    exact core.result.Result.Ok.inj (Result.ok_injective (hDec.symm.trans hDec0))
  · exfalso
    have hDigElems : aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
      unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS; rfl
    have hBsSpec : ∀ j < 10, ∀ m, d.val[j]? = some m →
        ∀ r < 4, bs.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]? := by
      have hEncSpec := aeneas_loop_spec
        (fun (st : Array U8 40#usize × Usize) =>
          aspis_statement.poseidon24.encode_digest24_canonical_loop.body d st.1 st.2)
        (fun rem st => rem + st.2.val = 10 ∧ st.2.val ≤ 10 ∧
          ∀ j < st.2.val, ∀ m, d.val[j]? = some m →
            ∀ r < 4, st.1.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
        (fun out => ∀ j < 10, ∀ m, d.val[j]? = some m →
          ∀ r < 4, out.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
        (fun rem st hP => by
          obtain ⟨hRem, hLe, hInv⟩ := hP
          have hi : st.2.val < 10 := by omega
          unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
          have hLt : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
            show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
          rw [ite_eq_left hLt]
          have hdLen : d.val.length = 10 := d.property
          obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
            ⟨d.val[st.2.val]'(by omega), List.getElem?_eq_getElem _⟩
          rw [oh_array_index_usize_eq d st.2 m hm, bind_ok]
          set b := core.num.U32.to_le_bytes m
          have hbLen : b.val.length = 4 := b.property
          obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
          obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
          obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
          obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
          have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
            oh_usize_wmul 4#usize st.2 (by change 4 * st.2.val < 2 ^ 32; omega)
          have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
            rw [oh_usize_wadd _ 1#usize (by rw [h0v]; change _ + 1 < 2 ^ 32; omega), h0v]; rfl
          have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
            rw [oh_usize_wadd _ 2#usize (by rw [h0v]; change _ + 2 < 2 ^ 32; omega), h0v]; rfl
          have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
            rw [oh_usize_wadd _ 3#usize (by rw [h0v]; change _ + 3 < 2 ^ 32; omega), h0v]; rfl
          obtain ⟨o1, ho1, hget1⟩ := oh_array_update_spec st.1 _ b0 (by rw [h0v]; change _ < 40; omega)
          obtain ⟨o2, ho2, hget2⟩ := oh_array_update_spec o1 _ b1 (by rw [h1v]; change _ < 40; omega)
          obtain ⟨o3, ho3, hget3⟩ := oh_array_update_spec o2 _ b2 (by rw [h2v]; change _ < 40; omega)
          obtain ⟨o4, ho4, hget4⟩ := oh_array_update_spec o3 _ b3 (by rw [h3v]; change _ < 40; omega)
          have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
            oh_usize_wadd st.2 1#usize (by change st.2.val + 1 < 2 ^ 32; omega)
          refine ⟨(o4, Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
          · simp only [lift, bind_ok]
            rw [oh_array_index_usize_eq b 0#usize b0 hb0, bind_ok, ho1, bind_ok,
                oh_array_index_usize_eq b 1#usize b1 hb1, bind_ok, ho2, bind_ok,
                oh_array_index_usize_eq b 2#usize b2 hb2, bind_ok, ho3, bind_ok,
                oh_array_index_usize_eq b 3#usize b3 hb3, bind_ok, ho4, bind_ok]
          · intro j hj m' hm' r hr
            rw [hget4, hget3, hget2, hget1, h3v, h2v, h1v, h0v]
            by_cases hjeq : j = st.2.val
            · subst hjeq
              cases Option.some.inj (hm'.symm.trans hm)
              interval_cases r
              · simpa [b] using hb0.symm
              · simpa [b] using hb1.symm
              · simpa [b] using hb2.symm
              · simpa [b] using hb3.symm
            · dsimp only at hj
              have hNe0 : 4 * j + r ≠ 4 * st.2.val := by omega
              have hNe1 : 4 * j + r ≠ 4 * st.2.val + 1 := by omega
              have hNe2 : 4 * j + r ≠ 4 * st.2.val + 2 := by omega
              have hNe3 : 4 * j + r ≠ 4 * st.2.val + 3 := by omega
              simp only [hNe0, hNe1, hNe2, hNe3, ↓reduceIte]
              exact hInv j (by omega) m' hm' r hr)
        (fun st h0 => by
          have hi : st.2.val = 10 := by omega
          unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
          have hNot : ¬ (st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
            show ¬ (st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
          rw [ite_eq_right hNot]
          exact ⟨st.1, rfl, by simpa [hi] using h0.2.2⟩)
        10 (Array.repeat 40#usize 0#u8, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      obtain ⟨bs1, hL1, hSp1⟩ := hEncSpec
      cases Result.ok_injective (hL1.symm.trans hEnc)
      exact hSp1
    have hBadEx : ∃ k, k < 10 ∧ ∃ m, d.val[k]? = some m ∧ P24 ≤ m.val := by
      push Not at hCan; exact hCan
    let k0 := Nat.find hBadEx
    have hk0Spec := Nat.find_spec hBadEx
    have hk0Lt : k0 < 10 := hk0Spec.1
    have hk0Min : ∀ j < k0, ∀ m, d.val[j]? = some m → m.val < P24 := by
      intro j hj m hm
      by_contra hGe
      exact Nat.find_min hBadEx hj ⟨by omega, m, hm, Nat.le_of_not_lt hGe⟩
    have hErr := aeneas_loop_spec
      (fun (st : Array aspis_core.field.M31 10#usize × Usize) =>
        aspis_statement.poseidon24.decode_digest24_canonical_loop.body bs st.1 st.2)
      (fun rem st => rem + st.2.val = k0 ∧ st.2.val ≤ k0)
      (fun res => res = .Err ())
      (fun rem st hP => by
        obtain ⟨hRem, hLe⟩ := hP
        have hi : st.2.val < k0 := by omega
        unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
        have hLt : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
          show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
        rw [ite_eq_left hLt]
        have hdLen : d.val.length = 10 := d.property
        obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
          ⟨d.val[st.2.val]'(by omega), List.getElem?_eq_getElem _⟩
        set b := core.num.U32.to_le_bytes m
        have hbLen : b.val.length = 4 := b.property
        obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
        have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
          oh_usize_wmul 4#usize st.2 (by change 4 * st.2.val < 2 ^ 32; omega)
        have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
          rw [oh_usize_wadd _ 1#usize (by rw [h0v]; change _ + 1 < 2 ^ 32; omega), h0v]; rfl
        have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
          rw [oh_usize_wadd _ 2#usize (by rw [h0v]; change _ + 2 < 2 ^ 32; omega), h0v]; rfl
        have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
          rw [oh_usize_wadd _ 3#usize (by rw [h0v]; change _ + 3 < 2 ^ 32; omega), h0v]; rfl
        have hIdx0 : bs.val[(Usize.wrapping_mul 4#usize st.2).val]? = some b0 := by
          rw [h0v]; exact (hBsSpec st.2.val (by omega) m hm 0 (by decide)).trans hb0
        have hIdx1 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val]? = some b1 := by
          rw [h1v]; exact (hBsSpec st.2.val (by omega) m hm 1 (by decide)).trans hb1
        have hIdx2 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val]? = some b2 := by
          rw [h2v]; exact (hBsSpec st.2.val (by omega) m hm 2 (by decide)).trans hb2
        have hIdx3 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val]? = some b3 := by
          rw [h3v]; exact (hBsSpec st.2.val (by omega) m hm 3 (by decide)).trans hb3
        have hArrEq : Array.make 4#usize [b0, b1, b2, b3] = b := by
          apply array_ext_of_val_eq; apply List.ext_getElem?; intro r
          by_cases hr4 : r < 4
          · interval_cases r
            · simpa using hb0.symm
            · simpa using hb1.symm
            · simpa using hb2.symm
            · simpa using hb3.symm
          · have hL1 : (Array.make 4#usize [b0, b1, b2, b3]).val.length = 4 := rfl
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have hWordEq : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = m := by
          rw [hArrEq]; exact u32_from_to_le_bytes_local m
        have hmLt : m.val < P24 := hk0Min st.2.val hi m hm
        have hNotGe : ¬ (m ≥ aspis_core.field.P) := by
          have hP : aspis_core.field.P.val = P24 := by unfold aspis_core.field.P P24; rfl
          change ¬ (aspis_core.field.P.val ≤ m.val); omega
        obtain ⟨out', hout', _⟩ := oh_array_update_spec st.1 st.2 m (by change st.2.val < 10; omega)
        have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
          oh_usize_wadd st.2 1#usize (by change st.2.val + 1 < 2 ^ 32; omega)
        refine ⟨(out', Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
        simp only [lift, bind_ok]
        rw [oh_array_index_usize_eq bs _ b0 hIdx0, bind_ok,
            oh_array_index_usize_eq bs _ b1 hIdx1, bind_ok,
            oh_array_index_usize_eq bs _ b2 hIdx2, bind_ok,
            oh_array_index_usize_eq bs _ b3 hIdx3, bind_ok,
            hWordEq, ite_eq_right hNotGe, hout', bind_ok])
      (fun st h0 => by
        have hi : st.2.val = k0 := by omega
        unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
        have hLt : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
          show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
        rw [ite_eq_left hLt]
        obtain ⟨m, hm, hmGe⟩ := hk0Spec.2
        have hm' : d.val[st.2.val]? = some m := by rw [hi]; exact hm
        set b := core.num.U32.to_le_bytes m
        have hbLen : b.val.length = 4 := b.property
        obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
        obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
        have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
          oh_usize_wmul 4#usize st.2 (by change 4 * st.2.val < 2 ^ 32; omega)
        have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
          rw [oh_usize_wadd _ 1#usize (by rw [h0v]; change _ + 1 < 2 ^ 32; omega), h0v]; rfl
        have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
          rw [oh_usize_wadd _ 2#usize (by rw [h0v]; change _ + 2 < 2 ^ 32; omega), h0v]; rfl
        have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
          rw [oh_usize_wadd _ 3#usize (by rw [h0v]; change _ + 3 < 2 ^ 32; omega), h0v]; rfl
        have hIdx0 : bs.val[(Usize.wrapping_mul 4#usize st.2).val]? = some b0 := by
          rw [h0v]; exact (hBsSpec st.2.val (by omega) m hm' 0 (by decide)).trans hb0
        have hIdx1 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val]? = some b1 := by
          rw [h1v]; exact (hBsSpec st.2.val (by omega) m hm' 1 (by decide)).trans hb1
        have hIdx2 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val]? = some b2 := by
          rw [h2v]; exact (hBsSpec st.2.val (by omega) m hm' 2 (by decide)).trans hb2
        have hIdx3 : bs.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val]? = some b3 := by
          rw [h3v]; exact (hBsSpec st.2.val (by omega) m hm' 3 (by decide)).trans hb3
        have hArrEq : Array.make 4#usize [b0, b1, b2, b3] = b := by
          apply array_ext_of_val_eq; apply List.ext_getElem?; intro r
          by_cases hr4 : r < 4
          · interval_cases r
            · simpa using hb0.symm
            · simpa using hb1.symm
            · simpa using hb2.symm
            · simpa using hb3.symm
          · have hL1 : (Array.make 4#usize [b0, b1, b2, b3]).val.length = 4 := rfl
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have hWordEq : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = m := by
          rw [hArrEq]; exact u32_from_to_le_bytes_local m
        have hGe : m ≥ aspis_core.field.P := by
          have hP : aspis_core.field.P.val = P24 := by unfold aspis_core.field.P P24; rfl
          show aspis_core.field.P.val ≤ m.val; omega
        refine ⟨.Err (), ?_, rfl⟩
        simp only [lift, bind_ok]
        rw [oh_array_index_usize_eq bs _ b0 hIdx0, bind_ok,
            oh_array_index_usize_eq bs _ b1 hIdx1, bind_ok,
            oh_array_index_usize_eq bs _ b2 hIdx2, bind_ok,
            oh_array_index_usize_eq bs _ b3 hIdx3, bind_ok,
            hWordEq, ite_eq_left hGe])
      k0 (Array.repeat 10#usize 0#u32, 0#usize) ⟨by change k0 + 0 = k0; omega, by change 0 ≤ k0; omega⟩
    obtain ⟨res, hResLoop, rfl⟩ := hErr
    have hDecErr : aspis_statement.poseidon24.decode_digest24_canonical bs = .ok (.Err ()) := by
      unfold aspis_statement.poseidon24.decode_digest24_canonical
        aspis_statement.poseidon24.decode_digest24_canonical_loop
      dsimp only
      unfold aspis_core.field.M31.ZERO
      exact hResLoop
    exact ok_err_ne_ok (hDecErr.symm.trans hDec)

private theorem decode_encode_tree_24_eq
    {t t' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    {bs : Array U8 848#usize} {sl : Slice U8}
    (hEnc : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode t = .ok bs)
    (hSl : sl.val = bs.val)
    (hDec : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode sl = .ok (.Ok t')) :
    t' = t := by
  unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode at hEnc
  obtain ⟨⟨s0, b0⟩, hI0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨idxB, hIdxB, hEnc⟩ := bind_ok_inv hEnc
  have hIdxBEq : idxB = core.num.U64.to_le_bytes t.next_leaf_index := (Result.ok_injective hIdxB).symm
  subst hIdxBEq
  obtain ⟨s1, hs1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s2, hC0, hEnc⟩ := bind_ok_inv hEnc
  have hs1Eq : s1 = Array.to_slice (core.num.U64.to_le_bytes t.next_leaf_index) := (Result.ok_injective hs1).symm
  rw [hs1Eq] at hC0
  obtain ⟨s0', b0', s2', hI0', hC0', hGet0⟩ :=
    oh_array_splice_range_spec (Array.repeat 848#usize 0#u8)
      (core.num.U64.to_le_bytes t.next_leaf_index) 0#usize 8#usize
      (by decide) (by decide) (by decide)
  cases Result.ok_injective (hI0'.symm.trans hI0)
  cases Result.ok_injective (hC0'.symm.trans hC0)
  obtain ⟨⟨s3, b1⟩, hI1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨rootB, hRootEnc, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s4, hs4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s5, hC1, hEnc⟩ := bind_ok_inv hEnc
  have hs4Eq : s4 = Array.to_slice rootB := (Result.ok_injective hs4).symm
  rw [hs4Eq] at hC1
  obtain ⟨s3', b1', s5', hI1', hC1', hGet1⟩ :=
    oh_array_splice_range_spec (b0 s2) rootB 8#usize 48#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hI1'.symm.trans hI1)
  cases Result.ok_injective (hC1'.symm.trans hC1)
  set out2 := b1 s5
  have hEncLoop := aeneas_loop_spec
    (fun (st : Array U8 848#usize × Usize) =>
      aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body t.frontier st.1 st.2)
    (fun rem st => rem + st.2.val = 20 ∧ st.2.val ≤ 20 ∧
      (∀ k < 48, st.1.val[k]? = out2.val[k]?) ∧
      (∀ l < st.2.val, ∀ d, t.frontier.val[l]? = some d →
        ∃ db : Array U8 40#usize,
          aspis_statement.poseidon24.encode_digest24_canonical d = .ok db ∧
          ∀ r < 40, st.1.val[48 + 40 * l + r]? = db.val[r]?))
    (fun out =>
      (∀ k < 48, out.val[k]? = out2.val[k]?) ∧
      (∀ l < 20, ∀ d, t.frontier.val[l]? = some d →
        ∃ db : Array U8 40#usize,
          aspis_statement.poseidon24.encode_digest24_canonical d = .ok db ∧
          ∀ r < 40, out.val[48 + 40 * l + r]? = db.val[r]?))
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hLow, hFr⟩ := hP
      have hl : st.2.val < 20 := by omega
      unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body
      have hLt : st.2 < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
        show st.2.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val
        unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; exact hl
      rw [ite_eq_left hLt]
      have hFrLen : t.frontier.val.length = 20 := t.frontier.property
      obtain ⟨d, hd⟩ : ∃ d, t.frontier.val[st.2.val]? = some d :=
        ⟨t.frontier.val[st.2.val]'(by omega), List.getElem?_eq_getElem _⟩
      -- encode_digest24_canonical always returns .ok db
      have hEncD : ∃ db : Array U8 40#usize, aspis_statement.poseidon24.encode_digest24_canonical d = .ok db := by
        have hDigElems : aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
          unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS; rfl
        have hLoop := aeneas_loop_spec
          (fun (x : Array U8 40#usize × Usize) =>
            aspis_statement.poseidon24.encode_digest24_canonical_loop.body d x.1 x.2)
          (fun r x => r + x.2.val = 10 ∧ x.2.val ≤ 10)
          (fun _ => True)
          (fun r x hX => by
            have hx : x.2.val < 10 := by omega
            unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
            have hL : x.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
              show x.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
            rw [ite_eq_left hL]
            have hdL : d.val.length = 10 := d.property
            obtain ⟨m, hm⟩ : ∃ m, d.val[x.2.val]? = some m :=
              ⟨d.val[x.2.val]'(by omega), List.getElem?_eq_getElem _⟩
            rw [oh_array_index_usize_eq d x.2 m hm, bind_ok]
            set b := core.num.U32.to_le_bytes m
            have hbL : b.val.length = 4 := b.property
            obtain ⟨b0, hb0⟩ : ∃ u, b.val[0]? = some u := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
            obtain ⟨b1, hb1⟩ : ∃ u, b.val[1]? = some u := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
            obtain ⟨b2, hb2⟩ : ∃ u, b.val[2]? = some u := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
            obtain ⟨b3, hb3⟩ : ∃ u, b.val[3]? = some u := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
            have h0v : (Usize.wrapping_mul 4#usize x.2).val = 4 * x.2.val :=
              oh_usize_wmul 4#usize x.2 (by change 4 * x.2.val < 2 ^ 32; omega)
            have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize x.2) 1#usize).val = 4 * x.2.val + 1 := by
              rw [oh_usize_wadd _ 1#usize (by rw [h0v]; change _ + 1 < 2 ^ 32; omega), h0v]; rfl
            have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize x.2) 2#usize).val = 4 * x.2.val + 2 := by
              rw [oh_usize_wadd _ 2#usize (by rw [h0v]; change _ + 2 < 2 ^ 32; omega), h0v]; rfl
            have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize x.2) 3#usize).val = 4 * x.2.val + 3 := by
              rw [oh_usize_wadd _ 3#usize (by rw [h0v]; change _ + 3 < 2 ^ 32; omega), h0v]; rfl
            obtain ⟨o1, ho1, _⟩ := oh_array_update_spec x.1 _ b0 (by rw [h0v]; change _ < 40; omega)
            obtain ⟨o2, ho2, _⟩ := oh_array_update_spec o1 _ b1 (by rw [h1v]; change _ < 40; omega)
            obtain ⟨o3, ho3, _⟩ := oh_array_update_spec o2 _ b2 (by rw [h2v]; change _ < 40; omega)
            obtain ⟨o4, ho4, _⟩ := oh_array_update_spec o3 _ b3 (by rw [h3v]; change _ < 40; omega)
            have hInc : (Usize.wrapping_add x.2 1#usize).val = x.2.val + 1 :=
              oh_usize_wadd x.2 1#usize (by change x.2.val + 1 < 2 ^ 32; omega)
            refine ⟨(o4, Usize.wrapping_add x.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega⟩
            simp only [lift, bind_ok]
            rw [oh_array_index_usize_eq b 0#usize b0 hb0, bind_ok, ho1, bind_ok,
                oh_array_index_usize_eq b 1#usize b1 hb1, bind_ok, ho2, bind_ok,
                oh_array_index_usize_eq b 2#usize b2 hb2, bind_ok, ho3, bind_ok,
                oh_array_index_usize_eq b 3#usize b3 hb3, bind_ok, ho4, bind_ok])
          (fun x h0 => by
            unfold aspis_statement.poseidon24.encode_digest24_canonical_loop.body
            have hN : ¬ (x.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
              show ¬ (x.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
            rw [ite_eq_right hN]; exact ⟨x.1, rfl, trivial⟩)
          10 (Array.repeat 40#usize 0#u8, 0#usize) ⟨by simp, by decide⟩
        obtain ⟨db, hDb, _⟩ := hLoop
        exact ⟨db, hDb⟩
      obtain ⟨db, hDb⟩ := hEncD
      set stOff := Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize st.2)
      set enOff := Usize.wrapping_add stOff 40#usize
      have hMulV : (Usize.wrapping_mul 40#usize st.2).val = 40 * st.2.val :=
        oh_usize_wmul 40#usize st.2 (by change 40 * st.2.val < 2 ^ 32; omega)
      have hStV : stOff.val = 48 + 40 * st.2.val := by
        rw [oh_usize_wadd 48#usize _ (by rw [hMulV]; change 48 + _ < 2 ^ 32; omega), hMulV]; rfl
      have hEnV : enOff.val = 48 + 40 * st.2.val + 40 := by
        rw [oh_usize_wadd stOff 40#usize (by rw [hStV]; change _ + 40 < 2 ^ 32; omega), hStV]; rfl
      obtain ⟨sL, bL, sL2, hIdxL, hCpL, hGetL⟩ :=
        oh_array_splice_range_spec st.1 db stOff enOff
          (by omega) (by change enOff.val ≤ 848; omega) (by change enOff.val - stOff.val = 40; omega)
      have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
        oh_usize_wadd st.2 1#usize (by change st.2.val + 1 < 2 ^ 32; omega)
      refine ⟨(bL sL2, Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
      · simp only [lift, bind_ok]
        rw [show (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize st.2)) = stOff from rfl,
            show (Usize.wrapping_add stOff 40#usize) = enOff from rfl,
            hIdxL, bind_ok]
        simp only [oh_array_index_usize_eq t.frontier st.2 d hd, hDb, bind_ok]
        change (do
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 sL db.to_slice
          ok (ControlFlow.cont (bL s3, Usize.wrapping_add st.2 1#usize))) = _
        rw [hCpL, bind_tc_ok]
      · intro k hk; rw [hGetL, ite_eq_right (by omega)]; exact hLow k hk
      · intro l hl' d' hd'
        by_cases hleq : l = st.2.val
        · subst hleq
          cases Option.some.inj (hd'.symm.trans hd)
          refine ⟨db, hDb, fun r hr => ?_⟩
          rw [hGetL, ite_eq_left (by omega)]
          have hSub : 48 + 40 * st.2.val + r - stOff.val = r := by omega
          rw [hSub]
        · dsimp only at hl'
          obtain ⟨db', hDb', hSp'⟩ := hFr l (by omega) d' hd'
          refine ⟨db', hDb', fun r hr => ?_⟩
          rw [hGetL, ite_eq_right (by omega)]
          exact hSp' r hr)
    (fun st h0 => by
      have hl : st.2.val = 20 := by omega
      unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body
      have hNot : ¬ (st.2 < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
        show ¬ (st.2.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val)
        unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; change ¬ (st.2.val < 20); omega
      rw [ite_eq_right hNot]
      exact ⟨st.1, rfl, h0.2.2.1, by simpa [hl] using h0.2.2.2⟩)
    20 (out2, 0#usize) ⟨by change 20 + 0 = 20; omega, by change 0 ≤ 20; omega, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨bsOut, hEncLoopEq, hBsLow, hBsFr⟩ := hEncLoop
  have hEncDef : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop t.frontier out2 0#usize = .ok bsOut :=
    hEncLoopEq
  cases Result.ok_injective (hEnc.symm.trans hEncDef)
  -- Now unfold IncrementalMerkleTree24.decode sl
  unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode at hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨sIdx, hsIdx, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rIdx, hrIdx, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rIdx1, hrIdx1, hDec⟩ := bind_ok_inv hDec
  stepTry hDec idxArr hIdxArr
  obtain ⟨nextIdx, hNextIdx, hDec⟩ := bind_ok_inv hDec
  obtain ⟨sRoot, hsRoot, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rRoot, hrRoot, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rRoot1, hrRoot1, hDec⟩ := bind_ok_inv hDec
  stepTry hDec rootArr hRootArr
  obtain ⟨rDig, hrDig, hDec⟩ := bind_ok_inv hDec
  stepTry hDec decRoot hDecRoot
  obtain ⟨rFr, hrFr, hDec⟩ := bind_ok_inv hDec
  stepTry hDec decFr hDecFr
  obtain ⟨rVal, _, hDec⟩ := bind_ok_inv hDec
  stepTry hDec _v _hv
  have htEq := core.result.Result.Ok.inj (Result.ok_injective hDec)
  -- 1. next_leaf_index
  have hIdxArrEq : idxArr = core.num.U64.to_le_bytes t.next_leaf_index := by
    have hMap := map_err_ok_of_try (hIdxArr ▸ hrIdx1)
    rw [hMap] at hrIdx
    have hsIdxVal : sIdx.val = sl.val.slice 0 8 := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsIdx
      split at hsIdx
      · rw [← Result.ok_injective hsIdx, Slice.from_val]; rfl
      · exact False.elim (fail_eq_ok_false hsIdx)
    unfold core.array.TryFromArrayCopySlice.try_from at hrIdx
    split at hrIdx
    · have hEq := core.result.Result.Ok.inj (Result.ok_injective hrIdx)
      apply array_ext_of_val_eq; apply List.ext_getElem?; intro k
      by_cases hk : k < 8
      · rw [← hEq]; simp only [Array.from_val, hsIdxVal, List.slice]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.zero_add,
            hSl, hBsLow k (by omega), hGet1 k, ite_eq_right (by change ¬ (8 ≤ k ∧ k < 48); omega),
            hGet0 k, ite_eq_left (by change 0 ≤ k ∧ k < 8; omega)]
        rfl
      · have hL1 : idxArr.val.length = 8 := idxArr.property
        have hL2 : (core.num.U64.to_le_bytes t.next_leaf_index).val.length = 8 :=
          (core.num.U64.to_le_bytes t.next_leaf_index).property
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact False.elim (ok_err_ne_ok hrIdx)
  have hNextIdxEq : nextIdx = t.next_leaf_index := by
    have hEq := (Result.ok_injective hNextIdx).symm
    rw [hEq, hIdxArrEq]; exact u64_from_to_le_bytes_local t.next_leaf_index
  -- 2. root
  have hRootArrEq : rootArr = rootB := by
    have hMap := map_err_ok_of_try (hRootArr ▸ hrRoot1)
    rw [hMap] at hrRoot
    have hsRootVal : sRoot.val = sl.val.slice 8 48 := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsRoot
      split at hsRoot
      · rw [← Result.ok_injective hsRoot, Slice.from_val]; rfl
      · exact False.elim (fail_eq_ok_false hsRoot)
    unfold core.array.TryFromSharedArraySlice.try_from at hrRoot
    split at hrRoot
    · have hEq := core.result.Result.Ok.inj (Result.ok_injective hrRoot)
      apply array_ext_of_val_eq; apply List.ext_getElem?; intro k
      by_cases hk : k < 40
      · rw [← hEq]; simp only [Array.from_val, hsRootVal, List.slice]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            hSl, hBsLow (8 + k) (by omega), hGet1 (8 + k),
            ite_eq_left (by change 8 ≤ 8 + k ∧ 8 + k < 48; omega)]
        change rootB.val[8 + k - 8]? = rootB.val[k]?
        rw [Nat.add_sub_cancel_left]
      · have hL1 : rootArr.val.length = 40 := rootArr.property
        have hL2 : rootB.val.length = 40 := rootB.property
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact False.elim (ok_err_ne_ok hrRoot)
  have hDecRootEq : decRoot = t.root :=
    decode_encode_digest24_canonical_eq hRootEnc (hRootArrEq ▸ hDecRoot ▸ hrDig)
  -- 3. frontier via decode_frontier_loop
  have hDecFrEq : decFr = t.frontier := by
    rw [hDecFr] at hrFr
    unfold aspis_statement.pool_v1.f5w24_types.decode_frontier at hrFr
    obtain ⟨⟨frOut, lOut⟩, hFrLoop, hFrIf⟩ := bind_ok_inv hrFr
    obtain ⟨hNotNe, hFrOk⟩ := if_bool_direct_err_inv hFrIf
    have hFrOutEq : frOut = decFr := core.result.Result.Ok.inj (Result.ok_injective hFrOk)
    have hlOut20 : lOut.val = 20 := by
      have hEq := bne_eq_false_iff_eq.mp hNotNe
      have hv := congrArg UScalar.val hEq
      simpa [aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24] using hv
    -- Show by induction that decode_frontier_loop either stops early (< 20) or equals t.frontier at 20
    have hStepEq : ∀ l : Usize, l.val < 20 →
        ∀ (fr : Array (Array aspis_core.field.M31 10#usize) 20#usize),
        (∀ j < l.val, fr.val[j]? = t.frontier.val[j]?) →
        (∃ fr', aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body sl fr l =
          .ok (.cont (fr', Usize.wrapping_add l 1#usize)) ∧
          ∀ j < l.val + 1, fr'.val[j]? = t.frontier.val[j]?) ∨
        aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body sl fr l = .ok (.done (fr, l)) := by
      intro l hl fr hFrInv
      unfold aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body
      have hLt : l < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
        show l.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val
        unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; exact hl
      rw [ite_eq_left hLt]
      have hFrLen : t.frontier.val.length = 20 := t.frontier.property
      obtain ⟨d, hd⟩ : ∃ d, t.frontier.val[l.val]? = some d :=
        ⟨t.frontier.val[l.val]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨db, hDbEnc, hDbBytes⟩ := hBsFr l.val hl d hd
      have hMulV : (Usize.wrapping_mul 40#usize l).val = 40 * l.val :=
        oh_usize_wmul 40#usize l (by change 40 * l.val < 2 ^ 32; omega)
      set stOff := Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)
      set enOff := Usize.wrapping_add stOff 40#usize
      have hStV : stOff.val = 48 + 40 * l.val := by
        rw [oh_usize_wadd 48#usize _ (by rw [hMulV]; change 48 + _ < 2 ^ 32; omega), hMulV]; rfl
      have hEnV : enOff.val = 48 + 40 * l.val + 40 := by
        rw [oh_usize_wadd stOff 40#usize (by rw [hStV]; change _ + 40 < 2 ^ 32; omega), hStV]; rfl
      have hslLen : sl.val.length = 848 := by rw [hSl]; exact bs.property
      have hIdxSlice : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) sl { start := stOff, «end» := enOff } =
          .ok (Array.to_slice db) := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
        split
        · congr 1; apply slice_ext_of_val_eq_oh
          rw [Slice.from_val, Array.val_to_slice]
          apply List.ext_getElem?; intro r
          by_cases hr : r < 40
          · simp only [List.slice, hSl, hStV]
            rw [List.getElem?_take_of_lt (by omega : r < enOff.val - (48 + 40 * l.val)), List.getElem?_drop]
            exact hDbBytes r hr
          · have hL1 : (sl.val.slice stOff.val enOff.val).length = 40 := by
              simp [List.slice]; omega
            have hL2 : db.val.length = 40 := db.property
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        · exfalso
          rename_i hNot
          apply hNot
          exact ⟨by show stOff.val ≤ enOff.val; omega, by change enOff.val ≤ sl.val.length; omega⟩
      have hCopySlice : core.slice.Slice.copy_from_slice core.marker.CopyU8
          (Array.to_slice (Array.repeat 40#usize 0#u8)) (Array.to_slice db) =
          .ok (Array.to_slice db) := by
        unfold core.slice.Slice.copy_from_slice
        rw [ite_eq_left (by apply UScalar.val_eq_imp; simp [Slice.len, Array.to_slice, db.property])]
      have hBackDb : (Array.repeat 40#usize 0#u8).from_slice (Array.to_slice db) = db := by
        apply array_ext_of_val_eq
        simp [Array.from_slice_val, Array.val_to_slice, db.property]
      have hDecRes : ∃ res, aspis_statement.poseidon24.decode_digest24_canonical db = .ok res := by
        have hDigElems : aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
          unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS; rfl
        by_cases hCanD : ∀ k < 10, ∀ m, d.val[k]? = some m → m.val < P24
        · obtain ⟨db0, hE0, hD0⟩ := digest24_encode_decode_roundtrip_local d hCanD
          cases Result.ok_injective (hE0.symm.trans hDbEnc)
          exact ⟨.Ok d, hD0⟩
        · -- Prove decode_digest24_canonical always terminates with .ok
          have hTerm : ∃ res, aspis_statement.poseidon24.decode_digest24_canonical db = .ok res := by
            have hRun : ∀ rem (st : Array aspis_core.field.M31 10#usize × Usize),
                rem + st.2.val = 10 → st.2.val ≤ 10 →
                ∃ res, loop (fun (x : Array aspis_core.field.M31 10#usize × Usize) =>
                  aspis_statement.poseidon24.decode_digest24_canonical_loop.body db x.1 x.2) st = .ok res := by
              intro rem
              induction rem with
              | zero =>
                intro st hR hL
                rw [loop.eq_1]
                unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
                have hN : ¬ (st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
                  show ¬ (st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
                rw [ite_eq_right hN, bind_ok]; exact ⟨.Ok st.1, rfl⟩
              | succ r ih =>
                intro st hR hL
                have hBody :
                    (aspis_statement.poseidon24.decode_digest24_canonical_loop.body db st.1 st.2 =
                      .ok (.done (.Err ()))) ∨
                    (∃ o', aspis_statement.poseidon24.decode_digest24_canonical_loop.body db st.1 st.2 =
                      .ok (.cont (o', Usize.wrapping_add st.2 1#usize))) := by
                  unfold aspis_statement.poseidon24.decode_digest24_canonical_loop.body
                  have hLt10 : st.2 < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
                    show st.2.val < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
                  rw [ite_eq_left hLt10]
                  have hDbLen : db.val.length = 40 := db.property
                  have h0v : (Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
                    oh_usize_wmul 4#usize st.2 (by change 4 * st.2.val < 2 ^ 32; omega)
                  have h1v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
                    rw [oh_usize_wadd _ 1#usize (by rw [h0v]; change _ + 1 < 2 ^ 32; omega), h0v]; rfl
                  have h2v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
                    rw [oh_usize_wadd _ 2#usize (by rw [h0v]; change _ + 2 < 2 ^ 32; omega), h0v]; rfl
                  have h3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
                    rw [oh_usize_wadd _ 3#usize (by rw [h0v]; change _ + 3 < 2 ^ 32; omega), h0v]; rfl
                  obtain ⟨b0, hb0⟩ : ∃ u, db.val[(Usize.wrapping_mul 4#usize st.2).val]? = some u :=
                    ⟨db.val[(Usize.wrapping_mul 4#usize st.2).val]'(by omega), List.getElem?_eq_getElem _⟩
                  obtain ⟨b1, hb1⟩ : ∃ u, db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val]? = some u :=
                    ⟨db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 1#usize).val]'(by omega), List.getElem?_eq_getElem _⟩
                  obtain ⟨b2, hb2⟩ : ∃ u, db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val]? = some u :=
                    ⟨db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 2#usize).val]'(by omega), List.getElem?_eq_getElem _⟩
                  obtain ⟨b3, hb3⟩ : ∃ u, db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val]? = some u :=
                    ⟨db.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize st.2) 3#usize).val]'(by omega), List.getElem?_eq_getElem _⟩
                  simp only [lift, bind_ok]
                  rw [oh_array_index_usize_eq db _ b0 hb0, bind_ok,
                      oh_array_index_usize_eq db _ b1 hb1, bind_ok,
                      oh_array_index_usize_eq db _ b2 hb2, bind_ok,
                      oh_array_index_usize_eq db _ b3 hb3, bind_ok]
                  set w := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
                  by_cases hGe : w ≥ aspis_core.field.P
                  · rw [ite_eq_left hGe]; exact Or.inl rfl
                  · rw [ite_eq_right hGe]
                    obtain ⟨o', ho', _⟩ := oh_array_update_spec st.1 st.2 w (by change st.2.val < 10; omega)
                    rw [ho', bind_ok]; exact Or.inr ⟨o', rfl⟩
                rw [loop.eq_1]
                rcases hBody with hDone | ⟨o', hCont⟩
                · rw [hDone, bind_ok]; exact ⟨.Err (), rfl⟩
                · rw [hCont, bind_ok]
                  have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
                    oh_usize_wadd st.2 1#usize (by change st.2.val + 1 < 2 ^ 32; omega)
                  exact ih (o', Usize.wrapping_add st.2 1#usize) (by dsimp only; omega) (by dsimp only; omega)
            exact hRun 10 (Array.repeat 10#usize aspis_core.field.M31.ZERO, 0#usize) (by decide) (by decide)
          exact hTerm
      obtain ⟨res, hRes⟩ := hDecRes
      simp only [lift, bind_ok]
      rw [show (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) = stOff from rfl,
          show (Usize.wrapping_add stOff 40#usize) = enOff from rfl,
          hIdxSlice]
      unfold Array.to_slice_mut
      cases res with
      | Err _ =>
        right
        change (Aeneas.Std.bind (ok db.to_slice) fun s2 =>
          Aeneas.Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat 40#usize 0#u8).to_slice s2) fun s3 =>
          Aeneas.Std.bind (aspis_statement.poseidon24.decode_digest24_canonical ((Array.repeat 40#usize 0#u8).from_slice s3)) fun r =>
          match r with
          | .Ok d0 => Aeneas.Std.bind (fr.update l d0) fun a => ok (ControlFlow.cont (a, Usize.wrapping_add l 1#usize))
          | .Err _ => ok (ControlFlow.done (fr, l))) = ok (ControlFlow.done (fr, l))
        rw [bind_ok, hCopySlice, bind_ok, hBackDb, hRes, bind_ok]
      | Ok d1 =>
        have hd1Eq : d1 = d := decode_encode_digest24_canonical_eq hDbEnc hRes
        obtain ⟨fr', hFr', hGetFr'⟩ := oh_array_update_spec fr l d (by change l.val < 20; omega)
        left
        refine ⟨fr', ?_, ?_⟩
        · change (Aeneas.Std.bind (ok db.to_slice) fun s2 =>
            Aeneas.Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat 40#usize 0#u8).to_slice s2) fun s3 =>
            Aeneas.Std.bind (aspis_statement.poseidon24.decode_digest24_canonical ((Array.repeat 40#usize 0#u8).from_slice s3)) fun r =>
            match r with
            | .Ok d0 => Aeneas.Std.bind (fr.update l d0) fun a => ok (ControlFlow.cont (a, Usize.wrapping_add l 1#usize))
            | .Err _ => ok (ControlFlow.done (fr, l))) = ok (ControlFlow.cont (fr', Usize.wrapping_add l 1#usize))
          rw [bind_ok, hCopySlice, bind_ok, hBackDb, hRes, bind_ok, hd1Eq]
          change (Aeneas.Std.bind (fr.update l d) fun a => ok (ControlFlow.cont (a, Usize.wrapping_add l 1#usize))) = _
          rw [hFr', bind_ok]
        · intro j hj
          rw [hGetFr']
          by_cases hjeq : j = l.val
          · subst hjeq; rw [ite_eq_left rfl]; exact hd.symm
          · simp only [hjeq, ↓reduceIte]; exact hFrInv j (by omega)
    -- Induction on remaining steps from 0..20
    have hWalk : ∀ rem (st : Array (Array aspis_core.field.M31 10#usize) 20#usize × Usize),
        rem + st.2.val = 20 → st.2.val ≤ 20 →
        (∀ j < st.2.val, st.1.val[j]? = t.frontier.val[j]?) →
        aspis_statement.pool_v1.f5w24_types.decode_frontier_loop sl st.1 st.2 = .ok (frOut, lOut) →
        ∀ j < 20, frOut.val[j]? = t.frontier.val[j]? := by
      intro rem
      induction rem with
      | zero =>
        intro st hRem hLe hInv hLoop
        unfold aspis_statement.pool_v1.f5w24_types.decode_frontier_loop at hLoop
        rw [loop.eq_1] at hLoop
        dsimp only at hLoop
        unfold aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body at hLoop
        have hN : ¬ (st.2 < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
          show ¬ (st.2.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val)
          unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; change ¬ (st.2.val < 20); omega
        rw [ite_eq_right hN, bind_ok] at hLoop
        have hEq := Prod.mk.inj (Result.ok_injective hLoop)
        rw [← hEq.1]; exact fun j hj => hInv j (by omega)
      | succ r ih =>
        intro st hRem hLe hInv hLoop
        unfold aspis_statement.pool_v1.f5w24_types.decode_frontier_loop at hLoop
        rw [loop.eq_1] at hLoop
        dsimp only at hLoop
        rcases hStepEq st.2 (by omega) st.1 hInv with ⟨fr', hCont, hInv'⟩ | hDone
        · rw [hCont, bind_ok] at hLoop
          have hInc : (Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
            oh_usize_wadd st.2 1#usize (by change st.2.val + 1 < 2 ^ 32; omega)
          exact ih (fr', Usize.wrapping_add st.2 1#usize) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; rw [hInc]; exact hInv') hLoop
        · rw [hDone, bind_ok] at hLoop
          have hEq := Prod.mk.inj (Result.ok_injective hLoop)
          have hL : st.2.val = 20 := by rw [hEq.2]; exact hlOut20
          omega
    have hAll := hWalk 20 (Array.repeat 20#usize (Array.repeat 10#usize aspis_core.field.M31.ZERO), 0#usize)
      (by decide) (by decide) (fun _ h => absurd h (Nat.not_lt_zero _)) hFrLoop
    rw [← hFrOutEq]
    apply array_ext_of_val_eq; apply List.ext_getElem?; intro j
    by_cases hj : j < 20
    · exact hAll j hj
    · have hL1 : frOut.val.length = 20 := frOut.property
      have hL2 : t.frontier.val.length = 20 := t.frontier.property
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [← htEq, hNextIdxEq, hDecRootEq, hDecFrEq]

private theorem array_index_mut_rangeFrom_copy_props {N : Usize} {a : Array U8 N}
    {s s2 src : Slice U8} {back : Slice U8 → Array U8 N} {st : Usize}
    (hIdx : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
      a { start := st } = .ok (s, back))
    (hCopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s2) :
    ∀ k, (back s2).val[k]? = if st.val ≤ k ∧ k < N.val then src.val[k - st.val]? else a.val[k]? := by
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice at hIdx
  dsimp only at hIdx
  obtain ⟨⟨s', backS⟩, hSIdx, hPair⟩ := bind_ok_inv hIdx
  have hPair' := Result.ok_injective hPair
  have hsEq := (Prod.mk.inj hPair').1
  have hBackEq := (Prod.mk.inj hPair').2
  rw [← hsEq] at hCopy
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at hSIdx
  dsimp only at hSIdx
  split at hSIdx
  · rename_i hStLe
    have hP2 := Result.ok_injective hSIdx
    have hsEq2 := (Prod.mk.inj hP2).1
    have hBackEq2 := (Prod.mk.inj hP2).2
    unfold core.slice.Slice.copy_from_slice at hCopy
    split at hCopy
    · rename_i hLenEq
      have hs2Eq : s2 = src := (Result.ok_injective hCopy).symm
      rw [hs2Eq, ← hBackEq, ← hBackEq2]
      dsimp only
      have hALen : (Array.to_slice a).val.length = N.val := by simp [Array.val_to_slice, a.property]
      have hSrcLen : src.val.length = N.val - st.val := by
        have h1 : s'.len.val = src.len.val := congrArg UScalar.val hLenEq
        rw [← hsEq2] at h1
        have hDropLen : ((Array.to_slice a).drop st).len.val = (Array.to_slice a).val.length - st.val := by
          simp [Slice.drop, List.length_drop]
        rw [hDropLen, hALen, Slice.len_val] at h1
        exact h1.symm
      have hStLeN : st.val ≤ N.val := by simpa [hALen] using hStLe
      intro k
      rw [Array.from_slice_val a _ (by simp [Slice.from_val, List.length_setSlice!]),
          Slice.from_val, Array.val_to_slice]
      rw [list_setSlice_getElem?_local a.val src.val st.val k (by rw [a.property]; omega)]
      have hEnd : st.val + src.val.length = N.val := by omega
      rw [hEnd]
    · exact False.elim (fail_eq_ok_false hCopy)
  · exact False.elim (fail_eq_ok_false hSIdx)

/-- Round-trip inversion for `PairForestLaneState24.encode` followed by `PairForestLaneState24.decode`
(requires NO `DigestCanonical` side-condition: canonicality is enforced by `hDec`). -/
theorem decode_encode_lane_state_24_eq
    {ln ln' : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    {bs : Array U8 928#usize} {sl : Slice U8}
    (hEnc : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode ln = .ok bs)
    (hSl : sl.val = bs.val)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln')) :
    ln'.master = ln.master ∧ ln'.lane_id = ln.lane_id ∧ ln'.tree = ln.tree := by
  unfold aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode at hEnc
  obtain ⟨⟨s0, b0⟩, hI0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨_, _, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s2, hC0, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o2, ho2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o3, ho3, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨o4, ho4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨⟨s3, b1⟩, hI1, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s4, hs4, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s5, hC1, hEnc⟩ := bind_ok_inv hEnc
  have hs4Eq : s4 = Array.to_slice ln.master := (Result.ok_injective hs4).symm
  rw [hs4Eq] at hC1
  obtain ⟨s3', b1', s5', hI1', hC1', hGetMaster⟩ :=
    oh_array_splice_range_spec o4 ln.master 40#usize 72#usize (by decide) (by decide) (by decide)
  cases Result.ok_injective (hI1'.symm.trans hI1)
  cases Result.ok_injective (hC1'.symm.trans hC1)
  obtain ⟨⟨s6, b2⟩, hI2, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨treeBs, hTreeEnc, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s7, hs7, hEnc⟩ := bind_ok_inv hEnc
  obtain ⟨s8, hC2, hEnc⟩ := bind_ok_inv hEnc
  have hs7Eq : s7 = Array.to_slice treeBs := (Result.ok_injective hs7).symm
  rw [hs7Eq] at hC2
  have hBsEq : b2 s8 = bs := Result.ok_injective hEnc
  have hGetTree := array_index_mut_rangeFrom_copy_props hI2 hC2
  have hHdr80 : aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES.val = 80 := by
    unfold aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES; rfl
  have hByte9 : sl.val[9]? = some ln.lane_id := by
    rw [hSl, ← hBsEq, hGetTree 9, ite_eq_right (by rw [hHdr80]; omega),
        hGetMaster 9, ite_eq_right (by change ¬ (40 ≤ 9 ∧ 9 < 72); omega)]
    have hU4 : o4.val[9]? = o3.val[9]? := by
      unfold Array.update at ho4; split at ho4
      · exact False.elim (fail_eq_ok_false ho4)
      · rw [← Result.ok_injective ho4, Array.from_val, List.getElem?_set_ne (by decide)]
    have hU3 : o3.val[9]? = some ln.lane_id := by
      unfold Array.update at ho3; split at ho3
      · exact False.elim (fail_eq_ok_false ho3)
      · rw [← Result.ok_injective ho3, Array.from_val]
        change (o2.val.set 9 ln.lane_id)[9]? = some ln.lane_id
        rw [List.getElem?_set_self (by have hp := o2.property; change o2.val.length = 928 at hp; omega)]
    exact hU4.trans hU3
  have hMasterBytes : ∀ k < 32, sl.val[40 + k]? = ln.master.val[k]? := by
    intro k hk
    rw [hSl, ← hBsEq, hGetTree (40 + k), ite_eq_right (by rw [hHdr80]; omega),
        hGetMaster (40 + k), ite_eq_left (by change 40 ≤ 40 + k ∧ 40 + k < 72; omega)]
    change ln.master.val[40 + k - 40]? = ln.master.val[k]?
    rw [Nat.add_sub_cancel_left]
  -- Unfold PairForestLaneState24.decode sl
  unfold aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨laneId', hLaneId', hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_prop_direct_err_inv hDec
  obtain ⟨sM, hsM, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rM, hrM, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rM1, hrM1, hDec⟩ := bind_ok_inv hDec
  stepTry hDec m' hm'
  obtain ⟨_, _, hDec⟩ := bind_ok_inv hDec
  obtain ⟨_, hDec⟩ := if_bool_direct_err_inv hDec
  obtain ⟨sT, hsT, hDec⟩ := bind_ok_inv hDec
  obtain ⟨rT, hrT, hDec⟩ := bind_ok_inv hDec
  stepTry hDec tr' htr'
  have hLnEq := core.result.Result.Ok.inj (Result.ok_injective hDec)
  have hLaneEq : laneId' = ln.lane_id := by
    unfold Slice.index_usize at hLaneId'
    have hSome : sl[9#usize]? = some ln.lane_id := hByte9
    rw [hSome] at hLaneId'
    exact (Result.ok_injective hLaneId').symm
  have hMasterEq : m' = ln.master := by
    have hMap := map_err_ok_of_try (hm' ▸ hrM1)
    rw [hMap] at hrM
    have hsMVal : sM.val = sl.val.slice 40 72 := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsM
      split at hsM
      · rw [← Result.ok_injective hsM, Slice.from_val]; rfl
      · exact False.elim (fail_eq_ok_false hsM)
    unfold core.array.TryFromArrayCopySlice.try_from at hrM
    split at hrM
    · have hEq := core.result.Result.Ok.inj (Result.ok_injective hrM)
      apply array_ext_of_val_eq; apply List.ext_getElem?; intro k
      by_cases hk : k < 32
      · rw [← hEq]; simp only [Array.from_val, hsMVal, List.slice]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        exact hMasterBytes k hk
      · have hL1 : m'.val.length = 32 := m'.property
        have hL2 : ln.master.val.length = 32 := ln.master.property
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact False.elim (ok_err_ne_ok hrM)
  have hsTVal : sT.val = treeBs.val := by
    have hSlLen : sl.val.length = 928 := by rw [hSl]; exact bs.property
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hsT
    split at hsT
    · have hStDrop : sT = sl.drop aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES :=
        (Result.ok_injective hsT).symm
      rw [hStDrop]
      apply List.ext_getElem?; intro k
      by_cases hk : k < 848
      · simp only [Slice.drop, Slice.from_val, List.getElem?_drop, hHdr80, hSl, ← hBsEq]
        rw [hGetTree (80 + k), hHdr80, ite_eq_left (by change 80 ≤ 80 + k ∧ 80 + k < 928; omega), Array.val_to_slice]
        rw [Nat.add_sub_cancel_left]
      · have hL1 : (sl.drop aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES).val.length = 848 := by
          simp [Slice.drop, Slice.from_val, hSlLen, hHdr80]
        have hL2 : treeBs.val.length = 848 := treeBs.property
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact False.elim (fail_eq_ok_false hsT)
  have hTreeEq : tr' = ln.tree := decode_encode_tree_24_eq hTreeEnc hsTVal (htr' ▸ hrT)
  rw [← hLnEq]
  exact ⟨hMasterEq, hLaneEq, hTreeEq⟩

/-- `IncrementalMerkleTree24.empty` satisfies `TreeFrontierInv24 []` (via `EmptyRoots24`). -/
theorem incrementalMerkleTree24_empty_inv
    {t : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (h : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty = .ok t) :
    TreeFrontierInv24 [] t := by
  unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty at h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨a1, ha1, h⟩ := bind_ok_inv h
  have htEq := Result.ok_injective h
  rw [← htEq]
  have hEmptyRootsLen : aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 :=
    aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
  have haEq : a = aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[20]'(by omega) := by
    unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 at ha
    have hAt20 := oh_array_index_usize_eq aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 20#usize
      (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[20]'(by omega))
      (List.getElem?_eq_getElem (by rw [hEmptyRootsLen]; decide))
    exact Result.ok_injective (ha.symm.trans hAt20)
  have hFnSpec := core.array.from_fn.spec_stateless 20#usize
    aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110
    ()
    (post := fun j r => r.2 = () ∧ ∀ hj : j < 21,
      r.1 = aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]'(by omega))
    (fun i hi => by
      have hi20 : i.val < 20 := hi
      change (aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110.call_mut () i) ⦃ _ ⦄
      unfold aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110.call_mut
      have hIdx : Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 i =
          .ok (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[i.val]'(by omega)) :=
        oh_array_index_usize_eq _ i _ (List.getElem?_eq_getElem (by omega))
      rw [hIdx, bind_ok]
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨rfl, fun _ => rfl⟩)
    (fun _ _ hp => hp.1)
  have ha1Spec : ∀ j (hj : j < a1.val.length),
      a1.val[j] = aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]'(by
        have hL : a1.val.length = 20 := a1.property; omega) := by
    rw [ha1, Aeneas.Std.WP.spec_ok] at hFnSpec
    intro j hj
    have hL : a1.val.length = 20 := a1.property
    exact (hFnSpec j hj).2 (by omega)
  refine ⟨rfl, by decide, ?_, ?_⟩
  · dsimp only
    rw [haEq]
    have hSub : subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 [] =
        emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 20 :=
      V2.Funds11.Poseidon24Ref.subtreeAt_empty_of_le modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 [] (by simp)
    rw [hSub]
    exact (V2.Funds11.EmptyRoots24.pair_empty_roots_24_eq_emptyNode ⟨20, by decide⟩).2
  · intro j hj
    simp only [List.length_nil, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
    unfold treeFrontier24
    simp only [hj, ↓reduceDIte]
    have ha1L : a1.val.length = 20 := a1.property
    have hElemEq : a1.val[j]'(by omega) =
        aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]'(by omega) := ha1Spec j (by omega)
    rw [hElemEq]
    exact (V2.Funds11.EmptyRoots24.pair_empty_roots_24_eq_emptyNode ⟨j, by omega⟩).2

private theorem page_bytes_are_zero_byte0 {s : Slice U8}
    (h : history.page_bytes_are_zero s = .ok true) (hPos : 0 < s.val.length) :
    s.val[0]? = some 0#u8 := by
  unfold history.page_bytes_are_zero at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hbFalse : b = false := by
    unfold core.slice.Slice.is_empty at hb
    have hEq := Result.ok_injective hb
    rw [← hEq]
    exact decide_eq_false (by change s.val.length ≠ 0; omega)
  rw [hbFalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b0, hb0, h⟩ := bind_ok_inv h
  by_cases hz : b0 = 0#u8
  · subst hz
    unfold Slice.index_usize at hb0
    cases h0 : s.val[0]? with
    | none =>
      have hNone : s[0#usize]? = none := h0
      rw [hNone] at hb0; exact False.elim (fail_eq_ok_false hb0)
    | some v =>
      have hSome : s[0#usize]? = some v := h0
      rw [hSome] at hb0; rw [Result.ok_injective hb0]
  · rw [ite_eq_right hz] at h
    exact Bool.noConfusion (Result.ok_injective h)

private theorem plan_fresh_program_pda_extract
    {p sys cb rb cl sCur ai exp len res}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountMatchesState24 cb cl sCur ai)
    (hPlan : processor.plan_fresh_program_pda ai p exp len = .ok (.Ok res)) :
    ai.key = exp ∧
    ((sCur ai.key).copied_owner = p →
      (sCur ai.key).copied_data.val.length = len.val ∧
      (0 < len.val → (sCur ai.key).copied_data.val[0]? = some 0#u8)) := by
  unfold processor.plan_fresh_program_pda at hPlan
  obtain ⟨bNe, hbNe, hPlan⟩ := bind_ok_inv hPlan
  obtain ⟨hbNeFalse, hPlan⟩ := if_bool_err_inv hPlan
  rw [hbNeFalse] at hbNe
  have hKeyEq : ai.key = exp := by
    unfold core.cmp.PartialEq.ne.trait_default at hbNe
    obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv hbNe
    have hEqT : eqB = true := by
      have := Result.ok_injective hNot; cases eqB <;> simp at this ⊢
    obtain ⟨r, hr, hIff⟩ := sdk.pubkeyEq ai.key exp
    cases Result.ok_injective (hr.symm.trans hEqB)
    exact hIff.mp hEqT
  obtain ⟨_, hPlan⟩ := if_bool_err_inv hPlan
  obtain ⟨_, hPlan⟩ := if_bool_err_inv hPlan
  obtain ⟨_, hPlan⟩ := if_bool_ok_inv hPlan
  obtain ⟨bOwn, hbOwn, hPlan⟩ := bind_ok_inv hPlan
  refine ⟨hKeyEq, fun hOwnCur => ?_⟩
  have hOwnAI : ai.owner = p := hMatch.1.trans hOwnCur
  have hbOwnTrue : bOwn = true := by
    obtain ⟨r, hr, hIff⟩ := sdk.pubkeyEq ai.owner p
    cases Result.ok_injective (hr.symm.trans hbOwn)
    exact hIff.mpr hOwnAI
  rw [hbOwnTrue] at hPlan; simp only [↓reduceIte] at hPlan
  obtain ⟨⟨rBor, backBor⟩, hBor, hPlan⟩ := bind_ok_inv hPlan
  cases rBor with
  | Err _ => exact False.elim (ok_err_ne_ok hPlan)
  | Ok ref =>
    obtain ⟨sl, hDer, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨hLenFalse, hPlan⟩ := if_bool_err_inv hPlan
    obtain ⟨bZero, hbZero, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨hbZeroTrue, _⟩ := if_bool_ok_inv hPlan
    rw [hbZeroTrue] at hbZero
    have hSlVal : sl.val = (sCur ai.key).copied_data.val := by
      have hRefEq : rb ref = cb ai.data := sdk.borrowCarried.1 ai ref backBor hBor
      have hSlEq : sl = cb ai.data := (sdk.borrowCarried.2.1 ref sl hDer).trans hRefEq
      rw [hSlEq]; exact hMatch.2.2
    have hLenEq : (sCur ai.key).copied_data.val.length = len.val := by
      have hEq := congrArg UScalar.val (bne_eq_false_iff_eq.mp hLenFalse)
      simpa [Slice.len, hSlVal] using hEq
    refine ⟨hLenEq, fun hPos => ?_⟩
    rw [← hSlVal]
    exact page_bytes_are_zero_byte0 hbZero (by rw [hSlVal, hLenEq]; exact hPos)

private theorem require_unique_accounts_pairwise_ne_of_lt12
    {p sys cb rb cl a}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hUniq : processor.require_unique_accounts a = .ok (.Ok ())) :
    ∀ (i j : Usize) (ai aj : AI),
      i.val < 12 → j.val < 12 →
      i.val < a.val.length → j.val < a.val.length →
      i.val ≠ j.val →
      Slice.index_usize a i = .ok ai →
      Slice.index_usize a j = .ok aj →
      ai.key ≠ aj.key := by
  unfold processor.require_unique_accounts at hUniq
  obtain ⟨hNotGt, hUniq⟩ := if_prop_direct_err_inv hUniq
  have hCntLe20 : a.val.length ≤ 20 := by
    have hMax : processor.UNIQUE_ACCOUNTS_MAX.val = 20 := by
      unfold processor.UNIQUE_ACCOUNTS_MAX; rfl
    have : ¬ (processor.UNIQUE_ACCOUNTS_MAX.val < a.len.val) := hNotGt
    simpa [Slice.len, hMax] using this
  obtain ⟨p0, hp0, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p1, hp1, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p2, hp2, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p3, hp3, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p4, hp4, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p5, hp5, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p6, hp6, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p7, hp7, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p8, hp8, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p9, hp9, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p10, hp10, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p11, hp11, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p12, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p13, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p14, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p15, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p16, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p17, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p18, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨p19, _, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨bRep, hbRep, hUniq⟩ := bind_ok_inv hUniq
  obtain ⟨hbRepFalse, _⟩ := if_bool_direct_err_inv hUniq
  rw [hbRepFalse] at hbRep
  set ks : Array PK 20#usize :=
    Array.make 20#usize [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19]
  have hAt : ∀ (idx : Usize) (pkv : PK), idx.val < a.val.length →
      processor.account_key_or_zero a idx = .ok pkv →
      ∀ ai, Slice.index_usize a idx = .ok ai → pkv = ai.key := by
    intro idx pkv hLt hAcc ai hIdx
    unfold processor.account_key_or_zero at hAcc
    have hLtA : idx < Slice.len a := by
      show idx.val < a.val.length; exact hLt
    rw [ite_eq_left hLtA, hIdx, bind_ok] at hAcc
    exact (Result.ok_injective hAcc).symm
  -- If any two keys in 0..count are equal, keys_repeat returns true, contradicting hbRep
  have hNoEq : ∀ (i j : Nat), i < j → j < a.val.length →
      ∀ ki kj, ks.val[i]? = some ki → ks.val[j]? = some kj → ki ≠ kj := by
    intro i j hij hjLt ki kj hki hkj hEq
    subst hEq
    -- Show keys_repeat_loop starting at (false, l, r) with l ≤ i ∧ (l = i → r ≤ j) returns true
    have hWalk : ∀ rem (rep : Bool) (l r : Usize),
        l.val ≤ a.val.length → r.val ≤ a.val.length + 1 →
        (rep = false → l.val ≤ i ∧ (l.val = i → r.val ≤ j)) →
        (a.val.length - l.val) * (a.val.length + 2) + (a.val.length + 1 - r.val) ≤ rem →
        processor.keys_repeat_loop ks (Slice.len a) rep l r = .ok true := by
      intro rem
      induction rem with
      | zero =>
        intro rep l r hl hr hInv hMeas
        unfold processor.keys_repeat_loop
        rw [loop.eq_1]
        unfold processor.keys_repeat_loop.body
        cases rep with
        | true => simp [bind_ok]
        | false =>
          have ⟨hli, _⟩ := hInv rfl
          have : a.val.length - l.val ≥ 1 := by omega
          have : (a.val.length - l.val) * (a.val.length + 2) ≥ a.val.length + 2 :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
      | succ m ih =>
        intro rep l r hl hr hInv hMeas
        unfold processor.keys_repeat_loop
        rw [loop.eq_1]
        dsimp only
        cases rep with
        | true =>
          have hBody : processor.keys_repeat_loop.body ks (Slice.len a) true l r =
              .ok (ControlFlow.done true) := by
            unfold processor.keys_repeat_loop.body; rfl
          rw [hBody, bind_ok]
        | false =>
          have ⟨hli, hrij⟩ := hInv rfl
          have hLtL : l < Slice.len a := by show l.val < a.val.length; omega
          by_cases hLtR : r < Slice.len a
          · have hrVal : r.val < a.val.length := hLtR
            have hKsLen : ks.val.length = 20 := ks.property
            obtain ⟨kl, hkl⟩ : ∃ x, ks.val[l.val]? = some x :=
              ⟨ks.val[l.val]'(by omega), List.getElem?_eq_getElem _⟩
            obtain ⟨kr, hkr⟩ : ∃ x, ks.val[r.val]? = some x :=
              ⟨ks.val[r.val]'(by omega), List.getElem?_eq_getElem _⟩
            obtain ⟨eqB, hEqB, hIff⟩ := sdk.pubkeyEq kl kr
            have hR1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 :=
              oh_usize_wadd r 1#usize (by change r.val + 1 < 2 ^ 32; omega)
            have hBody : processor.keys_repeat_loop.body ks (Slice.len a) false l r =
                .ok (ControlFlow.cont (eqB, l, Usize.wrapping_add r 1#usize)) := by
              unfold processor.keys_repeat_loop.body
              simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hLtL, ite_eq_left hLtR]
              rw [oh_array_index_usize_eq ks l kl hkl, bind_ok,
                  oh_array_index_usize_eq ks r kr hkr, bind_ok, hEqB, bind_ok]
              simp only [lift, bind_ok]
            rw [hBody, bind_ok]
            by_cases hHit : l.val = i ∧ r.val = j
            · have hEqKl : kl = ki := Option.some.inj (hkl.symm.trans (hHit.1 ▸ hki))
              have hEqKr : kr = ki := Option.some.inj (hkr.symm.trans (hHit.2 ▸ hkj))
              have hT : eqB = true := hIff.mpr (hEqKl.trans hEqKr.symm)
              rw [hT]
              exact ih true l (Usize.wrapping_add r 1#usize) hl (by omega)
                (fun h => Bool.noConfusion h) (by omega)
            · exact ih eqB l (Usize.wrapping_add r 1#usize) hl (by omega)
                (fun _ => ⟨hli, fun hEqI => by
                  have := hrij hEqI
                  have hNeJ : r.val ≠ j := fun hEqJ => hHit ⟨hEqI, hEqJ⟩
                  omega⟩) (by omega)
          · have hrGe : a.val.length ≤ r.val := Nat.le_of_not_lt hLtR
            have hLNeI : l.val ≠ i := by
              intro hEqI; have := hrij hEqI; omega
            have hL1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 :=
              oh_usize_wadd l 1#usize (by change l.val + 1 < 2 ^ 32; omega)
            have hR1 : (Usize.wrapping_add (Usize.wrapping_add l 1#usize) 1#usize).val = l.val + 2 := by
              rw [oh_usize_wadd _ 1#usize (by rw [hL1]; change _ + 1 < 2 ^ 32; omega), hL1]; rfl
            have hBody : processor.keys_repeat_loop.body ks (Slice.len a) false l r =
                .ok (ControlFlow.cont (false, Usize.wrapping_add l 1#usize,
                  Usize.wrapping_add (Usize.wrapping_add l 1#usize) 1#usize)) := by
              unfold processor.keys_repeat_loop.body
              simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hLtL, ite_eq_right hLtR, lift, bind_ok]
            rw [hBody, bind_ok]
            have hMeas' : (a.val.length - (l.val + 1)) * (a.val.length + 2) +
                (a.val.length + 1 - (l.val + 2)) ≤ m := by
              have h1 : a.val.length - l.val = (a.val.length - (l.val + 1)) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul] at hMeas
              omega
            exact ih false (Usize.wrapping_add l 1#usize)
              (Usize.wrapping_add (Usize.wrapping_add l 1#usize) 1#usize)
              (by omega) (by omega)
              (fun _ => ⟨by omega, fun hEqI => by rw [hL1] at hEqI; rw [hR1]; omega⟩)
              (by rw [hL1, hR1]; exact hMeas')
    have hTrue := hWalk ((a.val.length) * (a.val.length + 2) + (a.val.length + 1)) false 0#usize 1#usize
      (by simp) (by change 1 ≤ a.val.length + 1; omega)
      (fun _ => ⟨by simp, fun h => by change 1 ≤ j; omega⟩) (by simp)
    exact Bool.noConfusion (Result.ok_injective (hTrue.symm.trans hbRep))
  intro i j ai aj hi12 hj12 hiA hjA hne hIdxI hIdxJ
  have hKsKey : ∀ (idx : Usize) (ax : AI), idx.val < 12 → idx.val < a.val.length →
      Slice.index_usize a idx = .ok ax → ks.val[idx.val]? = some ax.key := by
    intro idx ax h12 hLtA hIdx
    have hv : idx.val < 12 := h12
    interval_cases hIdxVal : idx.val
    · have : idx = 0#usize := UScalar.val_eq_imp idx 0#usize hIdxVal; subst this
      simp [ks, hAt 0#usize p0 hLtA hp0 ax hIdx]
    · have : idx = 1#usize := UScalar.val_eq_imp idx 1#usize hIdxVal; subst this
      simp [ks, hAt 1#usize p1 hLtA hp1 ax hIdx]
    · have : idx = 2#usize := UScalar.val_eq_imp idx 2#usize hIdxVal; subst this
      simp [ks, hAt 2#usize p2 hLtA hp2 ax hIdx]
    · have : idx = 3#usize := UScalar.val_eq_imp idx 3#usize hIdxVal; subst this
      simp [ks, hAt 3#usize p3 hLtA hp3 ax hIdx]
    · have : idx = 4#usize := UScalar.val_eq_imp idx 4#usize hIdxVal; subst this
      simp [ks, hAt 4#usize p4 hLtA hp4 ax hIdx]
    · have : idx = 5#usize := UScalar.val_eq_imp idx 5#usize hIdxVal; subst this
      simp [ks, hAt 5#usize p5 hLtA hp5 ax hIdx]
    · have : idx = 6#usize := UScalar.val_eq_imp idx 6#usize hIdxVal; subst this
      simp [ks, hAt 6#usize p6 hLtA hp6 ax hIdx]
    · have : idx = 7#usize := UScalar.val_eq_imp idx 7#usize hIdxVal; subst this
      simp [ks, hAt 7#usize p7 hLtA hp7 ax hIdx]
    · have : idx = 8#usize := UScalar.val_eq_imp idx 8#usize hIdxVal; subst this
      simp [ks, hAt 8#usize p8 hLtA hp8 ax hIdx]
    · have : idx = 9#usize := UScalar.val_eq_imp idx 9#usize hIdxVal; subst this
      simp [ks, hAt 9#usize p9 hLtA hp9 ax hIdx]
    · have : idx = 10#usize := UScalar.val_eq_imp idx 10#usize hIdxVal; subst this
      simp [ks, hAt 10#usize p10 hLtA hp10 ax hIdx]
    · have : idx = 11#usize := UScalar.val_eq_imp idx 11#usize hIdxVal; subst this
      simp [ks, hAt 11#usize p11 hLtA hp11 ax hIdx]
  by_cases hij : i.val < j.val
  · exact hNoEq i.val j.val hij hjA ai.key aj.key (hKsKey i ai hi12 hiA hIdxI) (hKsKey j aj hj12 hjA hIdxJ)
  · exact (hNoEq j.val i.val (by omega) hiA aj.key ai.key (hKsKey j aj hj12 hjA hIdxJ) (hKsKey i ai hi12 hiA hIdxI)).symm

private theorem require_unique_accounts_pairwise_ne
    {p sys cb rb cl a}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hUniq : processor.require_unique_accounts a = .ok (.Ok ()))
    (hLen9 : 9 ≤ a.val.length) :
    ∀ (i j : Usize) (ai aj : AI),
      i.val < 9 → j.val < 9 → i.val ≠ j.val →
      Slice.index_usize a i = .ok ai →
      Slice.index_usize a j = .ok aj →
      ai.key ≠ aj.key :=
  fun i j ai aj hi9 hj9 hne hIdxI hIdxJ =>
    require_unique_accounts_pairwise_ne_of_lt12 sdk hUniq i j ai aj
      (by omega) (by omega) (by omega) (by omega) hne hIdxI hIdxJ

private theorem load_deposit_inputs_24_lane_and_master
    {p sys cb rb cl sCur a ix inputs dep masterAI laneAI}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hLoad : load_deposit_inputs_24 p a ix = .ok (.Ok inputs))
    (hDecDep : decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok dep))
    (hM0 : Slice.index_usize a 0#usize = .ok masterAI)
    (hL1 : Slice.index_usize a 1#usize = .ok laneAI) :
    (sCur masterAI.key).copied_owner = p ∧
    (sCur masterAI.key).copied_data.val.length = 384 ∧
    (sCur masterAI.key).copied_data.val[0]? = some 65#u8 ∧
    (sCur laneAI.key).copied_owner = p ∧
    (∃ sl : Slice U8, sl.val = (sCur laneAI.key).copied_data.val ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok inputs.lane)) ∧
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterAI.key = .ok inputs.lane.master ∧
    inputs.lane.lane_id = dep.lane_id := by
  unfold load_deposit_inputs_24 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv hLoad
  stepTry hLoad dep0 hDep0
  cases core.result.Result.Ok.inj (Result.ok_injective ((hDep0 ▸ hr).symm.trans hDecDep))
  obtain ⟨_, hLoad⟩ := if_prop_direct_err_inv hLoad
  obtain ⟨ai, hAi0, hLoad⟩ := bind_ok_inv hLoad
  cases Result.ok_injective (hAi0.symm.trans hM0)
  obtain ⟨ai1, hAi1, hLoad⟩ := bind_ok_inv hLoad
  cases Result.ok_injective (hAi1.symm.trans hL1)
  obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv hLoad
  stepTry hLoad _v1 hr1Ok
  have hMasterOwnAI : masterAI.owner = p := require_program_account_owner sdk.pubkeyEq (hr1Ok ▸ hr1)
  obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv hLoad
  obtain ⟨⟨r2, back2⟩, hr2, hLoad⟩ := bind_ok_inv hLoad
  cases r2 with
  | Err _ => exact False.elim (ok_err_ne_ok hLoad)
  | Ok v =>
    obtain ⟨s, hs, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨r3, hr3, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨r4, hr4, hLoad⟩ := bind_ok_inv hLoad
    stepTry hLoad val1 hVal1
    have hMasterDec : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok val1) := by
      have hMap := map_err_ok_of_try (hVal1 ▸ hr4); rw [hMap] at hr3; exact hr3
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, hLoad⟩ := if_bool_ok_inv hLoad
    obtain ⟨mBytes, hmBytes, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
    obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
    obtain ⟨r5, hr5, hLoad⟩ := bind_ok_inv hLoad
    stepTry hLoad _v5 hr5Ok
    have hLaneOwnAI : laneAI.owner = p := require_program_account_owner sdk.pubkeyEq (hr5Ok ▸ hr5)
    obtain ⟨_, hLoad⟩ := if_bool_direct_err_inv hLoad
    obtain ⟨⟨r6, back6⟩, hr6, hLoad⟩ := bind_ok_inv hLoad
    cases r6 with
    | Err _ => exact False.elim (ok_err_ne_ok hLoad)
    | Ok v1 =>
      obtain ⟨s4, hs4, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨r7, hr7, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨r8, hr8, hLoad⟩ := bind_ok_inv hLoad
      stepTry hLoad val2 hVal2
      have hLaneDec : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s4 =
          .ok (.Ok val2) := by
        have hMap := map_err_ok_of_try (hVal2 ▸ hr8); rw [hMap] at hr7; exact hr7
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_ok_inv hLoad
      obtain ⟨b3, hb3, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨hb3False, hLoad⟩ := if_bool_err_inv hLoad
      have hMasterBytesEq : val2.master = mBytes := array_u8_ne_false_imp_eq (hb3False ▸ hb3)
      obtain ⟨hLaneIdFalse, hLoad⟩ := if_bool_err_inv hLoad
      have hLaneIdEq : val2.lane_id = dep.lane_id := bne_eq_false_iff_eq.mp hLaneIdFalse
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv hLoad
      obtain ⟨_, hLoad⟩ := if_prop_err_inv hLoad
      obtain ⟨_, hLoad⟩ := if_bool_err_inv hLoad
      obtain ⟨r9, _, hLoad⟩ := bind_ok_inv hLoad
      stepTry hLoad val3 _hVal3
      obtain ⟨_, _, _⟩ := val3
      cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
      have hMatchM := indexed_match hEntry hM0
      have hMDataEq : s.val = (sCur masterAI.key).copied_data.val := by
        have hRefEq : rb v = cb masterAI.data := sdk.borrowCarried.1 masterAI v back2 hr2
        have hSlEq : s = cb masterAI.data := (sdk.borrowCarried.2.1 v s hs).trans hRefEq
        rw [hSlEq]; exact hMatchM.2.2
      obtain ⟨hM384, hMByte0⟩ := decode_master_size_and_byte0 hMasterDec
      have hMatchL := indexed_match hEntry hL1
      have hLDataEq : s4.val = (sCur laneAI.key).copied_data.val := by
        have hRefEq : rb v1 = cb laneAI.data := sdk.borrowCarried.1 laneAI v1 back6 hr6
        have hSlEq : s4 = cb laneAI.data := (sdk.borrowCarried.2.1 v1 s4 hs4).trans hRefEq
        rw [hSlEq]; exact hMatchL.2.2
      exact ⟨hMatchM.1.symm.trans hMasterOwnAI, hMDataEq ▸ hM384, hMDataEq ▸ hMByte0,
        hMatchL.1.symm.trans hLaneOwnAI, ⟨s4, hLDataEq, hLaneDec⟩,
        hMasterBytesEq ▸ hmBytes, hLaneIdEq⟩

theorem allPoolLanesAuthentic_preserved_nonPool {p masterKey sPre sPost lanes}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  have hPreOfPost : ∀ k sl ln,
      (sPost k).copied_owner = p → sl.val = (sPost k).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
      (sPre k).copied_owner = p ∧ sl.val = (sPre k).copied_data.val := by
    intro k sl ln hOwnPost hSl hDec
    by_cases hOwnPre : (sPre k).copied_owner = p
    · obtain ⟨_, hData, _⟩ := hAtom k hOwnPre
      exact ⟨hOwnPre, hSl.trans (congrArg (fun v => v.val) hData)⟩
    · exact False.elim (lane_decode_zero_false
        (fun b hb => hNoForge k hOwnPre hOwnPost b (hSl ▸ hb)) hDec)
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hOwn hSl hDec hM
    obtain ⟨hOwnPre, hSlPre⟩ := hPreOfPost k sl ln hOwn hSl hDec
    exact hInv.1 k sl ln hOwnPre hSlPre hDec hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    obtain ⟨hOP1, hSP1⟩ := hPreOfPost k1 sl1 ln1 hO1 hS1 hD1
    obtain ⟨hOP2, hSP2⟩ := hPreOfPost k2 sl2 ln2 hO2 hS2 hD2
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hId
  · intro hLHS
    have hPreLHS : (∃ k sl ln, (sPre k).copied_owner = p ∧ sl.val = (sPre k).copied_data.val ∧
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) ∧
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master) ∨
      (∃ l : Fin 8, lanes l ≠ []) := by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
        exact Or.inl ⟨k, sl, ln, hOP, hSP, hD, hM⟩
      · exact Or.inr hNe
    obtain ⟨hMOwn, hMByte0⟩ := hInv.2.2 hPreLHS
    obtain ⟨hMOwnPost, hMDataPost, _⟩ := hAtom masterKey hMOwn
    exact ⟨hMOwnPost, by rw [hMDataPost]; exact hMByte0⟩

theorem allPoolLanesAuthentic_preserved_fees {p sys masterKey sPre sPost lanes}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hFees : PreprocessFeePayerOwnerRow24 sys sPre sPost) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hO hS hD hM
    exact hInv.1 k sl ln ((hFees.1 k).symm.trans hO)
      (hS.trans (congrArg (fun v => v.val) (hFees.2.1 k))) hD hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2
      ((hFees.1 k1).symm.trans hO1) (hS1.trans (congrArg (fun v => v.val) (hFees.2.1 k1))) hD1 hM1
      ((hFees.1 k2).symm.trans hO2) (hS2.trans (congrArg (fun v => v.val) (hFees.2.1 k2))) hD2 hM2 hId
  · intro hLHS
    obtain ⟨hMO, hMB⟩ := hInv.2.2 (by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · exact Or.inl ⟨k, sl, ln, (hFees.1 k).symm.trans hO,
          hS.trans (congrArg (fun v => v.val) (hFees.2.1 k)), hD, hM⟩
      · exact Or.inr hNe)
    exact ⟨(hFees.1 masterKey).trans hMO, by rw [hFees.2.1 masterKey]; exact hMB⟩

theorem allPoolLanesAuthentic_preserved_rollback {p sys masterKey sPre sPost lanes}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hRb : FailedTransactionRollbackRow24 sys sPre sPost) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hO hS hD hM
    exact hInv.1 k sl ln ((hRb.1 k).symm.trans hO)
      (hS.trans (congrArg (fun v => v.val) (hRb.2.1 k))) hD hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2
      ((hRb.1 k1).symm.trans hO1) (hS1.trans (congrArg (fun v => v.val) (hRb.2.1 k1))) hD1 hM1
      ((hRb.1 k2).symm.trans hO2) (hS2.trans (congrArg (fun v => v.val) (hRb.2.1 k2))) hD2 hM2 hId
  · intro hLHS
    obtain ⟨hMO, hMB⟩ := hInv.2.2 (by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · exact Or.inl ⟨k, sl, ln, (hRb.1 k).symm.trans hO,
          hS.trans (congrArg (fun v => v.val) (hRb.2.1 k)), hD, hM⟩
      · exact Or.inr hNe)
    exact ⟨(hRb.1 masterKey).trans hMO, by rw [hRb.2.1 masterKey]; exact hMB⟩

private theorem allPoolLanesAuthentic_preserved_transferLamports
    {p masterKey sPre sPost lanes src dst amt}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hTr : TransferLamportsEffect24 sPre sPost src dst amt) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hO hS hD hM
    obtain ⟨hOE, hDE⟩ := transferLamports_owner_data_eq hTr k
    exact hInv.1 k sl ln (hOE.symm.trans hO) (hS.trans (congrArg (fun v => v.val) hDE)) hD hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    obtain ⟨hOE1, hDE1⟩ := transferLamports_owner_data_eq hTr k1
    obtain ⟨hOE2, hDE2⟩ := transferLamports_owner_data_eq hTr k2
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2
      (hOE1.symm.trans hO1) (hS1.trans (congrArg (fun v => v.val) hDE1)) hD1 hM1
      (hOE2.symm.trans hO2) (hS2.trans (congrArg (fun v => v.val) hDE2)) hD2 hM2 hId
  · intro hLHS
    obtain ⟨hMO, hMB⟩ := hInv.2.2 (by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · obtain ⟨hOE, hDE⟩ := transferLamports_owner_data_eq hTr k
        exact Or.inl ⟨k, sl, ln, hOE.symm.trans hO, hS.trans (congrArg (fun v => v.val) hDE), hD, hM⟩
      · exact Or.inr hNe)
    obtain ⟨hOE, hDE⟩ := transferLamports_owner_data_eq hTr masterKey
    exact ⟨hOE.trans hMO, by rw [hDE]; exact hMB⟩

private theorem write_sets_byte_of_zero {sPre sPost ai hi src} {j : Nat}
    (hj : j < hi.val)
    (hWr : WriteAccountDataEffect24 sPre sPost ai 0#usize hi src) :
    (sPost ai.key).copied_data.val[j]? = src.val[j]? := by
  obtain ⟨_, hHiLe, hSub, _, _, hData, _⟩ := hWr
  have h0 : (0#usize).val = 0 := rfl
  rw [hData]; unfold spliceBytes
  rw [h0, List.take_zero, List.nil_append]
  rw [List.getElem?_append_left (by omega)]

private theorem allPoolLanesAuthentic_preserved_nonLane_zeroWrite
    {p masterKey sPre sPost lanes ai hi src}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hWr : WriteAccountDataEffect24 sPre sPost ai 0#usize hi src)
    (hNotLane : ∀ sl ln, sl.val = (sPost ai.key).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl ≠ .ok (.Ok ln))
    (hMasterOk : (sPre masterKey).copied_owner = p →
      (sPre masterKey).copied_data.val[0]? = some 65#u8 →
      (sPost masterKey).copied_data.val[0]? = some 65#u8) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  have hPreOfPost : ∀ k sl ln,
      (sPost k).copied_owner = p → sl.val = (sPost k).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
      (sPre k).copied_owner = p ∧ sl.val = (sPre k).copied_data.val := by
    intro k sl ln hO hS hD
    by_cases hk : k = ai.key
    · subst hk; exact False.elim (hNotLane sl ln hS hD)
    · have hSame := hWr.2.2.2.2.2.2 k hk
      exact ⟨hSame ▸ hO, by rw [← hSame]; exact hS⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hO hS hD hM
    obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
    exact hInv.1 k sl ln hOP hSP hD hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    obtain ⟨hOP1, hSP1⟩ := hPreOfPost k1 sl1 ln1 hO1 hS1 hD1
    obtain ⟨hOP2, hSP2⟩ := hPreOfPost k2 sl2 ln2 hO2 hS2 hD2
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hId
  · intro hLHS
    obtain ⟨hMO, hMB⟩ := hInv.2.2 (by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
        exact Or.inl ⟨k, sl, ln, hOP, hSP, hD, hM⟩
      · exact Or.inr hNe)
    exact ⟨(write_preserves_owner_and_len hWr masterKey).1.trans hMO, hMasterOk hMO hMB⟩

private theorem allPoolLanesAuthentic_preserved_rootPage
    {p masterKey sPre sPost lanes pgAI wPage}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hPw : WriteRootPageEffectLink24 pgAI wPage sPre sPost)
    (hTwo : ∀ pref, wPage = .TwoRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8)
    (hOne : ∀ pref, wPage = .OneRootPrefix pref → pref.val[0]? = some 65#u8 ∧ pref.val[3]? = some 50#u8)
    (hApp : ∀ rs rb nf, wPage = .AppendOne rs rb nf →
      64 ≤ rs.val ∧
      ((sPre pgAI.key).copied_owner = p →
        (sPre pgAI.key).copied_data.val.length ≠ 928 ∨
        (sPre pgAI.key).copied_data.val[0]? = some 0#u8)) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  cases wPage with
  | TwoRootPrefix pref =>
    obtain ⟨hB0, hB3⟩ := hTwo pref rfl
    refine allPoolLanesAuthentic_preserved_nonLane_zeroWrite hInv hPw ?_ ?_
    · intro sl ln hSl hDec
      obtain ⟨_, _, _, h70, _⟩ := lane_decode_size_and_magic hDec
      have h50 : sl.val[3]? = some 50#u8 := by
        rw [hSl, write_sets_byte_of_zero (j := 3) (by decide) hPw, Array.val_to_slice]; exact hB3
      exact (by decide : (70#u8 : U8) ≠ 50#u8) (Option.some.inj (h70.symm.trans h50))
    · intro _ hMB
      by_cases hk : masterKey = pgAI.key
      · subst hk; rw [write_sets_byte_of_zero (j := 0) (by decide) hPw, Array.val_to_slice]; exact hB0
      · rw [hPw.2.2.2.2.2.2 masterKey hk]; exact hMB
  | OneRootPrefix pref =>
    obtain ⟨hB0, hB3⟩ := hOne pref rfl
    refine allPoolLanesAuthentic_preserved_nonLane_zeroWrite hInv hPw ?_ ?_
    · intro sl ln hSl hDec
      obtain ⟨_, _, _, h70, _⟩ := lane_decode_size_and_magic hDec
      have h50 : sl.val[3]? = some 50#u8 := by
        rw [hSl, write_sets_byte_of_zero (j := 3) (by decide) hPw, Array.val_to_slice]; exact hB3
      exact (by decide : (70#u8 : U8) ≠ 50#u8) (Option.some.inj (h70.symm.trans h50))
    · intro _ hMB
      by_cases hk : masterKey = pgAI.key
      · subst hk; rw [write_sets_byte_of_zero (j := 0) (by decide) hPw, Array.val_to_slice]; exact hB0
      · rw [hPw.2.2.2.2.2.2 masterKey hk]; exact hMB
  | AppendOne rs rb nf =>
    obtain ⟨hRs64, hPgPre⟩ := hApp rs rb nf rfl
    obtain ⟨sMid, hWr1, hWr2⟩ := hPw
    have hStep : ∀ {s1 s2 lo hi src}, 0 < lo.val →
        WriteAccountDataEffect24 s1 s2 pgAI lo hi src →
        ((s1 pgAI.key).copied_owner = p →
          (s1 pgAI.key).copied_data.val.length ≠ 928 ∨ (s1 pgAI.key).copied_data.val[0]? = some 0#u8) →
        AllPoolLanesAuthentic24 p masterKey lanes s1 →
        AllPoolLanesAuthentic24 p masterKey lanes s2 ∧
        ((s2 pgAI.key).copied_owner = p →
          (s2 pgAI.key).copied_data.val.length ≠ 928 ∨ (s2 pgAI.key).copied_data.val[0]? = some 0#u8) := by
      intro s1 s2 lo hi src hPos hW hPg hI
      have hPg2 : (s2 pgAI.key).copied_owner = p →
          (s2 pgAI.key).copied_data.val.length ≠ 928 ∨ (s2 pgAI.key).copied_data.val[0]? = some 0#u8 := by
        intro hO2
        obtain ⟨hOE, hLE⟩ := write_preserves_owner_and_len hW pgAI.key
        have hB0 := write_preserves_byte0_of_lo_pos hPos hW pgAI.key
        rw [hLE, hB0]; exact hPg (hOE.symm.trans hO2)
      have hPreOfPost : ∀ k sl ln,
          (s2 k).copied_owner = p → sl.val = (s2 k).copied_data.val →
          aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
          (s1 k).copied_owner = p ∧ sl.val = (s1 k).copied_data.val := by
        intro k sl ln hO hS hD
        by_cases hk : k = pgAI.key
        · subst hk
          obtain ⟨h928, h65, _⟩ := lane_decode_size_and_magic hD
          rcases hPg2 hO with hNe | hZ0
          · exact False.elim (hNe (by rw [← congrArg List.length hS]; exact h928))
          · exact False.elim ((by decide : (65#u8 : U8) ≠ 0#u8)
              (Option.some.inj (h65.symm.trans (hS ▸ hZ0))))
        · have hSame := hW.2.2.2.2.2.2 k hk
          exact ⟨hSame ▸ hO, by rw [← hSame]; exact hS⟩
      refine ⟨⟨?_, ?_, ?_⟩, hPg2⟩
      · intro k sl ln hO hS hD hM
        obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
        exact hI.1 k sl ln hOP hSP hD hM
      · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
        obtain ⟨hOP1, hSP1⟩ := hPreOfPost k1 sl1 ln1 hO1 hS1 hD1
        obtain ⟨hOP2, hSP2⟩ := hPreOfPost k2 sl2 ln2 hO2 hS2 hD2
        exact hI.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hId
      · intro hLHS
        obtain ⟨hMO, hMB⟩ := hI.2.2 (by
          rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
          · obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
            exact Or.inl ⟨k, sl, ln, hOP, hSP, hD, hM⟩
          · exact Or.inr hNe)
        exact ⟨(write_preserves_owner_and_len hW masterKey).1.trans hMO,
               (write_preserves_byte0_of_lo_pos hPos hW masterKey).trans hMB⟩
    obtain ⟨hMid, hPgMid⟩ := hStep (by omega) hWr1 hPgPre hInv
    exact (hStep (by decide) hWr2 hPgMid hMid).1

private theorem nonPool_page_len_or_zero_928 {p sPre sPost k}
    (hLen : (sPre k).copied_data.val.length = 5184)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    (sPost k).copied_owner = p →
      (sPost k).copied_data.val.length ≠ 928 ∨ ∀ b ∈ (sPost k).copied_data.val, b = 0#u8 := by
  intro hOwnPost
  by_cases hOwnPre : (sPre k).copied_owner = p
  · left; rw [(hAtom k hOwnPre).2.1]; omega
  · right; exact hNoForge k hOwnPre hOwnPost

private theorem nonPool_step_preserves_len_or_zero_928 {p sPre sPost k}
    (hPre : (sPre k).copied_owner = p →
      (sPre k).copied_data.val.length ≠ 928 ∨ ∀ b ∈ (sPre k).copied_data.val, b = 0#u8)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    (sPost k).copied_owner = p →
      (sPost k).copied_data.val.length ≠ 928 ∨ ∀ b ∈ (sPost k).copied_data.val, b = 0#u8 := by
  intro hOwnPost
  by_cases hOwnPre : (sPre k).copied_owner = p
  · have hData := (hAtom k hOwnPre).2.1
    simpa [hData] using hPre hOwnPre
  · right; exact hNoForge k hOwnPre hOwnPost

private theorem lane_write_preserves_len_or_zero_928 {p settled u lane b k}
    (hLw : WriteAccountDataEffect24 settled u lane 0#usize 928#usize b)
    (hNe : (settled k).copied_owner = p → k ≠ lane.key →
      (settled k).copied_data.val.length ≠ 928 ∨ (settled k).copied_data.val[0]? = some 0#u8)
    (hKeyNe : (settled k).copied_owner = p → k = lane.key → False) :
    (u k).copied_owner = p →
      (u k).copied_data.val.length ≠ 928 ∨ (u k).copied_data.val[0]? = some 0#u8 := by
  intro hOwnU
  have hOwnSettled : (settled k).copied_owner = p :=
    (write_preserves_owner_and_len hLw k).1.symm.trans hOwnU
  by_cases hk : k = lane.key
  · exact False.elim (hKeyNe hOwnSettled hk)
  · have hSame := hLw.2.2.2.2.2.2 k hk
    rw [hSame]
    exact hNe hOwnSettled hk

private theorem allPoolLanesAuthentic_preserved_laneUpdate
    {p masterKey sPre sPost lanes laneAI laneOld nextBytes laneId newLeaf}
    {masterBytes : Array U8 32#usize} {laneIdU8 bumpU8 : U8}
    {tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hMasterOwned : (sPre masterKey).copied_owner = p)
    (hMasterLen : (sPre masterKey).copied_data.val.length = 384)
    (hMasterByte0 : (sPre masterKey).copied_data.val[0]? = some 65#u8)
    (hLaneOwned : (sPre laneAI.key).copied_owner = p)
    (hLaneOld : ∃ sl : Slice U8, sl.val = (sPre laneAI.key).copied_data.val ∧
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok laneOld))
    (hOldMaster : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok laneOld.master)
    (hOldId : laneOld.lane_id.val = laneId.val)
    (_hNewMaster : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok masterBytes)
    (hNewId : laneIdU8.val = laneId.val)
    (hEnc : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
      { master := masterBytes, lane_id := laneIdU8, bump := bumpU8, tree := tree' } = .ok nextBytes)
    (hTreeInv' : TreeFrontierInv24 (lanes laneId ++ [newLeaf]) tree')
    (hLw : WriteAccountDataEffect24 sPre sPost laneAI 0#usize 928#usize (Array.to_slice nextBytes)) :
    AllPoolLanesAuthentic24 p masterKey
      (Function.update lanes laneId (lanes laneId ++ [newLeaf])) sPost := by
  obtain ⟨slOld, hSlOldVal, hDecOld⟩ := hLaneOld
  obtain ⟨hOld928, _⟩ := lane_decode_size_and_magic hDecOld
  have hPreLen928 : (sPre laneAI.key).copied_data.val.length = 928 := by
    rw [← hSlOldVal]; exact hOld928
  have hNeMaster : masterKey ≠ laneAI.key := by
    intro hEq; rw [hEq] at hMasterLen; omega
  have hDecodeAtLane : ∀ sl ln', sl.val = (sPost laneAI.key).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln') →
      ln'.master = masterBytes ∧ ln'.lane_id = laneIdU8 ∧ ln'.tree = tree' := by
    intro sl ln' hSl hDec
    have hSlBs : sl.val = nextBytes.val := by
      rw [hSl, hLw.2.2.2.2.2.1]; unfold spliceBytes
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, Array.val_to_slice, List.take_zero, List.nil_append,
          List.drop_eq_nil_of_le (by have hp := nextBytes.property; change nextBytes.val.length = 928 at hp; omega),
          List.append_nil]
    exact decode_encode_lane_state_24_eq hEnc hSlBs hDec
  have hOtherNeId : ∀ k sl ln, k ≠ laneAI.key →
      (sPost k).copied_owner = p → sl.val = (sPost k).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master →
      (sPre k).copied_owner = p ∧ sl.val = (sPre k).copied_data.val ∧ ln.lane_id.val ≠ laneId.val := by
    intro k sl ln hk hO hS hD hM
    have hSame := hLw.2.2.2.2.2.2 k hk
    have hOP : (sPre k).copied_owner = p := hSame ▸ hO
    have hSP : sl.val = (sPre k).copied_data.val := by rw [← hSame]; exact hS
    refine ⟨hOP, hSP, fun hEqId => hk ?_⟩
    have hIdEq : ln.lane_id = laneOld.lane_id := UScalar.val_eq_imp ln.lane_id laneOld.lane_id (hEqId.trans hOldId.symm)
    exact hInv.2.1 k laneAI.key sl slOld ln laneOld hOP hSP hD hM hLaneOwned hSlOldVal hDecOld hOldMaster hIdEq
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hO hS hD hM
    by_cases hk : k = laneAI.key
    · subst hk
      obtain ⟨_, hIdEq, hTrEq⟩ := hDecodeAtLane sl ln hS hD
      have hlt : ln.lane_id.val < 8 := by rw [hIdEq, hNewId]; exact laneId.isLt
      refine ⟨hlt, ?_⟩
      have hFinEq : (⟨ln.lane_id.val, hlt⟩ : Fin 8) = laneId := Fin.ext (by simp [hIdEq, hNewId])
      rw [hFinEq, Function.update_self, hTrEq]
      exact hTreeInv'
    · obtain ⟨hOP, hSP, hNeId⟩ := hOtherNeId k sl ln hk hO hS hD hM
      obtain ⟨hlt, hTrPre⟩ := hInv.1 k sl ln hOP hSP hD hM
      refine ⟨hlt, ?_⟩
      have hFinNe : (⟨ln.lane_id.val, hlt⟩ : Fin 8) ≠ laneId := fun hEq =>
        hNeId (congrArg Fin.val hEq)
      rw [Function.update_of_ne hFinNe]
      exact hTrPre
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hIdEq
    by_cases hk1 : k1 = laneAI.key <;> by_cases hk2 : k2 = laneAI.key
    · exact hk1.trans hk2.symm
    · subst hk1
      obtain ⟨_, hId1, _⟩ := hDecodeAtLane sl1 ln1 hS1 hD1
      obtain ⟨_, _, hNe2⟩ := hOtherNeId k2 sl2 ln2 hk2 hO2 hS2 hD2 hM2
      exact False.elim (hNe2 (by rw [← hIdEq, hId1, hNewId]))
    · subst hk2
      obtain ⟨_, hId2, _⟩ := hDecodeAtLane sl2 ln2 hS2 hD2
      obtain ⟨_, _, hNe1⟩ := hOtherNeId k1 sl1 ln1 hk1 hO1 hS1 hD1 hM1
      exact False.elim (hNe1 (by rw [hIdEq, hId2, hNewId]))
    · obtain ⟨hOP1, hSP1, _⟩ := hOtherNeId k1 sl1 ln1 hk1 hO1 hS1 hD1 hM1
      obtain ⟨hOP2, hSP2, _⟩ := hOtherNeId k2 sl2 ln2 hk2 hO2 hS2 hD2 hM2
      exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hIdEq
  · intro _
    have hSameM := hLw.2.2.2.2.2.2 masterKey hNeMaster
    rw [hSameM]; exact ⟨hMasterOwned, hMasterByte0⟩

private theorem plan_init_accounts_24_extract
    {p sys cb rb cl sCur a assetMint isNat vIdx rent plan}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hPlan : pair_forest_w24.plan_initialize_accounts_24 p a assetMint isNat vIdx rent = .ok (.Ok plan)) :
    ∀ m l1 l2 l3 l4 l5 l6 l7 l8,
      Slice.index_usize a 0#usize = .ok m →
      Slice.index_usize a 1#usize = .ok l1 → Slice.index_usize a 2#usize = .ok l2 →
      Slice.index_usize a 3#usize = .ok l3 → Slice.index_usize a 4#usize = .ok l4 →
      Slice.index_usize a 5#usize = .ok l5 → Slice.index_usize a 6#usize = .ok l6 →
      Slice.index_usize a 7#usize = .ok l7 → Slice.index_usize a 8#usize = .ok l8 →
      m.key = plan.expected_master ∧
      ((sCur m.key).copied_owner = p → (sCur m.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l1.key).copied_owner = p → (sCur l1.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l2.key).copied_owner = p → (sCur l2.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l3.key).copied_owner = p → (sCur l3.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l4.key).copied_owner = p → (sCur l4.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l5.key).copied_owner = p → (sCur l5.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l6.key).copied_owner = p → (sCur l6.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l7.key).copied_owner = p → (sCur l7.key).copied_data.val[0]? = some 0#u8) ∧
      ((sCur l8.key).copied_owner = p → (sCur l8.key).copied_data.val[0]? = some 0#u8) := by
  have hLaneOne : ∀ {expM ai laneU8 prep bump},
      AccountMatchesState24 cb cl sCur ai →
      pair_forest_w24.plan_init_lane_24 p expM ai laneU8 = .ok (.Ok (prep, bump)) →
      (sCur ai.key).copied_owner = p → (sCur ai.key).copied_data.val[0]? = some 0#u8 := by
    intro expM ai laneU8 prep bump hM hL hO
    unfold pair_forest_w24.plan_init_lane_24 at hL
    obtain ⟨r0, _, hL⟩ := bind_ok_inv hL
    stepTry hL v0 _hv0
    obtain ⟨expLane, _⟩ := v0
    obtain ⟨lenB, hLenB, hL⟩ := bind_ok_inv hL
    obtain ⟨r1, hr1, hL⟩ := bind_ok_inv hL
    stepTry hL v1 hv1
    have hLen928 : lenB.val = 928 := oh_lane_account_24_bytes_val hLenB
    exact ((plan_fresh_program_pda_extract sdk hM (hv1 ▸ hr1)).2 hO).2 (by omega)
  intro m l1 l2 l3 l4 l5 l6 l7 l8 hm hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
  unfold pair_forest_w24.plan_initialize_accounts_24 at hPlan
  obtain ⟨⟨expM, mBump⟩, _, hPlan⟩ := bind_ok_inv hPlan
  obtain ⟨ai0, hAi0, hPlan⟩ := bind_ok_inv hPlan
  cases Result.ok_injective (hAi0.symm.trans hm)
  obtain ⟨r0, hr0, hPlan⟩ := bind_ok_inv hPlan
  stepTry hPlan _v0 hr0Ok
  have hMProp := plan_fresh_program_pda_extract sdk (indexed_match hEntry hm) (hr0Ok ▸ hr0)
  have hM384Pos : 0 < aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES.val := by
    unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES; decide
  cases isNat with
  | true =>
    simp only [↓reduceIte] at hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan
    stepTry hPlan _v1 _hv1
    obtain ⟨ai1, h1, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h1.symm.trans hl1)
    obtain ⟨p1, hp1, hPlan⟩ := bind_ok_inv hPlan
    cases p1 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v1 =>
    obtain ⟨ai2, h2, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h2.symm.trans hl2)
    obtain ⟨p2, hp2, hPlan⟩ := bind_ok_inv hPlan
    cases p2 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v2 =>
    obtain ⟨ai3, h3, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h3.symm.trans hl3)
    obtain ⟨p3, hp3, hPlan⟩ := bind_ok_inv hPlan
    cases p3 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v3 =>
    obtain ⟨ai4, h4, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h4.symm.trans hl4)
    obtain ⟨p4, hp4, hPlan⟩ := bind_ok_inv hPlan
    cases p4 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v4 =>
    obtain ⟨ai5, h5, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h5.symm.trans hl5)
    obtain ⟨p5, hp5, hPlan⟩ := bind_ok_inv hPlan
    cases p5 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v5 =>
    obtain ⟨ai6, h6, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h6.symm.trans hl6)
    obtain ⟨p6, hp6, hPlan⟩ := bind_ok_inv hPlan
    cases p6 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v6 =>
    obtain ⟨ai7, h7, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h7.symm.trans hl7)
    obtain ⟨p7, hp7, hPlan⟩ := bind_ok_inv hPlan
    cases p7 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v7 =>
    obtain ⟨ai8, h8, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h8.symm.trans hl8)
    obtain ⟨p8, hp8, hPlan⟩ := bind_ok_inv hPlan
    cases p8 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v8 =>
    have hPlanEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
    rw [← hPlanEq]
    exact ⟨hMProp.1, fun hO => (hMProp.2 hO).2 hM384Pos,
      hLaneOne (indexed_match hEntry hl1) hp1, hLaneOne (indexed_match hEntry hl2) hp2,
      hLaneOne (indexed_match hEntry hl3) hp3, hLaneOne (indexed_match hEntry hl4) hp4,
      hLaneOne (indexed_match hEntry hl5) hp5, hLaneOne (indexed_match hEntry hl6) hp6,
      hLaneOne (indexed_match hEntry hl7) hp7, hLaneOne (indexed_match hEntry hl8) hp8⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨r1, _, hPlan⟩ := bind_ok_inv hPlan
    stepTry hPlan _v1 _hv1
    obtain ⟨ai1, h1, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h1.symm.trans hl1)
    obtain ⟨p1, hp1, hPlan⟩ := bind_ok_inv hPlan
    cases p1 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v1 =>
    obtain ⟨ai2, h2, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h2.symm.trans hl2)
    obtain ⟨p2, hp2, hPlan⟩ := bind_ok_inv hPlan
    cases p2 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v2 =>
    obtain ⟨ai3, h3, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h3.symm.trans hl3)
    obtain ⟨p3, hp3, hPlan⟩ := bind_ok_inv hPlan
    cases p3 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v3 =>
    obtain ⟨ai4, h4, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h4.symm.trans hl4)
    obtain ⟨p4, hp4, hPlan⟩ := bind_ok_inv hPlan
    cases p4 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v4 =>
    obtain ⟨ai5, h5, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h5.symm.trans hl5)
    obtain ⟨p5, hp5, hPlan⟩ := bind_ok_inv hPlan
    cases p5 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v5 =>
    obtain ⟨ai6, h6, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h6.symm.trans hl6)
    obtain ⟨p6, hp6, hPlan⟩ := bind_ok_inv hPlan
    cases p6 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v6 =>
    obtain ⟨ai7, h7, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h7.symm.trans hl7)
    obtain ⟨p7, hp7, hPlan⟩ := bind_ok_inv hPlan
    cases p7 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v7 =>
    obtain ⟨ai8, h8, hPlan⟩ := bind_ok_inv hPlan; cases Result.ok_injective (h8.symm.trans hl8)
    obtain ⟨p8, hp8, hPlan⟩ := bind_ok_inv hPlan
    cases p8 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok v8 =>
    have hPlanEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
    rw [← hPlanEq]
    exact ⟨hMProp.1, fun hO => (hMProp.2 hO).2 hM384Pos,
      hLaneOne (indexed_match hEntry hl1) hp1, hLaneOne (indexed_match hEntry hl2) hp2,
      hLaneOne (indexed_match hEntry hl3) hp3, hLaneOne (indexed_match hEntry hl4) hp4,
      hLaneOne (indexed_match hEntry hl5) hp5, hLaneOne (indexed_match hEntry hl6) hp6,
      hLaneOne (indexed_match hEntry hl7) hp7, hLaneOne (indexed_match hEntry hl8) hp8⟩

private theorem genesis_lane_images_24_extract {expM bumps laneVec}
    (hGen : pair_forest_w24.genesis_lane_images_24 expM bumps = .ok laneVec) :
    ∀ b1 b2 b3 b4 b5 b6 b7 b8,
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 0#usize = .ok b1 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 1#usize = .ok b2 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 2#usize = .ok b3 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 3#usize = .ok b4 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 4#usize = .ok b5 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 5#usize = .ok b6 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 6#usize = .ok b7 →
      Slice.index_usize (alloc.vec.Vec.deref laneVec) 7#usize = .ok b8 →
      ∃ (mBytes : Array U8 32#usize)
        (emptyT : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24),
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes expM = .ok mBytes ∧
        aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty = .ok emptyT ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 0#u8, bump := bp, tree := emptyT } = .ok b1) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 1#u8, bump := bp, tree := emptyT } = .ok b2) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 2#u8, bump := bp, tree := emptyT } = .ok b3) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 3#u8, bump := bp, tree := emptyT } = .ok b4) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 4#u8, bump := bp, tree := emptyT } = .ok b5) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 5#u8, bump := bp, tree := emptyT } = .ok b6) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 6#u8, bump := bp, tree := emptyT } = .ok b7) ∧
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := 7#u8, bump := bp, tree := emptyT } = .ok b8) := by
  have hBox : ∀ {lid bp arr},
      pair_forest_w24.genesis_lane_image_box_24 expM lid bp = .ok arr →
      ∃ mBytes emptyT,
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes expM = .ok mBytes ∧
        aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.empty = .ok emptyT ∧
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := lid, bump := bp, tree := emptyT } = .ok arr := by
    intro lid bp arr hB
    unfold pair_forest_w24.genesis_lane_image_box_24 at hB
    obtain ⟨mB, hmB, hB⟩ := bind_ok_inv hB
    obtain ⟨imt, himt, hB⟩ := bind_ok_inv hB
    exact ⟨mB, imt, hmB, himt, hB⟩
  intro b1 b2 b3 b4 b5 b6 b7 b8 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  unfold pair_forest_w24.genesis_lane_images_24 at hGen
  obtain ⟨u0, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a0, ha0, hGen⟩ := bind_ok_inv hGen; obtain ⟨v1, hv1, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u1, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a1, ha1, hGen⟩ := bind_ok_inv hGen; obtain ⟨v2, hv2, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u2, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a2, ha2, hGen⟩ := bind_ok_inv hGen; obtain ⟨v3, hv3, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u3, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a3, ha3, hGen⟩ := bind_ok_inv hGen; obtain ⟨v4, hv4, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u4, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a4, ha4, hGen⟩ := bind_ok_inv hGen; obtain ⟨v5, hv5, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u5, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a5, ha5, hGen⟩ := bind_ok_inv hGen; obtain ⟨v6, hv6, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u6, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a6, ha6, hGen⟩ := bind_ok_inv hGen; obtain ⟨v7, hv7, hGen⟩ := bind_ok_inv hGen
  obtain ⟨u7, _, hGen⟩ := bind_ok_inv hGen; obtain ⟨a7, ha7, hGen⟩ := bind_ok_inv hGen
  have hPush : ∀ {α : Type} {v v' : alloc.vec.Vec α} {x : α},
      alloc.vec.Vec.push v x = .ok v' → v'.val = v.val ++ [x] := by
    intro α v v' x hP
    unfold alloc.vec.Vec.push at hP
    dsimp only at hP
    split at hP
    · rw [← Result.ok_injective hP, alloc.vec.Vec.from_val, List.concat_eq_append]
    · exact False.elim (fail_eq_ok_false hP)
  have hVecVal : laneVec.val = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    rw [hPush hGen, hPush hv7, hPush hv6, hPush hv5, hPush hv4, hPush hv3, hPush hv2, hPush hv1]
    rfl
  have hIdxAt : ∀ {i : Usize} {x y : Array U8 928#usize},
      Slice.index_usize (alloc.vec.Vec.deref laneVec) i = .ok x →
      laneVec.val[i.val]? = some y → x = y := by
    intro i x y hI hG
    unfold Slice.index_usize at hI
    have hD : (alloc.vec.Vec.deref laneVec).val = laneVec.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    have hSome : (alloc.vec.Vec.deref laneVec)[i]? = some y := by
      change (alloc.vec.Vec.deref laneVec).val[i.val]? = some y
      rw [hD]; exact hG
    rw [hSome] at hI
    exact (Result.ok_injective hI).symm
  cases hIdxAt hb1 (by rw [hVecVal]; rfl)
  cases hIdxAt hb2 (by rw [hVecVal]; rfl)
  cases hIdxAt hb3 (by rw [hVecVal]; rfl)
  cases hIdxAt hb4 (by rw [hVecVal]; rfl)
  cases hIdxAt hb5 (by rw [hVecVal]; rfl)
  cases hIdxAt hb6 (by rw [hVecVal]; rfl)
  cases hIdxAt hb7 (by rw [hVecVal]; rfl)
  cases hIdxAt hb8 (by rw [hVecVal]; rfl)
  obtain ⟨mB0, eT0, hmB0, heT0, hE0⟩ := hBox ha0
  obtain ⟨mB1, eT1, hmB1, heT1, hE1⟩ := hBox ha1
  obtain ⟨mB2, eT2, hmB2, heT2, hE2⟩ := hBox ha2
  obtain ⟨mB3, eT3, hmB3, heT3, hE3⟩ := hBox ha3
  obtain ⟨mB4, eT4, hmB4, heT4, hE4⟩ := hBox ha4
  obtain ⟨mB5, eT5, hmB5, heT5, hE5⟩ := hBox ha5
  obtain ⟨mB6, eT6, hmB6, heT6, hE6⟩ := hBox ha6
  obtain ⟨mB7, eT7, hmB7, heT7, hE7⟩ := hBox ha7
  cases Result.ok_injective (hmB1.symm.trans hmB0); cases Result.ok_injective (heT1.symm.trans heT0)
  cases Result.ok_injective (hmB2.symm.trans hmB0); cases Result.ok_injective (heT2.symm.trans heT0)
  cases Result.ok_injective (hmB3.symm.trans hmB0); cases Result.ok_injective (heT3.symm.trans heT0)
  cases Result.ok_injective (hmB4.symm.trans hmB0); cases Result.ok_injective (heT4.symm.trans heT0)
  cases Result.ok_injective (hmB5.symm.trans hmB0); cases Result.ok_injective (heT5.symm.trans heT0)
  cases Result.ok_injective (hmB6.symm.trans hmB0); cases Result.ok_injective (heT6.symm.trans heT0)
  cases Result.ok_injective (hmB7.symm.trans hmB0); cases Result.ok_injective (heT7.symm.trans heT0)
  exact ⟨mB0, eT0, hmB0, heT0, ⟨_, hE0⟩, ⟨_, hE1⟩, ⟨_, hE2⟩, ⟨_, hE3⟩, ⟨_, hE4⟩, ⟨_, hE5⟩, ⟨_, hE6⟩, ⟨_, hE7⟩⟩

private theorem init_write_master_and_lanes_preserves
    {p sys cb rb cl masterKey lanes sCur s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 a ix rent}
    {image : Array U8 384#usize} {laneSlice : Slice (Array U8 928#usize)}
    {m l1 l2 l3 l4 l5 l6 l7 l8 : AI} {b1 b2 b3 b4 b5 b6 b7 b8 : Array U8 928#usize}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sCur a)
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hProc : process_pair_forest_initialize_w24
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      p a ix rent () = .ok (.Ok (), ()))
    (hGen : Genesis p a ix rent image laneSlice)
    (hAtom : AtomPoolOwnerWriteRow24 p sCur s0)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sCur s0)
    (hM0Own : (s0 m.key).copied_owner = p)
    (hm : Slice.index_usize a 0#usize = .ok m)
    (hl1 : Slice.index_usize a 1#usize = .ok l1) (hb1 : Slice.index_usize laneSlice 0#usize = .ok b1)
    (hl2 : Slice.index_usize a 2#usize = .ok l2) (hb2 : Slice.index_usize laneSlice 1#usize = .ok b2)
    (hl3 : Slice.index_usize a 3#usize = .ok l3) (hb3 : Slice.index_usize laneSlice 2#usize = .ok b3)
    (hl4 : Slice.index_usize a 4#usize = .ok l4) (hb4 : Slice.index_usize laneSlice 3#usize = .ok b4)
    (hl5 : Slice.index_usize a 5#usize = .ok l5) (hb5 : Slice.index_usize laneSlice 4#usize = .ok b5)
    (hl6 : Slice.index_usize a 6#usize = .ok l6) (hb6 : Slice.index_usize laneSlice 5#usize = .ok b6)
    (hl7 : Slice.index_usize a 7#usize = .ok l7) (hb7 : Slice.index_usize laneSlice 6#usize = .ok b7)
    (hl8 : Slice.index_usize a 8#usize = .ok l8) (hb8 : Slice.index_usize laneSlice 7#usize = .ok b8)
    (w0 : WriteAccountDataEffect24 s0 s1 m 0#usize 384#usize (Array.to_slice image))
    (w1 : WriteAccountDataEffect24 s1 s2 l1 0#usize 928#usize (Array.to_slice b1))
    (w2 : WriteAccountDataEffect24 s2 s3 l2 0#usize 928#usize (Array.to_slice b2))
    (w3 : WriteAccountDataEffect24 s3 s4 l3 0#usize 928#usize (Array.to_slice b3))
    (w4 : WriteAccountDataEffect24 s4 s5 l4 0#usize 928#usize (Array.to_slice b4))
    (w5 : WriteAccountDataEffect24 s5 s6 l5 0#usize 928#usize (Array.to_slice b5))
    (w6 : WriteAccountDataEffect24 s6 s7 l6 0#usize 928#usize (Array.to_slice b6))
    (w7 : WriteAccountDataEffect24 s7 s8 l7 0#usize 928#usize (Array.to_slice b7))
    (w8 : WriteAccountDataEffect24 s8 s9 l8 0#usize 928#usize (Array.to_slice b8)) :
    AllPoolLanesAuthentic24 p masterKey lanes s9 := by
  -- 1. Extract require_unique_accounts + len >= 9 from process_pair_forest_initialize_w24
  have hUniqAndLen : processor.require_unique_accounts a = .ok (.Ok ()) ∧ 9 ≤ a.val.length := by
    unfold process_pair_forest_initialize_w24 at hProc
    obtain ⟨r, _, hProc⟩ := bind_ok_inv hProc
    obtain ⟨cf, hBr, hProc⟩ := bind_ok_inv hProc
    rcases try_branch_cases hBr with ⟨_, _, hCf⟩ | ⟨err, _, hCf⟩
    swap
    · rw [hCf] at hProc; obtain ⟨r', hr', hProc⟩ := bind_ok_inv hProc
      have hP := Prod.mk.inj (Result.ok_injective hProc)
      exact False.elim (from_residual_ne_ok _ err () (hr'.trans (congrArg Result.ok hP.1)))
    rw [hCf] at hProc; dsimp only at hProc
    obtain ⟨bNat, _, hProc⟩ := bind_ok_inv hProc
    cases bNat with
    | true =>
      simp only [↓reduceIte] at hProc
      obtain ⟨r1, hr1, hProc⟩ := bind_ok_inv hProc
      obtain ⟨cf1, hBr1, hProc⟩ := bind_ok_inv hProc
      rcases try_branch_cases hBr1 with ⟨_, h1Ok, hCf1⟩ | ⟨err, _, hCf1⟩
      swap
      · rw [hCf1] at hProc; obtain ⟨r', hr', hProc⟩ := bind_ok_inv hProc
        have hP := Prod.mk.inj (Result.ok_injective hProc)
        exact False.elim (from_residual_ne_ok _ err () (hr'.trans (congrArg Result.ok hP.1)))
      rw [hCf1] at hProc; dsimp only at hProc
      obtain ⟨r2, hr2, hProc⟩ := bind_ok_inv hProc
      obtain ⟨cf2, hBr2, hProc⟩ := bind_ok_inv hProc
      rcases try_branch_cases hBr2 with ⟨_, h2Ok, _⟩ | ⟨err, _, hCf2⟩
      swap
      · rw [hCf2] at hProc; obtain ⟨r', hr', hProc⟩ := bind_ok_inv hProc
        have hP := Prod.mk.inj (Result.ok_injective hProc)
        exact False.elim (from_residual_ne_ok _ err () (hr'.trans (congrArg Result.ok hP.1)))
      have hCnt : a.val.length = 12 := by
        have hr1' := h1Ok ▸ hr1
        unfold pair_forest_w24.require_exact_account_count at hr1'
        by_cases hNe : (Slice.len a != pair_forest_w24.W24_INIT_NATIVE_ACCOUNTS) = true
        · rw [ite_eq_left hNe] at hr1'
          dsimp only at hr1'
          split at hr1' <;> exact False.elim (ok_err_ne_ok hr1')
        · have hF : (Slice.len a != pair_forest_w24.W24_INIT_NATIVE_ACCOUNTS) = false :=
            Bool.eq_false_iff.mpr hNe
          have hv := congrArg UScalar.val (bne_eq_false_iff_eq.mp hF)
          simpa [Slice.len, pair_forest_w24.W24_INIT_NATIVE_ACCOUNTS] using hv
      exact ⟨h2Ok ▸ hr2, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hProc
      obtain ⟨r1, hr1, hProc⟩ := bind_ok_inv hProc
      obtain ⟨cf1, hBr1, hProc⟩ := bind_ok_inv hProc
      rcases try_branch_cases hBr1 with ⟨_, h1Ok, hCf1⟩ | ⟨err, _, hCf1⟩
      swap
      · rw [hCf1] at hProc; obtain ⟨r', hr', hProc⟩ := bind_ok_inv hProc
        have hP := Prod.mk.inj (Result.ok_injective hProc)
        exact False.elim (from_residual_ne_ok _ err () (hr'.trans (congrArg Result.ok hP.1)))
      rw [hCf1] at hProc; dsimp only at hProc
      obtain ⟨r2, hr2, hProc⟩ := bind_ok_inv hProc
      obtain ⟨cf2, hBr2, hProc⟩ := bind_ok_inv hProc
      rcases try_branch_cases hBr2 with ⟨_, h2Ok, _⟩ | ⟨err, _, hCf2⟩
      swap
      · rw [hCf2] at hProc; obtain ⟨r', hr', hProc⟩ := bind_ok_inv hProc
        have hP := Prod.mk.inj (Result.ok_injective hProc)
        exact False.elim (from_residual_ne_ok _ err () (hr'.trans (congrArg Result.ok hP.1)))
      have hCnt : a.val.length = 14 := by
        have hr1' := h1Ok ▸ hr1
        unfold pair_forest_w24.require_exact_account_count at hr1'
        by_cases hNe : (Slice.len a != pair_forest_w24.W24_INIT_SPL_ACCOUNTS) = true
        · rw [ite_eq_left hNe] at hr1'
          dsimp only at hr1'
          split at hr1' <;> exact False.elim (ok_err_ne_ok hr1')
        · have hF : (Slice.len a != pair_forest_w24.W24_INIT_SPL_ACCOUNTS) = false :=
            Bool.eq_false_iff.mpr hNe
          have hv := congrArg UScalar.val (bne_eq_false_iff_eq.mp hF)
          simpa [Slice.len, pair_forest_w24.W24_INIT_SPL_ACCOUNTS] using hv
      exact ⟨h2Ok ▸ hr2, by omega⟩
  have hPairNe := require_unique_accounts_pairwise_ne sdk hUniqAndLen.1 hUniqAndLen.2
  -- 2. Unpack Genesis: plan_initialize_accounts_24, encode_master, genesis_lane_images_24
  obtain ⟨init, isNat, mint, plan, mBytes0, encM, laneVec, _, _, _, hPlan, _, hEncM0, hEncM, hGenLanes, hDerefEq⟩ := hGen
  subst hDerefEq
  obtain ⟨hMKey, hMZ, hL1Z, hL2Z, hL3Z, hL4Z, hL5Z, hL6Z, hL7Z, hL8Z⟩ :=
    plan_init_accounts_24_extract sdk hEntry hPlan m l1 l2 l3 l4 l5 l6 l7 l8 hm hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
  have hEncMOk : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
      { bump := plan.master_bump
        identity := ⟨mBytes0, init.asset_mint, init.token_program, init.asset_id, init.deployment_domain⟩
        verifier_policy := init.verifier_policy
        initialized_lane_mask := aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_ALL_LANES_MASK
        has_checkpoint := false
        next_checkpoint_sequence := 0#u64
        last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64 } = .ok (.Ok image) := by
    rw [map_err_ok_of_try hEncM] at hEncM0; exact hEncM0
  obtain ⟨hImg0, hImg2⟩ := encode_master_bytes_0_2 hEncMOk
  obtain ⟨mBytes, emptyT, hmBytes, hEmptyT, hE1, hE2, hE3, hE4, hE5, hE6, hE7, hE8⟩ :=
    genesis_lane_images_24_extract hGenLanes b1 b2 b3 b4 b5 b6 b7 b8 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  have hEmptyInv : TreeFrontierInv24 [] emptyT := incrementalMerkleTree24_empty_inv hEmptyT
  -- 3. Pre-write CPI phase preserves AllPoolLanesAuthentic24 and zeroed-or-non-Pool byte 0 on m, l1..l8
  have hInv0 : AllPoolLanesAuthentic24 p masterKey lanes s0 :=
    allPoolLanesAuthentic_preserved_nonPool hInv hAtom hNoForge
  have hZeroInS0 : ∀ k, ((sCur k).copied_owner = p → (sCur k).copied_data.val[0]? = some 0#u8) →
      (s0 k).copied_owner = p → (s0 k).copied_data.val[0]? ≠ some 65#u8 := by
    intro k hZ hO0 h65
    by_cases hOC : (sCur k).copied_owner = p
    · have hD := (hAtom k hOC).2.1
      rw [hD] at h65
      exact (by decide : (0#u8 : U8) ≠ 65#u8) (Option.some.inj ((hZ hOC).symm.trans h65))
    · have hMem : (65#u8 : U8) ∈ (s0 k).copied_data.val := List.mem_of_getElem? h65
      exact (by decide : (65#u8 : U8) ≠ 0#u8) (hNoForge k hOC hO0 65#u8 hMem)
  -- Helper: track state at any key across the 9 writes using pairwise distinctness
  have hNe01 : m.key ≠ l1.key := hPairNe 0#usize 1#usize m l1 (by decide) (by decide) (by decide) hm hl1
  have hNe02 : m.key ≠ l2.key := hPairNe 0#usize 2#usize m l2 (by decide) (by decide) (by decide) hm hl2
  have hNe03 : m.key ≠ l3.key := hPairNe 0#usize 3#usize m l3 (by decide) (by decide) (by decide) hm hl3
  have hNe04 : m.key ≠ l4.key := hPairNe 0#usize 4#usize m l4 (by decide) (by decide) (by decide) hm hl4
  have hNe05 : m.key ≠ l5.key := hPairNe 0#usize 5#usize m l5 (by decide) (by decide) (by decide) hm hl5
  have hNe06 : m.key ≠ l6.key := hPairNe 0#usize 6#usize m l6 (by decide) (by decide) (by decide) hm hl6
  have hNe07 : m.key ≠ l7.key := hPairNe 0#usize 7#usize m l7 (by decide) (by decide) (by decide) hm hl7
  have hNe08 : m.key ≠ l8.key := hPairNe 0#usize 8#usize m l8 (by decide) (by decide) (by decide) hm hl8
  -- Helper for decoding a freshly written genesis lane account
  have hGenDec : ∀ {sA sB : State} {li : AI} {bi : Array U8 928#usize} {lidU8 : U8},
      WriteAccountDataEffect24 sA sB li 0#usize 928#usize (Array.to_slice bi) →
      (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
        { master := mBytes, lane_id := lidU8, bump := bp, tree := emptyT } = .ok bi) →
      ∀ sl ln, sl.val = (sB li.key).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
      ln.master = mBytes ∧ ln.lane_id = lidU8 ∧ ln.tree = emptyT := by
    intro sA sB li bi lidU8 hW ⟨bp, hE⟩ sl ln hSl hDec
    obtain ⟨h928, _⟩ := lane_decode_size_and_magic hDec
    have hLenA : (sA li.key).copied_data.val.length = 928 := by
      have hL := (write_preserves_owner_and_len hW li.key).2
      rw [← hL, ← congrArg List.length hSl]; exact h928
    have hSlBs : sl.val = bi.val := by
      rw [hSl, hW.2.2.2.2.2.1]; unfold spliceBytes
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, Array.val_to_slice, List.take_zero, List.nil_append,
          List.drop_eq_nil_of_le (by have hp := bi.property; change bi.val.length = 928 at hp; omega),
          List.append_nil]
    exact decode_encode_lane_state_24_eq hE hSlBs hDec
  -- First step w0 (master write: byte 2 = 77 ≠ 80 so m cannot decode as a lane!)
  have hMNotLane : ∀ sl ln, sl.val = (s1 m.key).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl ≠ .ok (.Ok ln) := by
    intro sl ln hSl hDec
    obtain ⟨_, _, h80, _⟩ := lane_decode_size_and_magic hDec
    have h77 : sl.val[2]? = some 77#u8 := by
      rw [hSl, write_sets_byte_of_zero (j := 2) (by decide) w0, Array.val_to_slice]; exact hImg2
    exact (by decide : (80#u8 : U8) ≠ 77#u8) (Option.some.inj (h80.symm.trans h77))
  -- Split on whether this AS2I initializes masterKey or a different pool's master!
  by_cases hSameMaster : plan.expected_master = masterKey
  · -- Case B: expected_master = masterKey (so m.key = masterKey)
    have hMKeyEq : m.key = masterKey := hMKey.trans hSameMaster
    -- Since m.key = masterKey had byte 0 ≠ 65 in s0, contrapositive of hInv0.2.2 forces:
    -- no existing lanes for masterKey in s0 AND lanes = fun _ => []!
    have hNoExisting : ¬ ((∃ k sl ln, (s0 k).copied_owner = p ∧ sl.val = (s0 k).copied_data.val ∧
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) ∧
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master) ∨
      (∃ l : Fin 8, lanes l ≠ [])) := by
      intro hBad
      obtain ⟨hMO, hMB⟩ := hInv0.2.2 hBad
      exact hZeroInS0 m.key hMZ (hMKeyEq ▸ hMO) (hMKeyEq ▸ hMB)
    have hLanesEmpty : ∀ l : Fin 8, lanes l = [] := by
      intro l; by_contra hNe; exact hNoExisting (Or.inr ⟨l, hNe⟩)
    have hNoOldLane : ∀ k sl ln, (s0 k).copied_owner = p → sl.val = (s0 k).copied_data.val →
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master → False :=
      fun k sl ln hO hS hD hM => hNoExisting (Or.inl ⟨k, sl, ln, hO, hS, hD, hM⟩)
    have hMasterOkS9 : (s9 masterKey).copied_owner = p ∧ (s9 masterKey).copied_data.val[0]? = some 65#u8 := by
      rw [← hMKeyEq]
      rw [w8.2.2.2.2.2.2 m.key hNe08, w7.2.2.2.2.2.2 m.key hNe07, w6.2.2.2.2.2.2 m.key hNe06,
          w5.2.2.2.2.2.2 m.key hNe05, w4.2.2.2.2.2.2 m.key hNe04, w3.2.2.2.2.2.2 m.key hNe03,
          w2.2.2.2.2.2.2 m.key hNe02, w1.2.2.2.2.2.2 m.key hNe01]
      exact ⟨(write_preserves_owner_and_len w0 m.key).1.trans hM0Own,
             by rw [write_sets_byte_of_zero (j := 0) (by decide) w0, Array.val_to_slice]; exact hImg0⟩
    -- Classify every Pool-owned lane account for masterKey in s9: must be one of l1..l8!
    have hClassify : ∀ k sl ln, (s9 k).copied_owner = p → sl.val = (s9 k).copied_data.val →
        aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
        AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master →
        ln.tree = emptyT ∧
        ((k = l1.key ∧ ln.lane_id = 0#u8) ∨ (k = l2.key ∧ ln.lane_id = 1#u8) ∨
         (k = l3.key ∧ ln.lane_id = 2#u8) ∨ (k = l4.key ∧ ln.lane_id = 3#u8) ∨
         (k = l5.key ∧ ln.lane_id = 4#u8) ∨ (k = l6.key ∧ ln.lane_id = 5#u8) ∨
         (k = l7.key ∧ ln.lane_id = 6#u8) ∨ (k = l8.key ∧ ln.lane_id = 7#u8)) := by
      intro k sl ln hO hS hD hM
      by_cases hk8 : k = l8.key
      · subst hk8; obtain ⟨_, hId, hTr⟩ := hGenDec w8 hE8 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hId⟩))))))⟩
      rw [w8.2.2.2.2.2.2 k hk8] at hO hS
      by_cases hk7 : k = l7.key
      · subst hk7; obtain ⟨_, hId, hTr⟩ := hGenDec w7 hE7 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hId⟩))))))⟩
      rw [w7.2.2.2.2.2.2 k hk7] at hO hS
      by_cases hk6 : k = l6.key
      · subst hk6; obtain ⟨_, hId, hTr⟩ := hGenDec w6 hE6 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hId⟩)))))⟩
      rw [w6.2.2.2.2.2.2 k hk6] at hO hS
      by_cases hk5 : k = l5.key
      · subst hk5; obtain ⟨_, hId, hTr⟩ := hGenDec w5 hE5 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hId⟩))))⟩
      rw [w5.2.2.2.2.2.2 k hk5] at hO hS
      by_cases hk4 : k = l4.key
      · subst hk4; obtain ⟨_, hId, hTr⟩ := hGenDec w4 hE4 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hId⟩)))⟩
      rw [w4.2.2.2.2.2.2 k hk4] at hO hS
      by_cases hk3 : k = l3.key
      · subst hk3; obtain ⟨_, hId, hTr⟩ := hGenDec w3 hE3 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inr (Or.inl ⟨rfl, hId⟩))⟩
      rw [w3.2.2.2.2.2.2 k hk3] at hO hS
      by_cases hk2 : k = l2.key
      · subst hk2; obtain ⟨_, hId, hTr⟩ := hGenDec w2 hE2 sl ln hS hD
        exact ⟨hTr, Or.inr (Or.inl ⟨rfl, hId⟩)⟩
      rw [w2.2.2.2.2.2.2 k hk2] at hO hS
      by_cases hk1 : k = l1.key
      · subst hk1; obtain ⟨_, hId, hTr⟩ := hGenDec w1 hE1 sl ln hS hD
        exact ⟨hTr, Or.inl ⟨rfl, hId⟩⟩
      rw [w1.2.2.2.2.2.2 k hk1] at hO hS
      by_cases hk0 : k = m.key
      · subst hk0; exact False.elim (hMNotLane sl ln hS hD)
      rw [w0.2.2.2.2.2.2 k hk0] at hO hS
      exact False.elim (hNoOldLane k sl ln hO hS hD hM)
    refine ⟨?_, ?_, fun _ => hMasterOkS9⟩
    · intro k sl ln hO hS hD hM
      obtain ⟨_, _, _, _, _, hLt8⟩ := lane_decode_size_and_magic hD
      obtain ⟨hTr, _⟩ := hClassify k sl ln hO hS hD hM
      refine ⟨hLt8, ?_⟩
      rw [hLanesEmpty ⟨ln.lane_id.val, hLt8⟩, hTr]
      exact hEmptyInv
    · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hIdEq
      obtain ⟨_, hC1⟩ := hClassify k1 sl1 ln1 hO1 hS1 hD1 hM1
      obtain ⟨_, hC2⟩ := hClassify k2 sl2 ln2 hO2 hS2 hD2 hM2
      rcases hC1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hC2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
      try rfl
      all_goals (exfalso; rw [h1, h2] at hIdEq; exact absurd (congrArg UScalar.val hIdEq) (by decide))
  · -- Case A: expected_master ≠ masterKey -> none of m, l1..l8 decode for masterKey or touch masterKey!
    have hMBytesNe : ∀ kBytes, AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok kBytes →
        kBytes ≠ mBytes := by
      intro kBytes hKB hEq
      subst hEq
      obtain ⟨bs1, hTo1, hNew1⟩ := sdk.pubkeyBytes.1 plan.expected_master
      obtain ⟨bs2, hTo2, hNew2⟩ := sdk.pubkeyBytes.1 masterKey
      cases Result.ok_injective (hTo1.symm.trans hmBytes)
      cases Result.ok_injective (hTo2.symm.trans hKB)
      exact hSameMaster (Result.ok_injective (hNew1.symm.trans hNew2))
    have hStepOtherLane : ∀ {sA sB : State} {li : AI} {bi : Array U8 928#usize} {lidU8 : U8},
        AllPoolLanesAuthentic24 p masterKey lanes sA →
        ((sA li.key).copied_owner = p → (sA li.key).copied_data.val[0]? ≠ some 65#u8) →
        WriteAccountDataEffect24 sA sB li 0#usize 928#usize (Array.to_slice bi) →
        (∃ bp, aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.encode
          { master := mBytes, lane_id := lidU8, bump := bp, tree := emptyT } = .ok bi) →
        AllPoolLanesAuthentic24 p masterKey lanes sB := by
      intro sA sB li bi lidU8 hIA hLiZ hW hE
      have hPreOfPost : ∀ k sl ln,
          (sB k).copied_owner = p → sl.val = (sB k).copied_data.val →
          aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
          AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ln.master →
          (sA k).copied_owner = p ∧ sl.val = (sA k).copied_data.val := by
        intro k sl ln hO hS hD hM
        by_cases hk : k = li.key
        · subst hk
          obtain ⟨hM', _, _⟩ := hGenDec hW hE sl ln hS hD
          exact False.elim (hMBytesNe ln.master hM hM')
        · have hSame := hW.2.2.2.2.2.2 k hk
          exact ⟨hSame ▸ hO, by rw [← hSame]; exact hS⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k sl ln hO hS hD hM
        obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD hM
        exact hIA.1 k sl ln hOP hSP hD hM
      · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
        obtain ⟨hOP1, hSP1⟩ := hPreOfPost k1 sl1 ln1 hO1 hS1 hD1 hM1
        obtain ⟨hOP2, hSP2⟩ := hPreOfPost k2 sl2 ln2 hO2 hS2 hD2 hM2
        exact hIA.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hId
      · intro hLHS
        obtain ⟨hMO, hMB⟩ := hIA.2.2 (by
          rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
          · obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD hM
            exact Or.inl ⟨k, sl, ln, hOP, hSP, hD, hM⟩
          · exact Or.inr hNe)
        have hNeM : masterKey ≠ li.key := fun hEq => hLiZ (hEq ▸ hMO) (hEq ▸ hMB)
        rw [hW.2.2.2.2.2.2 masterKey hNeM]; exact ⟨hMO, hMB⟩
    have hMNeMaster : masterKey ≠ m.key := fun hEq => hSameMaster (hMKey.symm.trans hEq.symm)
    have hInv1 : AllPoolLanesAuthentic24 p masterKey lanes s1 :=
      allPoolLanesAuthentic_preserved_nonLane_zeroWrite hInv0 w0 hMNotLane
        (fun _ hMB => by rw [w0.2.2.2.2.2.2 masterKey hMNeMaster]; exact hMB)
    have hZ1 : (s1 l1.key).copied_owner = p → (s1 l1.key).copied_data.val[0]? ≠ some 65#u8 := by
      rw [w0.2.2.2.2.2.2 l1.key hNe01.symm]; exact hZeroInS0 l1.key hL1Z
    have hInv2 := hStepOtherLane hInv1 hZ1 w1 hE1
    have hZ2 : (s2 l2.key).copied_owner = p → (s2 l2.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h12 : l2.key ≠ l1.key := hPairNe 2#usize 1#usize l2 l1 (by decide) (by decide) (by decide) hl2 hl1
      rw [w1.2.2.2.2.2.2 l2.key h12, w0.2.2.2.2.2.2 l2.key hNe02.symm]; exact hZeroInS0 l2.key hL2Z
    have hInv3 := hStepOtherLane hInv2 hZ2 w2 hE2
    have hZ3 : (s3 l3.key).copied_owner = p → (s3 l3.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h32 := hPairNe 3#usize 2#usize l3 l2 (by decide) (by decide) (by decide) hl3 hl2
      have h31 := hPairNe 3#usize 1#usize l3 l1 (by decide) (by decide) (by decide) hl3 hl1
      rw [w2.2.2.2.2.2.2 l3.key h32, w1.2.2.2.2.2.2 l3.key h31, w0.2.2.2.2.2.2 l3.key hNe03.symm]
      exact hZeroInS0 l3.key hL3Z
    have hInv4 := hStepOtherLane hInv3 hZ3 w3 hE3
    have hZ4 : (s4 l4.key).copied_owner = p → (s4 l4.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h43 := hPairNe 4#usize 3#usize l4 l3 (by decide) (by decide) (by decide) hl4 hl3
      have h42 := hPairNe 4#usize 2#usize l4 l2 (by decide) (by decide) (by decide) hl4 hl2
      have h41 := hPairNe 4#usize 1#usize l4 l1 (by decide) (by decide) (by decide) hl4 hl1
      rw [w3.2.2.2.2.2.2 l4.key h43, w2.2.2.2.2.2.2 l4.key h42, w1.2.2.2.2.2.2 l4.key h41,
          w0.2.2.2.2.2.2 l4.key hNe04.symm]
      exact hZeroInS0 l4.key hL4Z
    have hInv5 := hStepOtherLane hInv4 hZ4 w4 hE4
    have hZ5 : (s5 l5.key).copied_owner = p → (s5 l5.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h54 := hPairNe 5#usize 4#usize l5 l4 (by decide) (by decide) (by decide) hl5 hl4
      have h53 := hPairNe 5#usize 3#usize l5 l3 (by decide) (by decide) (by decide) hl5 hl3
      have h52 := hPairNe 5#usize 2#usize l5 l2 (by decide) (by decide) (by decide) hl5 hl2
      have h51 := hPairNe 5#usize 1#usize l5 l1 (by decide) (by decide) (by decide) hl5 hl1
      rw [w4.2.2.2.2.2.2 l5.key h54, w3.2.2.2.2.2.2 l5.key h53, w2.2.2.2.2.2.2 l5.key h52,
          w1.2.2.2.2.2.2 l5.key h51, w0.2.2.2.2.2.2 l5.key hNe05.symm]
      exact hZeroInS0 l5.key hL5Z
    have hInv6 := hStepOtherLane hInv5 hZ5 w5 hE5
    have hZ6 : (s6 l6.key).copied_owner = p → (s6 l6.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h65 := hPairNe 6#usize 5#usize l6 l5 (by decide) (by decide) (by decide) hl6 hl5
      have h64 := hPairNe 6#usize 4#usize l6 l4 (by decide) (by decide) (by decide) hl6 hl4
      have h63 := hPairNe 6#usize 3#usize l6 l3 (by decide) (by decide) (by decide) hl6 hl3
      have h62 := hPairNe 6#usize 2#usize l6 l2 (by decide) (by decide) (by decide) hl6 hl2
      have h61 := hPairNe 6#usize 1#usize l6 l1 (by decide) (by decide) (by decide) hl6 hl1
      rw [w5.2.2.2.2.2.2 l6.key h65, w4.2.2.2.2.2.2 l6.key h64, w3.2.2.2.2.2.2 l6.key h63,
          w2.2.2.2.2.2.2 l6.key h62, w1.2.2.2.2.2.2 l6.key h61, w0.2.2.2.2.2.2 l6.key hNe06.symm]
      exact hZeroInS0 l6.key hL6Z
    have hInv7 := hStepOtherLane hInv6 hZ6 w6 hE6
    have hZ7 : (s7 l7.key).copied_owner = p → (s7 l7.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h76 := hPairNe 7#usize 6#usize l7 l6 (by decide) (by decide) (by decide) hl7 hl6
      have h75 := hPairNe 7#usize 5#usize l7 l5 (by decide) (by decide) (by decide) hl7 hl5
      have h74 := hPairNe 7#usize 4#usize l7 l4 (by decide) (by decide) (by decide) hl7 hl4
      have h73 := hPairNe 7#usize 3#usize l7 l3 (by decide) (by decide) (by decide) hl7 hl3
      have h72 := hPairNe 7#usize 2#usize l7 l2 (by decide) (by decide) (by decide) hl7 hl2
      have h71 := hPairNe 7#usize 1#usize l7 l1 (by decide) (by decide) (by decide) hl7 hl1
      rw [w6.2.2.2.2.2.2 l7.key h76, w5.2.2.2.2.2.2 l7.key h75, w4.2.2.2.2.2.2 l7.key h74,
          w3.2.2.2.2.2.2 l7.key h73, w2.2.2.2.2.2.2 l7.key h72, w1.2.2.2.2.2.2 l7.key h71,
          w0.2.2.2.2.2.2 l7.key hNe07.symm]
      exact hZeroInS0 l7.key hL7Z
    have hInv8 := hStepOtherLane hInv7 hZ7 w7 hE7
    have hZ8 : (s8 l8.key).copied_owner = p → (s8 l8.key).copied_data.val[0]? ≠ some 65#u8 := by
      have h87 := hPairNe 8#usize 7#usize l8 l7 (by decide) (by decide) (by decide) hl8 hl7
      have h86 := hPairNe 8#usize 6#usize l8 l6 (by decide) (by decide) (by decide) hl8 hl6
      have h85 := hPairNe 8#usize 5#usize l8 l5 (by decide) (by decide) (by decide) hl8 hl5
      have h84 := hPairNe 8#usize 4#usize l8 l4 (by decide) (by decide) (by decide) hl8 hl4
      have h83 := hPairNe 8#usize 3#usize l8 l3 (by decide) (by decide) (by decide) hl8 hl3
      have h82 := hPairNe 8#usize 2#usize l8 l2 (by decide) (by decide) (by decide) hl8 hl2
      have h81 := hPairNe 8#usize 1#usize l8 l1 (by decide) (by decide) (by decide) hl8 hl1
      rw [w7.2.2.2.2.2.2 l8.key h87, w6.2.2.2.2.2.2 l8.key h86, w5.2.2.2.2.2.2 l8.key h85,
          w4.2.2.2.2.2.2 l8.key h84, w3.2.2.2.2.2.2 l8.key h83, w2.2.2.2.2.2.2 l8.key h82,
          w1.2.2.2.2.2.2 l8.key h81, w0.2.2.2.2.2.2 l8.key hNe08.symm]
      exact hZeroInS0 l8.key hL8Z
    exact hStepOtherLane hInv8 hZ8 w8 hE8

private theorem allPoolLanesAuthentic_preserved_init
    {p sys cb rb cl masterKey lanes sCur sNext funding} {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hStep : processAtPhysicalW24 p sys spec cb cl sCur sNext (.init funding)) :
    AllPoolLanesAuthentic24 p masterKey lanes sNext := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, laneSlice, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, hAtom, hNoForge, _, _, hM0Own,
        _, w0, _, w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _, w8⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      exact init_write_master_and_lanes_preserves sdk entry hInv h genesis hAtom hNoForge hM0Own
        r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 w0 w1 w2 w3 w4 w5 w6 w7 w8
  | spl token sys' inc sv initial =>
    obtain ⟨hSys, a, ix, top, entry, link⟩ := hStep
    subst hSys
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic ix <;> rw [tag] at link route <;> try exact False.elim link
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, calls⟩ := checkpoint_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h
      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he
    case asq2 =>
      obtain ⟨_, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt', hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ := terminal_calls_exact h
      obtain ⟨he, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt' hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls; cases he
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, laneSlice, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, _, hAtom, hNoForge, _, _, _, hM0Own,
        _, w0, _, w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _, w8⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      exact init_write_master_and_lanes_preserves sdk entry hInv h genesis hAtom hNoForge hM0Own
        r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 w0 w1 w2 w3 w4 w5 w6 w7 w8

private theorem allPoolLanesAuthentic_preserved_ownerData {p masterKey sPre sPost lanes}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sPre)
    (hOD : ∀ k, (sPre k).copied_owner = p →
      (sPost k).copied_owner = p ∧ (sPost k).copied_data = (sPre k).copied_data)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    AllPoolLanesAuthentic24 p masterKey lanes sPost := by
  have hPreOfPost : ∀ k sl ln,
      (sPost k).copied_owner = p → sl.val = (sPost k).copied_data.val →
      aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sl = .ok (.Ok ln) →
      (sPre k).copied_owner = p ∧ sl.val = (sPre k).copied_data.val := by
    intro k sl ln hOwnPost hSl hDec
    by_cases hOwnPre : (sPre k).copied_owner = p
    · exact ⟨hOwnPre, hSl.trans (congrArg (fun v => v.val) (hOD k hOwnPre).2)⟩
    · exact False.elim (lane_decode_zero_false
        (fun b hb => hNoForge k hOwnPre hOwnPost b (hSl ▸ hb)) hDec)
  refine ⟨?_, ?_, ?_⟩
  · intro k sl ln hOwn hSl hDec hM
    obtain ⟨hOwnPre, hSlPre⟩ := hPreOfPost k sl ln hOwn hSl hDec
    exact hInv.1 k sl ln hOwnPre hSlPre hDec hM
  · intro k1 k2 sl1 sl2 ln1 ln2 hO1 hS1 hD1 hM1 hO2 hS2 hD2 hM2 hId
    obtain ⟨hOP1, hSP1⟩ := hPreOfPost k1 sl1 ln1 hO1 hS1 hD1
    obtain ⟨hOP2, hSP2⟩ := hPreOfPost k2 sl2 ln2 hO2 hS2 hD2
    exact hInv.2.1 k1 k2 sl1 sl2 ln1 ln2 hOP1 hSP1 hD1 hM1 hOP2 hSP2 hD2 hM2 hId
  · intro hLHS
    obtain ⟨hMOwn, hMByte0⟩ := hInv.2.2 (by
      rcases hLHS with ⟨k, sl, ln, hO, hS, hD, hM⟩ | hNe
      · obtain ⟨hOP, hSP⟩ := hPreOfPost k sl ln hO hS hD
        exact Or.inl ⟨k, sl, ln, hOP, hSP, hD, hM⟩
      · exact Or.inr hNe)
    obtain ⟨hMOwnPost, hMDataPost⟩ := hOD masterKey hMOwn
    exact ⟨hMOwnPost, by rw [hMDataPost]; exact hMByte0⟩

private theorem ownerData_page_len_or_zero_928 {p sPre sPost k}
    (hLen : (sPre k).copied_data.val.length = 5184)
    (hOD : ∀ k', (sPre k').copied_owner = p →
      (sPost k').copied_owner = p ∧ (sPost k').copied_data = (sPre k').copied_data)
    (hNoForge : NonPoolNoPoolOwnedForgeRow24 p sPre sPost) :
    (sPost k).copied_owner = p →
      (sPost k).copied_data.val.length ≠ 928 ∨ (sPost k).copied_data.val[0]? = some 0#u8 := by
  intro hOwnPost
  by_cases hOwnPre : (sPre k).copied_owner = p
  · left; rw [(hOD k hOwnPre).2]; omega
  · cases hL : (sPost k).copied_data.val with
    | nil => left; simp
    | cons x xs =>
      right
      have hx0 : x = 0#u8 := hNoForge k hOwnPre hOwnPost x (by rw [hL]; exact List.mem_cons_self)
      simp [hx0]

private theorem allPoolLanesAuthentic_preserved_deposit
    {p sys cb rb cl masterKey lanes sCur sNext amt laneId owner val assetId salt}
    {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hDepLink : As2dDepositLink24 spec cb cl masterKey sCur sNext amt laneId owner val assetId salt) :
    AllPoolLanesAuthentic24 p masterKey
      (Function.update lanes laneId
        (lanes laneId ++ [pairLeafCompress24 modelPoseidon24Ops
          (modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt)
          zeroDigest24 false])) sNext := by
  let modelLeaf := pairLeafCompress24 modelPoseidon24Ops
    (modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt) zeroDigest24 false
  obtain ⟨exec, hMasterEq, hLaneId, hAmtVal, hOwnerEq, hAssetEq, hSaltEq, _⟩ := hDepLink
  obtain ⟨_, _, hAmtLt30, _, _⟩ := decode_pair_forest_deposit_w24_bounds exec.decDep
  have hAmtCan : exec.dep.amount.val < P24 := by unfold P24; omega
  have hAssetCan : exec.inputs.master.identity.asset_id.val < P24 :=
    load_deposit_inputs_24_asset_can exec.loadOk
  have hRef := compute_deposit_append_w24_refines_model hAmtCan hAssetCan exec.appendOk
  rw [hLaneId, hAmtVal, hOwnerEq, hAssetEq, hSaltEq] at hRef
  obtain ⟨_, _, _, _, _, _, tree', mBytes', _, _, _, _, _, _, _, _, _, hMasterBytes, hEncLane, hTreeStep⟩ := hRef
  obtain ⟨hMOwn, hMLen, hMB0, hLOwn, ⟨slOld, hSlOldVal, hDecOld⟩, hOldMaster, hOldLaneId⟩ :=
    load_deposit_inputs_24_lane_and_master sdk exec.entry exec.loadOk exec.decDep exec.masterAt exec.laneAt
  rw [hMasterEq] at hMOwn hMLen hMB0 hOldMaster hMasterBytes
  obtain ⟨hltOld, hPreTree⟩ := hInv.1 exec.laneAI.key slOld exec.inputs.lane hLOwn hSlOldVal hDecOld hOldMaster
  have hFinEq : (⟨exec.inputs.lane.lane_id.val, hltOld⟩ : Fin 8) = laneId :=
    Fin.ext (by simp [hOldLaneId, hLaneId])
  rw [hFinEq] at hPreTree
  have hTreeInv' : TreeFrontierInv24 (lanes laneId ++ [modelLeaf]) tree' := (hTreeStep (lanes laneId) hPreTree).1
  have hInvSettled : AllPoolLanesAuthentic24 p masterKey lanes exec.settled :=
    allPoolLanesAuthentic_preserved_ownerData hInv exec.preOwnerData exec.preNoForge
  obtain ⟨hMOwnS, hMDataS⟩ := exec.preOwnerData masterKey hMOwn
  obtain ⟨hLOwnS, hLDataS⟩ := exec.preOwnerData exec.laneAI.key hLOwn
  have hInvU : AllPoolLanesAuthentic24 p masterKey
      (Function.update lanes laneId (lanes laneId ++ [modelLeaf])) exec.u :=
    allPoolLanesAuthentic_preserved_laneUpdate hInvSettled
      hMOwnS (by rw [hMDataS]; exact hMLen) (by rw [hMDataS]; exact hMB0)
      hLOwnS ⟨slOld, by rw [hLDataS]; exact hSlOldVal, hDecOld⟩
      hOldMaster (by rw [hOldLaneId, hLaneId]) hMasterBytes hLaneId
      hEncLane hTreeInv' exec.laneWrite
  obtain ⟨page, len, mode, j, err, hWr, hSameNone, hDpw, hpg⟩ := exec.pgWriteInfo
  obtain ⟨hTwo, hOne, hApp⟩ := deposit_page_write_24_prefix_byte3 hDpw
  refine allPoolLanesAuthentic_preserved_rootPage hInvU exec.pageWrite hTwo hOne (fun rs rb nf hW => ?_)
  obtain ⟨hdr, hModeEq, hRs64⟩ := hApp rs rb nf hW
  subst hModeEq
  have hLenNone : len = none := hSameNone hdr rfl
  subst hLenNone
  have h5184 := write_deposit_accounts_24_samePage_len sdk exec.entry hWr exec.laneAt hDpw hpg
  have hPgS := ownerData_page_len_or_zero_928 h5184 exec.preOwnerData exec.preNoForge
  refine ⟨hRs64, fun hOwnU => ?_⟩
  have hOwnSettled : (exec.settled exec.pgAI.key).copied_owner = p :=
    (write_preserves_owner_and_len exec.laneWrite exec.pgAI.key).1.symm.trans hOwnU
  by_cases hk : exec.pgAI.key = exec.laneAI.key
  · exfalso
    obtain ⟨h928, _⟩ := lane_decode_size_and_magic hDecOld
    have hL928 : (sCur exec.laneAI.key).copied_data.val.length = 928 := by rw [← hSlOldVal]; exact h928
    rw [hk] at h5184; omega
  · rw [exec.laneWrite.2.2.2.2.2.2 exec.pgAI.key hk]
    exact hPgS hOwnSettled

private theorem allPoolLanesAuthentic_preserved_checkpoint
    {p cb cl masterKey lanes sCur sNext}
    (hInv : AllPoolLanesAuthentic24 p masterKey lanes sCur)
    (hCkLink : As2cCheckpointLink24 p cb cl masterKey sCur sNext) :
    AllPoolLanesAuthentic24 p masterKey lanes sNext := by
  obtain ⟨exec, _⟩ := hCkLink
  have hPrep : AllPoolLanesAuthentic24 p masterKey lanes exec.prep :=
    allPoolLanesAuthentic_preserved_nonPool hInv exec.preAtom exec.preNoForge
  obtain ⟨hCkB0, hCkB6⟩ := encode_checkpoint_24_byte0_byte6 exec.encCk
  have hMid : AllPoolLanesAuthentic24 p masterKey lanes exec.mid :=
    allPoolLanesAuthentic_preserved_nonLane_zeroWrite hPrep exec.ckWrite
      (fun sl ln hSl hDec => by
        obtain ⟨_, _, _, _, h76, _⟩ := lane_decode_size_and_magic hDec
        have h67 : sl.val[6]? = some 67#u8 := by
          rw [hSl, write_sets_byte_of_zero (j := 6) (by decide) exec.ckWrite, Array.val_to_slice]; exact hCkB6
        exact (by decide : (76#u8 : U8) ≠ 67#u8) (Option.some.inj (h76.symm.trans h67)))
      (fun _ hMB => by
        by_cases hk : masterKey = exec.ckAI.key
        · subst hk; rw [write_sets_byte_of_zero (j := 0) (by decide) exec.ckWrite, Array.val_to_slice]; exact hCkB0
        · rw [exec.ckWrite.2.2.2.2.2.2 masterKey hk]; exact hMB)
  obtain ⟨m', hMEnc⟩ := exec.masterEnc
  obtain ⟨hMB0, hMB2⟩ := encode_master_bytes_0_2 hMEnc
  exact allPoolLanesAuthentic_preserved_nonLane_zeroWrite hMid exec.masterWrite
    (fun sl ln hSl hDec => by
      obtain ⟨_, _, h80, _⟩ := lane_decode_size_and_magic hDec
      have h77 : sl.val[2]? = some 77#u8 := by
        rw [hSl, write_sets_byte_of_zero (j := 2) (by decide) exec.masterWrite, Array.val_to_slice]; exact hMB2
      exact (by decide : (80#u8 : U8) ≠ 77#u8) (Option.some.inj (h80.symm.trans h77)))
    (fun _ hMB => by
      by_cases hk : masterKey = exec.mAI.key
      · subst hk; rw [write_sets_byte_of_zero (j := 0) (by decide) exec.masterWrite, Array.val_to_slice]; exact hMB0
      · rw [exec.masterWrite.2.2.2.2.2.2 masterKey hk]; exact hMB)

/-- `terminalPairLeaf24` on `publicPaymentOfValidated u s hVal` equals `some (statementPairLeaf24 s)`. -/
theorem terminalPairLeaf24_publicPaymentOfValidated (u : V2.Sound.IOP.Payment.Public)
    (s : V2.Sound.IOP.Payment.Statement)
    (hVal : V2.Sound.IOP.Payment.validate u = some s) :
    terminalPairLeaf24 modelPoseidon24Ops (publicPaymentOfValidated u s hVal) =
      some (statementPairLeaf24 s) := by
  cases hT : s.transfer <;>
    simp [terminalPairLeaf24, publicPaymentOfValidated, statementPairLeaf24, hT]

/-- Executed verifier-CPI authorisation for an `ASQ2` spend step: binds every forwarded
verifier CPI call satisfying `Asq2VerifierCpiRow24` (adopted 23 Dec 2026) directly to
`E.matchesCall sSample c i` and `c.recorded (E.trace sSample)`. Immediately implies
`E.authorised sSample q i` via `asq2_return_data_attribution`. -/
def Asq2ExecutedCallAuth24 {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (sSample : Sample R h Q)
    (sCur sNext : State) (q : Query) (i : Fin k) : Prop :=
  q ∈ E.spends sSample ∧ AcceptedW24 E.pool.pid q ∧
  ∀ (exec : Asq2Execution24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q)
    (verifier : AI) (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (vec : alloc.vec.Vec U8) (c : Call),
    Slice.index_usize exec.a exec.layout.verifier_index = .ok verifier →
    Forwarded exec.a exec.layout accounts →
    ForwardedLaneBorrowAgree24 exec.a accounts →
    AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts q.data = .ok (.Ok vec) →
    alloc.vec.Vec.deref vec = q.ret →
    VerifiedAt c verifier.key accounts q.data vec →
    c.actual →
    E.matchesCall sSample c i ∧ c.recorded (E.trace sSample)

theorem authorised_of_asq2ExecutedCallAuth24 {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {sSample : Sample R h Q}
    {sCur sNext : State} {q : Query} {i : Fin k}
    (exec : Asq2Execution24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q)
    (hAuthExec : Asq2ExecutedCallAuth24 E sSample sCur sNext q i) :
    E.authorised sSample q i := by
  obtain ⟨hMem, hAcc, hCall⟩ := hAuthExec
  obtain ⟨verifier, accounts, vec, hVerIdx, hFwd, hLaneAgree, hRun, _, hDeref⟩ :=
    asq2_return_data_attribution exec.cpiRow exec.verCpi
  have hVerif := V2.Funds5P.Pin5VerifierCpi.pin5_process_w24_sound verifier.key accounts q.data vec hRun
  obtain ⟨c, hVerAt, hAct⟩ := call_of_verified hVerif
  obtain ⟨hMt, hRec⟩ := hCall exec verifier accounts vec c hVerIdx hFwd hLaneAgree hRun hDeref hVerAt hAct
  exact ⟨hMem, hAcc, c, ⟨verifier.key, accounts, vec, hRun, hDeref, hVerAt⟩, hAct, hMt, hRec⟩

private theorem allPoolLanesAuthentic_preserved_spend {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {masterKey : PK} {sSample : Sample R h Q}
    {sCur sNext : State} {lanes : Fin 8 → List Digest24} {q : Query} {i : Fin k} {laneId : Fin 8}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hInv : AllPoolLanesAuthentic24 E.pool.pid masterKey lanes sCur)
    (exec : Asq2Execution24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q)
    (hMasterEq : q.master = masterKey)
    (hLaneId : exec.lane.lane_id.val = laneId.val)
    (hAuthExec : Asq2ExecutedCallAuth24 E sSample sCur sNext q i)
    (hVal : V2.Sound.IOP.Payment.validate (E.offer sSample i).pay =
      some (E.offer sSample i).pay.toStatement)
    (hExt : ∃ w, E.extracted sSample i w) :
    AllPoolLanesAuthentic24 E.pool.pid masterKey
      (match terminalPairLeaf24 modelPoseidon24Ops
          (publicPaymentOfValidated (E.offer sSample i).pay _ hVal) with
       | some lf => Function.update lanes laneId (lanes laneId ++ [lf])
       | none => lanes) sNext := by
  rw [terminalPairLeaf24_publicPaymentOfValidated]
  dsimp only
  obtain ⟨w, hW⟩ := hExt
  obtain ⟨_, _, _, _, _, hAir, _⟩ := hW
  have hMEqAI : exec.masterAI.key = masterKey := exec.masterEq.trans hMasterEq
  have hLaneMaster : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok exec.lane.master :=
    hMEqAI ▸ exec.laneMasterBytesEq
  obtain ⟨hltOld, hPreTree⟩ :=
    hInv.1 exec.laneAI.key exec.sLane exec.lane exec.laneOwned exec.laneSliceVal exec.laneDec hLaneMaster
  have hFinEq : (⟨exec.lane.lane_id.val, hltOld⟩ : Fin 8) = laneId := Fin.ext hLaneId
  rw [hFinEq] at hPreTree
  obtain ⟨res, hResDec, hPostTree, _⟩ :=
    verify_return_data_w24_preserves_frontier
      exec.verifyRet exec.cpiRow exec.verCpi
      exec.laneAt exec.laneBorrow exec.laneDeref exec.laneDec
      (E.offer sSample i).pay (E.offer sSample i).pay.toStatement w
      hVal hAir.1 (lanes laneId) hPreTree
      (fun verifier accounts vec c hVerIdx hFwd hLaneAgree hRun hDeref hVerAt hAct =>
        (hAuthExec.2.2 exec verifier accounts vec c hVerIdx hFwd hLaneAgree hRun hDeref hVerAt hAct).1.1.2.2)
  obtain ⟨res', _, _, _, masterBytes, hResDec', _, _, _, _, _, _, _, _, hMasterBytes, hEncLane⟩ :=
    verify_return_data_w24_refines_model exec.verifyRet
  cases core.result.Result.Ok.inj (Result.ok_injective (hResDec'.symm.trans hResDec))
  rw [hMasterEq] at hMasterBytes
  obtain ⟨mSl, hMSlVal, hMDec⟩ := exec.masterDecoded
  obtain ⟨hM384, hMB0⟩ := decode_master_size_and_byte0 hMDec
  have hMOwn : (sCur masterKey).copied_owner = E.pool.pid := hMEqAI ▸ exec.masterOwned
  have hMLen : (sCur masterKey).copied_data.val.length = 384 := by
    rw [← hMEqAI, ← hMSlVal]; exact hM384
  have hMByte0 : (sCur masterKey).copied_data.val[0]? = some 65#u8 := by
    rw [← hMEqAI, ← hMSlVal]; exact hMB0
  have hInvSettled : AllPoolLanesAuthentic24 E.pool.pid masterKey lanes exec.settled :=
    allPoolLanesAuthentic_preserved_ownerData hInv exec.preOwnerData exec.preNoForge
  obtain ⟨hMOwnS, hMDataS⟩ := exec.preOwnerData masterKey hMOwn
  obtain ⟨hLOwnS, hLDataS⟩ := exec.preOwnerData exec.laneAI.key exec.laneOwned
  have hInvU : AllPoolLanesAuthentic24 E.pool.pid masterKey
      (Function.update lanes laneId (lanes laneId ++ [statementPairLeaf24 (E.offer sSample i).pay.toStatement]))
      exec.u :=
    allPoolLanesAuthentic_preserved_laneUpdate hInvSettled
      hMOwnS (by rw [hMDataS]; exact hMLen) (by rw [hMDataS]; exact hMByte0)
      hLOwnS ⟨exec.sLane, by rw [hLDataS]; exact exec.laneSliceVal, exec.laneDec⟩
      hLaneMaster hLaneId hMasterBytes (by rw [← exec.laneIdEq]; exact hLaneId)
      hEncLane hPostTree exec.laneWrite
  obtain ⟨oldRoot, mode, nfB, mIdx, cLen, j, err, hWrite, hTpw, hpg⟩ := exec.pgWriteInfo
  obtain ⟨hTwo, hOne, hApp⟩ := terminal_page_write_24_prefix_byte3 hTpw
  have hInvR : AllPoolLanesAuthentic24 E.pool.pid masterKey
      (Function.update lanes laneId (lanes laneId ++ [statementPairLeaf24 (E.offer sSample i).pay.toStatement]))
      exec.rSt := by
    refine allPoolLanesAuthentic_preserved_rootPage hInvU exec.pageWrite hTwo hOne (fun rs rb nf' hW => ?_)
    have h5184 := write_terminal_state_w24_page_len sdk exec.entry hWrite exec.laneAt hTpw hpg
    have hPgS := ownerData_page_len_or_zero_928 h5184 exec.preOwnerData exec.preNoForge
    refine ⟨hApp rs rb nf' hW, fun hOwnU => ?_⟩
    have hOwnSettled : (exec.settled exec.pgAI.key).copied_owner = E.pool.pid :=
      (write_preserves_owner_and_len exec.laneWrite exec.pgAI.key).1.symm.trans hOwnU
    by_cases hk : exec.pgAI.key = exec.laneAI.key
    · exfalso
      obtain ⟨h928, _⟩ := lane_decode_size_and_magic exec.laneDec
      have hL928 : (sCur exec.laneAI.key).copied_data.val.length = 928 := by
        rw [← exec.laneSliceVal]; exact h928
      rw [hk] at h5184; omega
    · rw [exec.laneWrite.2.2.2.2.2.2 exec.pgAI.key hk]
      exact hPgS hOwnSettled
  have hMasterLenR : (exec.rSt masterKey).copied_data.val.length = 384 := by
    have hLenPw : (exec.rSt masterKey).copied_data.val.length = (exec.u masterKey).copied_data.val.length := by
      have hPw := exec.pageWrite
      cases hWp : exec.wPage with
      | TwoRootPrefix _ =>
        rw [hWp] at hPw; exact (write_preserves_owner_and_len hPw masterKey).2
      | OneRootPrefix _ =>
        rw [hWp] at hPw; exact (write_preserves_owner_and_len hPw masterKey).2
      | AppendOne _ _ _ =>
        rw [hWp] at hPw
        obtain ⟨sM, hW1, hW2⟩ := hPw
        exact (write_preserves_owner_and_len hW2 masterKey).2.trans (write_preserves_owner_and_len hW1 masterKey).2
    rw [hLenPw, (write_preserves_owner_and_len exec.laneWrite masterKey).2, hMDataS]
    exact hMLen
  have hMarkNeMaster : masterKey ≠ exec.markAI.key := by
    have hMark48 := exec.markLen
    intro hEq; rw [hEq] at hMasterLenR; omega
  exact allPoolLanesAuthentic_preserved_nonLane_zeroWrite hInvR exec.markWrite
    (fun sl ln hSl hDec => by
      obtain ⟨h928, _⟩ := lane_decode_size_and_magic hDec
      have hLen48 : (sNext exec.markAI.key).copied_data.val.length = 48 :=
        (write_preserves_owner_and_len exec.markWrite exec.markAI.key).2.trans exec.markLen
      have : sl.val.length = 48 := by rw [hSl]; exact hLen48
      omega)
    (fun _ hMB => by rw [exec.markWrite.2.2.2.2.2.2 masterKey hMarkNeMaster]; exact hMB)

/-- Append two `PhysicalHistoryW24` segments sequentially. -/
theorem PhysicalHistoryW24.append {p sys cb cl s t u es1 es2} {spec : VaultCustodySpec p}
    (h1 : PhysicalHistoryW24 p sys spec cb cl s t es1)
    (h2 : PhysicalHistoryW24 p sys spec cb cl t u es2) :
    PhysicalHistoryW24 p sys spec cb cl s u (es1 ++ es2) := by
  induction h1 with
  | nil _ => exact h2
  | poolRoot hStep _ ih => exact .poolRoot hStep (ih h2)
  | nonPool hAtom hNoForge hSpl _ ih => exact .nonPool hAtom hNoForge hSpl (ih h2)
  | fees hRow hNv _ ih => exact .fees hRow hNv (ih h2)
  | rollback hRow hNv _ ih => exact .rollback hRow hNv (ih h2)

/-- Derived witness map indexing `extractSpendWitness` by each terminal event's offer slot. -/
def derivedExtW {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (s : Sample R h Q)
    (offers : Nat → Option (Fin k)) (idx : Nat) : Option SpendWitness24 :=
  match offers idx with
  | some i => extractSpendWitness E s i
  | none => none

/-- **Pool-Authenticated Chronological Execution (`AuthenticatedHistoryW24`)**:
executes `processAtPhysicalW24` (with derived vault invariant, SPL mint-decimals preservation,
cross-transaction checkpoint provenance, and cross-transaction lane persistence from `SPL-R1`..`SPL-R5`,
`UnseededWritableFrameRow24`, the 23 Dec adopted `NonPoolNoPoolOwnedForgeRow24`,
`NonPoolSplMintDecimalsRow24`, and `Asq2VerifierCpiRow24`), interleaved non-Pool roots,
fee preprocessing, and rollbacks, while binding every `.deposit`, `.checkpoint`, and `.spend`
step directly to its executed Pool account reads and `WriteAccountDataEffect24` writes
(`As2dDepositLink24`, `As2cCheckpointLink24`, `Asq2SpendLink24`):

- `.nil` starts from a genesis base state `sInit` with `NoPoolCheckpointsAt24 E.pool.pid sInit`
  and `EmptyPoolLanesAt24 E.pool.pid masterKey sInit` (matching `cks = []` and `lanes = fun _ => []`).
- `.deposit` binds `(masterKey, laneId, owner, val, assetId, salt)` to the decoded `AS2D`
  instruction and the 928-byte `WriteAccountDataEffect24` of `inputs.next_lane_image` to `a[1]`.
- `.checkpoint` binds ONLY `masterKey` (`exec.mAI.key = masterKey`, ZERO `CheckpointLanesRootMatch24`
  premise): `authBridgeInv_of_authenticated` derives `CheckpointLanesRootMatch24` from the
  inductive `AllPoolLanesAuthentic24` invariant and derives
  `DigestM31Match exec.ck.global_root (forestGlobalRoot ... lanes)`.
- `.spend` takes `Asq2SpendLink24` and `Asq2ExecutedCallAuth24` (NO `CheckpointProvenance24`,
  NO `CheckpointLanesRootMatch24`, and NO `SplMintDecimalsAt24` premise):
  `authBridgeInv_of_authenticated` derives `CheckpointProvenance24` from `AllPoolCheckpointsAuthentic24`,
  derives `q.master = masterKey`, preserves `AllPoolLanesAuthentic24` via the unconditional
  `verify_return_data_w24_preserves_frontier` (using adopted `Asq2VerifierCpiRow24`), derives
  `SplMintDecimalsAt24` and `PoolSpendScaleMatch`, and derives `pub.anchorRoot = forestGlobalRoot ... ck`.

Does NOT assume `OrderedLedgerBridge` (`incomingEq`, `outgoingEq`, `nullifierInjective`,
`authenticAnchors`, or `spendValid`); all five are proved in `orderedLedgerBridge_of_authenticated`
from Pool execution and verifier extraction (`E.extracted`, `D1AirRelation`, `readRows_valid`). -/
inductive AuthenticatedHistoryW24 {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (spec : VaultCustodySpec E.pool.pid)
    (masterKey : PK) (sSample : Sample R h Q) (sInit : State) :
    State → (Fin 8 → List Digest24) → List (Fin 8 → List Digest24) →
    List Event → List LedgerEvent24 → (Nat → Option (Fin k)) → Prop where
  | nil :
      NoPoolCheckpointsAt24 E.pool.pid sInit →
      EmptyPoolLanesAt24 E.pool.pid masterKey sInit →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sInit (fun _ => []) [] [] [] (fun _ => none)
  | init {sCur sNext lanes cks es events offers funding} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.init funding) →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext lanes cks (es ++ [.init funding]) events offers
  | deposit {sCur sNext lanes cks es events offers amt laneId owner val assetId salt} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.deposit amt) →
      As2dDepositLink24 spec E.pool.cb E.pool.cl masterKey sCur sNext amt laneId owner val assetId salt →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext
        (Function.update lanes laneId
          (lanes laneId ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt)
            zeroDigest24 false]))
        cks
        (es ++ [.deposit amt])
        (events ++ [.deposit laneId owner val assetId salt])
        offers
  | checkpoint {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext .checkpoint →
      As2cCheckpointLink24 E.pool.pid E.pool.cb E.pool.cl masterKey sCur sNext →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext lanes (cks ++ [lanes])
        (es ++ [.checkpoint]) (events ++ [.checkpoint lanes]) offers
  | spend {sCur sNext lanes cks es events offers q i laneId} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.spend q) →
      Asq2SpendLink24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q laneId →
      Asq2ExecutedCallAuth24 E sSample sCur sNext q i →
      (hVal : V2.Sound.IOP.Payment.validate (E.offer sSample i).pay =
        some (E.offer sSample i).pay.toStatement) →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext
        (match terminalPairLeaf24 modelPoseidon24Ops
            (publicPaymentOfValidated (E.offer sSample i).pay _ hVal) with
         | some lf => Function.update lanes laneId (lanes laneId ++ [lf])
         | none => lanes)
        cks
        (es ++ [.spend q])
        (events ++ [.terminal laneId (publicPaymentOfValidated (E.offer sSample i).pay _ hVal)])
        (fun idx => if idx = events.length then some i else offers idx)
  | nonPool {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      AtomPoolOwnerWriteRow24 E.pool.pid sCur sNext →
      NonPoolNoPoolOwnedForgeRow24 E.pool.pid sCur sNext →
      (match spec with
       | .native _ => True
       | .spl token system incinerator sv initial =>
           SplR4_NonPoolSplTokenCustody24 E.pool.pid token system incinerator sv initial sCur sNext ∧
           NonPoolSplMintDecimalsRow24 token sv sCur sNext) →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers
  | fees {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      PreprocessFeePayerOwnerRow24 E.pool.sys sCur sNext →
      (spec.toVault.native = true → (sCur spec.toVault.key).copied_owner ≠ E.pool.sys) →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers
  | rollback {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      FailedTransactionRollbackRow24 E.pool.sys sCur sNext →
      (spec.toVault.native = true → (sCur spec.toVault.key).copied_owner ≠ E.pool.sys) →
      AuthenticatedHistoryW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers

/-- Every `AuthenticatedHistoryW24` projects directly to `PhysicalHistoryW24`. -/
theorem AuthenticatedHistoryW24.toPhysicalHistoryW24 {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (hHist : AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers) :
    PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl sInit sFinal es := by
  induction hHist with
  | nil _ _ => exact .nil sInit
  | init _ hStep ih => exact PhysicalHistoryW24.append ih (.poolRoot hStep (.nil _))
  | deposit _ hStep _ ih => exact PhysicalHistoryW24.append ih (.poolRoot hStep (.nil _))
  | checkpoint _ hStep _ ih => exact PhysicalHistoryW24.append ih (.poolRoot hStep (.nil _))
  | spend _ hStep _ _ _ ih => exact PhysicalHistoryW24.append ih (.poolRoot hStep (.nil _))
  | @nonPool _ _ _ _ esCur _ _ _ hAtom hNoForge hSpl ih =>
    rw [← List.append_nil esCur]
    cases spec with
    | native vaultKey => exact PhysicalHistoryW24.append ih (.nonPool hAtom hNoForge trivial (.nil _))
    | spl token system incinerator sv initial =>
      exact PhysicalHistoryW24.append ih (.nonPool hAtom hNoForge hSpl (.nil _))
  | @fees _ _ _ _ esCur _ _ _ hRow hNv ih =>
    rw [← List.append_nil esCur]
    exact PhysicalHistoryW24.append ih (.fees hRow hNv (.nil _))
  | @rollback _ _ _ _ esCur _ _ _ hRow hNv ih =>
    rw [← List.append_nil esCur]
    exact PhysicalHistoryW24.append ih (.rollback hRow hNv (.nil _))

private theorem totalDeposited24_append (a b : List LedgerEvent24) :
    totalDeposited24 (a ++ b) = totalDeposited24 a + totalDeposited24 b := by
  induction a with
  | nil => simp [totalDeposited24]
  | cons x xs ih =>
    cases x <;> simp [totalDeposited24, Nat.add_assoc, *]

private theorem totalWithdrawn24_append (a b : List LedgerEvent24) :
    totalWithdrawn24 (a ++ b) = totalWithdrawn24 a + totalWithdrawn24 b := by
  induction a with
  | nil => simp [totalWithdrawn24]
  | cons x xs ih =>
    cases x <;> simp [totalWithdrawn24, Nat.add_assoc, *]

private theorem totalFees24_append (a b : List LedgerEvent24) :
    totalFees24 (a ++ b) = totalFees24 a + totalFees24 b := by
  induction a with
  | nil => simp [totalFees24]
  | cons x xs ih =>
    cases x <;> simp [totalFees24, Nat.add_assoc, *]

private theorem ledgerNullifiers24_append (a b : List LedgerEvent24) :
    ledgerNullifiers24 (a ++ b) = ledgerNullifiers24 a ++ ledgerNullifiers24 b := by
  unfold ledgerNullifiers24
  exact List.filterMap_append

/-- Internal inductive invariant for deriving all five fields of `OrderedLedgerBridge`,
cross-transaction `AllPoolCheckpointsAuthentic24`, and cross-transaction `AllPoolLanesAuthentic24`
from `AuthenticatedHistoryW24` + verifier extraction (`E.extracted`, `D1AirRelation`). -/
private structure AuthBridgeInv {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (spec : VaultCustodySpec E.pool.pid)
    (masterKey : PK) (sSample : Sample R h Q) (sCur : State)
    (lanes : Fin 8 → List Digest24) (cks : List (Fin 8 → List Digest24))
    (es : List Event) (events : List LedgerEvent24) (offers : Nat → Option (Fin k)) : Prop where
  ckAuth : AllPoolCheckpointsAuthentic24 E.pool.pid masterKey cks sCur
  laneAuth : AllPoolLanesAuthentic24 E.pool.pid masterKey lanes sCur
  ckMatch : ∀ ck ∈ cks, ∃ (sA sB : State)
    (exec : As2cExecution24 E.pool.pid E.pool.cb E.pool.cl sA sB),
    exec.mAI.key = masterKey ∧
    CheckpointLanesRootMatch24 sA exec.lanesSlice ck ∧
    V2.Refine.OnlineProof.DigestM31Match exec.ck.global_root
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck)
  incomingEq : (es.map incoming).sum = (es.map reserve).sum + totalDeposited24 events * spec.unitScale
  outgoingEq : (es.map outgoing).sum = (totalWithdrawn24 events + totalFees24 events) * spec.unitScale
  spendPairs :
    ∃ (pairs : List (Query × PublicPayment24)),
      pairs.map Prod.fst = logOf es ∧
      pairs.map (fun qp => qp.2.nullifier) = ledgerNullifiers24 events ∧
      ∀ qp ∈ pairs,
        qp.1.master = masterKey ∧
        ∃ (i : Fin k) (hVal : V2.Sound.IOP.Payment.validate (E.offer sSample i).pay =
            some (E.offer sSample i).pay.toStatement),
          E.authorised sSample qp.1 i ∧ PoolSpendScaleMatch spec qp.1 ∧
          qp.2 = publicPaymentOfValidated (E.offer sSample i).pay _ hVal
  laneLeavesProv :
    ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ lanes l →
      ∃ (eIdx : Nat) (he : eIdx < events.length),
        (events[eIdx]'he).pairLeaf modelPoseidon24Ops = some leaf
  ckProv :
    ∀ ck ∈ cks,
      ∃ (cIdx : Nat) (hc : cIdx < events.length),
        events[cIdx]'hc = .checkpoint ck ∧
        ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ ck l →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            (events[eIdx]'(Nat.lt_trans he hc)).pairLeaf modelPoseidon24Ops = some leaf
  authenticAnchors :
    ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : PublicPayment24),
      events[i]'hi = .terminal laneId pub →
      ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
        events[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
        pub.anchorRoot = forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 laneLeaves ∧
        ∀ (l : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves l →
          ∃ (eIdx : Nat) (he : eIdx < cIdx),
            (events[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf modelPoseidon24Ops = some leaf
  terminalOffers :
    ∀ (idx : Nat) (hi : idx < events.length) (laneId : Fin 8) (pub : PublicPayment24),
      events[idx]'hi = .terminal laneId pub →
      ∃ (q : Query) (i : Fin k) (hVal : V2.Sound.IOP.Payment.validate (E.offer sSample i).pay =
          some (E.offer sSample i).pay.toStatement),
        q ∈ logOf es ∧ offers idx = some i ∧ E.authorised sSample q i ∧
        pub = publicPaymentOfValidated (E.offer sSample i).pay _ hVal

private theorem authBridgeInv_of_authenticated {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant sInit)
    (hHist : AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers)
    (hExtract : ∀ q ∈ logOf es, ∀ i, E.authorised sSample q i → ∃ w, E.extracted sSample i w) :
    AuthBridgeInv E spec masterKey sSample sFinal lanes cks es events offers := by
  induction hHist with
  | nil hNoCk hEmptyLanes =>
    exact
      { ckAuth := allPoolCheckpointsAuthentic_of_noPoolCheckpoints hNoCk
        laneAuth := hEmptyLanes
        ckMatch := fun _ h => False.elim (List.not_mem_nil h)
        incomingEq := by simp [totalDeposited24]
        outgoingEq := by simp [totalWithdrawn24, totalFees24]
        spendPairs := ⟨[], rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
        laneLeavesProv := fun _ _ h => False.elim (List.not_mem_nil h)
        ckProv := fun _ h => False.elim (List.not_mem_nil h)
        authenticAnchors := fun _ hi => by simp at hi
        terminalOffers := fun _ hi => by simp at hi }
  | @init sCur sNext lanes cks es events offers funding _ hStep ih =>
    have hLog : logOf (es ++ [.init funding]) = logOf es := by
      simp [logOf, queries]
    have ih' := ih (fun q hq => hExtract q (by rw [hLog]; exact hq))
    refine
      { ckAuth := allPoolCheckpointsAuthentic_preserved_init ih'.ckAuth hStep
        laneAuth := allPoolLanesAuthentic_preserved_init sdk ih'.laneAuth hStep
        ckMatch := ih'.ckMatch
        incomingEq := by
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            incoming, reserve]
          have := ih'.incomingEq; omega
        outgoingEq := by
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            outgoing, Nat.add_zero]
          exact ih'.outgoingEq
        spendPairs := by rw [hLog]; exact ih'.spendPairs
        laneLeavesProv := ih'.laneLeavesProv
        ckProv := ih'.ckProv
        authenticAnchors := ih'.authenticAnchors
        terminalOffers := fun idx hi l p he => by
          rw [hLog]; exact ih'.terminalOffers idx hi l p he }
  | @deposit sCur sNext lanes cks es events offers amt laneId owner val assetId salt _ hStep hDepLink ih =>
    have hLog : logOf (es ++ [.deposit amt]) = logOf es := by simp [logOf, queries]
    have ih' := ih (fun q hq => hExtract q (by rw [hLog]; exact hq))
    have hAmt : amt = val.val * spec.unitScale := by
      obtain ⟨_, _, _, _, _, _, _, h⟩ := hDepLink; exact h
    refine
      { ckAuth := allPoolCheckpointsAuthentic_preserved_deposit sdk ih'.ckAuth hStep
        laneAuth := allPoolLanesAuthentic_preserved_deposit sdk ih'.laneAuth hDepLink
        ckMatch := ih'.ckMatch
        incomingEq := by
          rw [totalDeposited24_append]
          have hTd : totalDeposited24 [.deposit laneId owner val assetId salt] = val.val := rfl
          rw [hTd]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            incoming, reserve, Nat.add_zero]
          have := ih'.incomingEq
          rw [Nat.add_mul, hAmt]
          omega
        outgoingEq := by
          rw [totalWithdrawn24_append, totalFees24_append]
          have hTw : totalWithdrawn24 [.deposit laneId owner val assetId salt] = 0 := rfl
          have hTf : totalFees24 [.deposit laneId owner val assetId salt] = 0 := rfl
          rw [hTw, hTf]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            outgoing, Nat.add_zero]
          exact ih'.outgoingEq
        spendPairs := by
          have hNil : ledgerNullifiers24 [.deposit laneId owner val assetId salt] = [] := rfl
          rw [hLog, ledgerNullifiers24_append, hNil, List.append_nil]
          exact ih'.spendPairs
        laneLeavesProv := fun l leaf hMem => by
          by_cases hL : l = laneId
          · subst hL
            rw [Function.update_self, List.mem_append, List.mem_singleton] at hMem
            rcases hMem with hOld | rfl
            · obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hOld
              refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
              rw [List.getElem_append_left he]; exact hLeaf
            · refine ⟨events.length, by simp, ?_⟩
              simp [LedgerEvent24.pairLeaf]
          · rw [Function.update_of_ne hL] at hMem
            obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hMem
            refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
            rw [List.getElem_append_left he]; exact hLeaf
        ckProv := fun ck hCk => by
          obtain ⟨cIdx, hc, hAt, hLeaves⟩ := ih'.ckProv ck hCk
          refine ⟨cIdx, Nat.lt_trans hc (by simp), ?_, ?_⟩
          · rw [List.getElem_append_left hc]; exact hAt
          · intro l leaf hMem
            obtain ⟨eIdx, he, hLeaf⟩ := hLeaves l leaf hMem
            refine ⟨eIdx, he, ?_⟩
            rw [List.getElem_append_left (Nat.lt_trans he hc)]; exact hLeaf
        authenticAnchors := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            obtain ⟨cIdx, hc, ll, hCkAt, hRoot, hLeaves⟩ := ih'.authenticAnchors idx hLt l p hAt
            refine ⟨cIdx, hc, ll, ?_, hRoot, ?_⟩
            · rw [List.getElem_append_left (Nat.lt_trans hc hLt)]; exact hCkAt
            · intro l' lf' hMem'
              obtain ⟨eIdx, he, hLf⟩ := hLeaves l' lf' hMem'
              refine ⟨eIdx, he, ?_⟩
              rw [List.getElem_append_left (Nat.lt_trans he (Nat.lt_trans hc hLt))]; exact hLf
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp at hAt
        terminalOffers := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            rw [hLog]
            exact ih'.terminalOffers idx hLt l p hAt
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp at hAt }
  | @checkpoint sCur sNext lanes cks es events offers _ _ hCkLink ih =>
    have hLog : logOf (es ++ [.checkpoint]) = logOf es := by simp [logOf, queries]
    have ih' := ih (fun q hq => hExtract q (by rw [hLog]; exact hq))
    obtain ⟨execCk, hMasterCk, hLanesCk, hRootCk⟩ :=
      as2c_checkpoint_link_global_root_matches sdk ih'.laneAuth hCkLink
    refine
      { ckAuth := allPoolCheckpointsAuthentic_preserved_checkpoint sdk ih'.ckAuth ih'.laneAuth hCkLink
        laneAuth := allPoolLanesAuthentic_preserved_checkpoint ih'.laneAuth hCkLink
        ckMatch := fun ck hMem => by
          rw [List.mem_append, List.mem_singleton] at hMem
          rcases hMem with hOld | rfl
          · exact ih'.ckMatch ck hOld
          · exact ⟨sCur, sNext, execCk, hMasterCk, hLanesCk, hRootCk⟩
        incomingEq := by
          rw [totalDeposited24_append]
          have hTd : totalDeposited24 [.checkpoint lanes] = 0 := rfl
          rw [hTd]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            incoming, reserve, Nat.add_zero]
          exact ih'.incomingEq
        outgoingEq := by
          rw [totalWithdrawn24_append, totalFees24_append]
          have hTw : totalWithdrawn24 [.checkpoint lanes] = 0 := rfl
          have hTf : totalFees24 [.checkpoint lanes] = 0 := rfl
          rw [hTw, hTf]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            outgoing, Nat.add_zero]
          exact ih'.outgoingEq
        spendPairs := by
          have hNil : ledgerNullifiers24 [.checkpoint lanes] = [] := rfl
          rw [hLog, ledgerNullifiers24_append, hNil, List.append_nil]
          exact ih'.spendPairs
        laneLeavesProv := fun l leaf hMem => by
          obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hMem
          refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
          rw [List.getElem_append_left he]; exact hLeaf
        ckProv := fun ck hCk => by
          rw [List.mem_append, List.mem_singleton] at hCk
          rcases hCk with hOld | rfl
          · obtain ⟨cIdx, hc, hAt, hLeaves⟩ := ih'.ckProv ck hOld
            refine ⟨cIdx, Nat.lt_trans hc (by simp), ?_, ?_⟩
            · rw [List.getElem_append_left hc]; exact hAt
            · intro l leaf hMem
              obtain ⟨eIdx, he, hLeaf⟩ := hLeaves l leaf hMem
              refine ⟨eIdx, he, ?_⟩
              rw [List.getElem_append_left (Nat.lt_trans he hc)]; exact hLeaf
          · refine ⟨events.length, by simp, by simp, ?_⟩
            intro l leaf hMem
            obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hMem
            refine ⟨eIdx, he, ?_⟩
            rw [List.getElem_append_left he]; exact hLeaf
        authenticAnchors := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            obtain ⟨cIdx, hc, ll, hCkAt, hRoot, hLeaves⟩ := ih'.authenticAnchors idx hLt l p hAt
            refine ⟨cIdx, hc, ll, ?_, hRoot, ?_⟩
            · rw [List.getElem_append_left (Nat.lt_trans hc hLt)]; exact hCkAt
            · intro l' lf' hMem'
              obtain ⟨eIdx, he, hLf⟩ := hLeaves l' lf' hMem'
              refine ⟨eIdx, he, ?_⟩
              rw [List.getElem_append_left (Nat.lt_trans he (Nat.lt_trans hc hLt))]; exact hLf
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp at hAt
        terminalOffers := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            rw [hLog]
            exact ih'.terminalOffers idx hLt l p hAt
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp at hAt }
  | @spend sCur sNext lanes cks es events offers q i laneId hPrev hStep hSpendLink hAuthExec hVal ih =>
    have hLog : logOf (es ++ [.spend q]) = logOf es ++ [q] := by simp [logOf, queries]
    have ih' := ih (fun q0 hq0 => hExtract q0 (by rw [hLog]; exact List.mem_append_left _ hq0))
    obtain ⟨exec, hLaneIdEq⟩ := hSpendLink
    have hAuth : E.authorised sSample q i := authorised_of_asq2ExecutedCallAuth24 exec hAuthExec
    have hExtQ : ∃ w, E.extracted sSample i w := hExtract q (by rw [hLog]; simp) i hAuth
    obtain ⟨ckSl, hCkSlVal, hCkSlDec⟩ := exec.ckptDecoded
    have hProv : CheckpointProvenance24 masterKey exec.ckpt cks :=
      ih'.ckAuth exec.ckptAI.key ckSl exec.ckpt exec.ckptOwned hCkSlVal hCkSlDec
    have hMaster : q.master = masterKey := (asq2_master_eq_of_checkpoint_provenance sdk exec hProv).2
    obtain ⟨_, ck, hCkMem, hCkRootMatch⟩ := hProv
    have hScale : PoolSpendScaleMatch spec q := by
      cases spec with
      | native vaultKey => exact native_poolSpendScaleMatch_of_processAtPhysicalW24 hStep
      | spl token sys incinerator sv initial =>
        have hInvCur := (physical_custody_w24 sdk hValid hInv0 hPrev.toPhysicalHistoryW24).invariant
        have hSysEq : sys = E.pool.sys := hStep.1
        subst hSysEq
        exact spl_poolSpendScaleMatch_of_processAtPhysicalW24 sdk hStep hInvCur.1 hInvCur.2
    have hAnchorMatch : V2.Refine.OnlineProof.DigestM31Match exec.ckpt.global_root
        (publicPaymentOfValidated (E.offer sSample i).pay _ hVal).anchorRoot :=
      authorised_anchor_matches_pool_checkpoint exec hAuth hVal
    have hCkEx : ∃ ck ∈ cks, (publicPaymentOfValidated (E.offer sSample i).pay _ hVal).anchorRoot =
        forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck :=
      ⟨ck, hCkMem, digestM31Match_right_unique hAnchorMatch hCkRootMatch⟩
    let pub := publicPaymentOfValidated (E.offer sSample i).pay _ hVal
    obtain ⟨hWdEq, hFeeEq, _⟩ := payout_and_nullifier_of_authorised sdk hAuth hScale hVal
    obtain ⟨pairs, hFst, hSnd, hAll⟩ := ih'.spendPairs
    refine
      { ckAuth := allPoolCheckpointsAuthentic_preserved_spend sdk ih'.ckAuth hStep
        laneAuth := allPoolLanesAuthentic_preserved_spend sdk ih'.laneAuth exec hMaster hLaneIdEq
          hAuthExec hVal hExtQ
        ckMatch := ih'.ckMatch
        incomingEq := by
          rw [totalDeposited24_append]
          have hTd : totalDeposited24 [.terminal laneId pub] = 0 := rfl
          rw [hTd]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            incoming, reserve, Nat.add_zero]
          exact ih'.incomingEq
        outgoingEq := by
          rw [totalWithdrawn24_append, totalFees24_append]
          have hTw : totalWithdrawn24 [.terminal laneId pub] = pubWithdrawnAmount24 pub := rfl
          have hTf : totalFees24 [.terminal laneId pub] = pubFeeAmount24 pub := rfl
          rw [hTw, hTf]
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            outgoing]
          have := ih'.outgoingEq
          have hStepOut : paid q.withdrawal + paid q.fee =
              (pubWithdrawnAmount24 pub + pubFeeAmount24 pub) * spec.unitScale := by
            rw [hWdEq, hFeeEq, Nat.add_mul]
          have hMul : (totalWithdrawn24 events + pubWithdrawnAmount24 pub +
              (totalFees24 events + pubFeeAmount24 pub)) * spec.unitScale =
              (totalWithdrawn24 events + totalFees24 events) * spec.unitScale +
              (pubWithdrawnAmount24 pub + pubFeeAmount24 pub) * spec.unitScale := by ring
          omega
        spendPairs := by
          refine ⟨pairs ++ [(q, pub)], ?_, ?_, ?_⟩
          · rw [List.map_append, hFst, hLog]; rfl
          · rw [List.map_append, hSnd, ledgerNullifiers24_append]; rfl
          · intro qp hMem
            rw [List.mem_append, List.mem_singleton] at hMem
            rcases hMem with hOld | rfl
            · exact hAll qp hOld
            · exact ⟨hMaster, i, hVal, hAuth, hScale, rfl⟩
        laneLeavesProv := fun l leaf hMem => by
          cases hTlf : terminalPairLeaf24 modelPoseidon24Ops
              (publicPaymentOfValidated (E.offer sSample i).pay _ hVal) with
          | none =>
            rw [hTlf] at hMem
            dsimp only at hMem
            obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hMem
            refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
            rw [List.getElem_append_left he]; exact hLeaf
          | some lf =>
            rw [hTlf] at hMem
            dsimp only at hMem
            by_cases hL : l = laneId
            · subst hL
              rw [Function.update_self, List.mem_append, List.mem_singleton] at hMem
              rcases hMem with hOld | rfl
              · obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hOld
                refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
                rw [List.getElem_append_left he]; exact hLeaf
              · refine ⟨events.length, by simp, ?_⟩
                simp [LedgerEvent24.pairLeaf, hTlf]
            · rw [Function.update_of_ne hL] at hMem
              obtain ⟨eIdx, he, hLeaf⟩ := ih'.laneLeavesProv l leaf hMem
              refine ⟨eIdx, Nat.lt_trans he (by simp), ?_⟩
              rw [List.getElem_append_left he]; exact hLeaf
        ckProv := fun ck hCk => by
          obtain ⟨cIdx, hc, hAt, hLeaves⟩ := ih'.ckProv ck hCk
          refine ⟨cIdx, Nat.lt_trans hc (by simp), ?_, ?_⟩
          · rw [List.getElem_append_left hc]; exact hAt
          · intro l leaf hMem
            obtain ⟨eIdx, he, hLeaf⟩ := hLeaves l leaf hMem
            refine ⟨eIdx, he, ?_⟩
            rw [List.getElem_append_left (Nat.lt_trans he hc)]; exact hLeaf
        authenticAnchors := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            obtain ⟨cIdx, hc, ll, hCkAt, hRoot, hLeaves⟩ := ih'.authenticAnchors idx hLt l p hAt
            refine ⟨cIdx, hc, ll, ?_, hRoot, ?_⟩
            · rw [List.getElem_append_left (Nat.lt_trans hc hLt)]; exact hCkAt
            · intro l' lf' hMem'
              obtain ⟨eIdx, he, hLf⟩ := hLeaves l' lf' hMem'
              refine ⟨eIdx, he, ?_⟩
              rw [List.getElem_append_left (Nat.lt_trans he (Nat.lt_trans hc hLt))]; exact hLf
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hAt
            have hPubEq : p = pub := by cases hAt; rfl
            subst hPubEq
            obtain ⟨ck, hCkMem, hRoot⟩ := hCkEx
            obtain ⟨cIdx, hc, hCkAt, hLeaves⟩ := ih'.ckProv ck hCkMem
            refine ⟨cIdx, hc, ck, ?_, hRoot, ?_⟩
            · rw [List.getElem_append_left hc]; exact hCkAt
            · intro l' lf' hMem'
              obtain ⟨eIdx, he, hLf⟩ := hLeaves l' lf' hMem'
              refine ⟨eIdx, he, ?_⟩
              rw [List.getElem_append_left (Nat.lt_trans he hc)]; exact hLf
        terminalOffers := fun idx hi l p hAt => by
          by_cases hLt : idx < events.length
          · rw [List.getElem_append_left hLt] at hAt
            obtain ⟨q0, i0, hVal0, hMem0, hOff0, hAuth0, hPub0⟩ := ih'.terminalOffers idx hLt l p hAt
            refine ⟨q0, i0, hVal0, ?_, ?_, hAuth0, hPub0⟩
            · rw [hLog]; exact List.mem_append_left _ hMem0
            · simp [Nat.ne_of_lt hLt, hOff0]
          · have hEq : idx = events.length := by simp at hi; omega
            subst hEq
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hAt
            have hPubEq : p = pub := by cases hAt; rfl
            refine ⟨q, i, hVal, ?_, by simp, hAuth, hPubEq⟩
            rw [hLog]; simp }
  | nonPool _ hAtom hNoForge _ ih =>
    have ih' := ih hExtract
    exact
      { ih' with
        ckAuth := allPoolCheckpointsAuthentic_preserved_nonPool ih'.ckAuth hAtom hNoForge
        laneAuth := allPoolLanesAuthentic_preserved_nonPool ih'.laneAuth hAtom hNoForge }
  | fees _ hRow _ ih =>
    have ih' := ih hExtract
    exact
      { ih' with
        ckAuth := allPoolCheckpointsAuthentic_preserved_fees ih'.ckAuth hRow
        laneAuth := allPoolLanesAuthentic_preserved_fees ih'.laneAuth hRow }
  | rollback _ hRow _ ih =>
    have ih' := ih hExtract
    exact
      { ih' with
        ckAuth := allPoolCheckpointsAuthentic_preserved_rollback ih'.ckAuth hRow
        laneAuth := allPoolLanesAuthentic_preserved_rollback ih'.laneAuth hRow }

private theorem nodup_map_of_nodup_other {α β γ : Type} {l : List α}
    (f : α → β) (g : α → γ)
    (hNd : (l.map f).Nodup)
    (hImp : ∀ x ∈ l, ∀ y ∈ l, g x = g y → f x = f y) :
    (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd ⊢
    refine ⟨?_, ih hNd.2 (fun x hx y hy => hImp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hMem
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
    have hfEq := hImp b (List.mem_cons_of_mem a hb) a List.mem_cons_self hEq
    exact hNd.1 (List.mem_map.mpr ⟨b, hb, hfEq⟩)

/-- **Derived `OrderedLedgerBridge` from Pool Execution and Verifier Extraction**:
given `AuthenticatedHistoryW24` and verifier extraction on every authorised spend (discharged
outside `E.missed sSample` via `verifier_checked` and `rt.extract_of_authorised`), PROVES
all five fields of `OrderedLedgerBridge` (`incomingEq`, `outgoingEq`, `nullifierInjective`,
`authenticAnchors`, `spendValid`) for `V2Model.modelPoseidon24Ops` and `derivedExtW`. -/
theorem orderedLedgerBridge_of_authenticated {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant sInit)
    (hHist : AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers)
    (hExtract : ∀ q ∈ logOf es, ∀ i, E.authorised sSample q i → ∃ w, E.extracted sSample i w) :
    OrderedLedgerBridge modelPoseidon24Ops spec.unitScale es events
      (derivedExtW E sSample offers) := by
  have hInv := authBridgeInv_of_authenticated sdk hValid hInv0 hHist hExtract
  refine
    { incomingEq := hInv.incomingEq
      outgoingEq := hInv.outgoingEq
      nullifierInjective := fun hUnique => by
        obtain ⟨pairs, hFst, hSnd, hAll⟩ := hInv.spendPairs
        rw [← hFst, List.map_map] at hUnique
        rw [← hSnd]
        exact nodup_map_of_nodup_other (ident ∘ Prod.fst) (fun qp => qp.2.nullifier) hUnique
          (fun x hx y hy hNfEq => by
            obtain ⟨hm1, i1, hv1, ha1, hsc1, hp1⟩ := hAll x hx
            obtain ⟨hm2, i2, hv2, ha2, hsc2, hp2⟩ := hAll y hy
            have hSer := serial_eq_of_authorised_nullifier_eq sdk ha1 ha2 hsc1 hsc2 hv1 hv2
              (by rw [← hp1, ← hp2]; exact hNfEq)
            simp only [Function.comp_def, ident]
            exact Prod.ext (hm1.trans hm2.symm) hSer)
      authenticAnchors := hInv.authenticAnchors
      spendValid := fun idx hi laneId pub hAt => by
        obtain ⟨q, i, hVal, hQMem, hOff, hAuth, hPubEq⟩ := hInv.terminalOffers idx hi laneId pub hAt
        have hEx := hExtract q hQMem i hAuth
        obtain ⟨w, hW, hRel⟩ := spendRelation_of_extracted hVal hEx
        refine ⟨w, ?_, hPubEq ▸ hRel⟩
        unfold derivedExtW
        rw [hOff]
        exact hW }

/-- **Derived Chronological UTXO Conservation and Physical Vault Solvency**:
combines `AuthenticatedHistoryW24`, `orderedLedgerBridge_of_authenticated`, and
`ordered_utxo_and_vault_conservation` with ZERO caller-supplied `OrderedLedgerBridge`,
ZERO `CheckpointProvenance24`, and ZERO `SplMintDecimalsAt24` premises. -/
theorem ordered_utxo_and_vault_conservation_of_authenticated {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant sInit)
    (hHist : AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers)
    (hExtract : ∀ q ∈ logOf es, ∀ i, E.authorised sSample q i → ∃ w, E.extracted sSample i w)
    (hNoBreak : ¬ SeqPoseidon2Break24 modelPoseidon24Ops events (derivedExtW E sSample offers)) :
    spec.invariant sFinal ∧
    spentNotes24 modelPoseidon24Ops events (derivedExtW E sSample offers) ≤
      createdNotes24 modelPoseidon24Ops events (derivedExtW E sSample offers) ∧
    totalDeposited24 events =
      totalWithdrawn24 events + totalFees24 events +
        unspentValue24 modelPoseidon24Ops events (derivedExtW E sSample offers) ∧
    totalWithdrawn24 events + totalFees24 events ≤ totalDeposited24 events ∧
    cash spec.toVault sInit + (es.map reserve).sum ≤ cash spec.toVault sFinal :=
  ordered_utxo_and_vault_conservation sdk hValid hInv0 hHist.toPhysicalHistoryW24
    (orderedLedgerBridge_of_authenticated sdk hValid hInv0 hHist hExtract) hNoBreak

/-! ## 6. Cross-Transaction Checkpoint Provenance Necessity & Checkpoint Root Match -/

/-- **Necessity of `NonPoolNoPoolOwnedForgeRow24` (ADOPTED 23 Dec 2026)**:
starting from an empty checkpoint set (`cks = []`) and an initial state `s0` where no account
is Pool-owned, a single `.nonPool` transition `s0 → s1` satisfying only `AtomPoolOwnerWriteRow24`
and `SplR4_NonPoolSplTokenCustody24` (without `NonPoolNoPoolOwnedForgeRow24`) could produce a
Pool-owned account `ckptKey` whose bytes decode via `PairForestCheckpoint24.decode` to a valid
checkpoint `ck` with `cks = []` (so `¬ CheckpointProvenance24 masterKey ck []`). -/
theorem checkpoint_provenance_impossible_without_no_forge
    (p token sys incinerator ckptKey masterKey : PK)
    (sv : SplVaultSpec24) (initial : Copy)
    (hNe : sys ≠ p) (hNeV : ckptKey ≠ sv.vaultKey) (hNeA : ckptKey ≠ sv.authorityKey)
    (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
    (ckBytes : Array U8 200#usize)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode
      (Array.to_slice ckBytes) = .ok (.Ok ck)) :
    ∃ s0 s1 : State,
      (∀ k, (s0 k).copied_owner ≠ p) ∧
      AtomPoolOwnerWriteRow24 p s0 s1 ∧
      SplR4_NonPoolSplTokenCustody24 p token sys incinerator sv initial s0 s1 ∧
      (s1 ckptKey).copied_owner = p ∧
      (∃ sl : Slice U8, sl.val = (s1 ckptKey).copied_data.val ∧
        aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24.decode sl = .ok (.Ok ck)) ∧
      ¬ CheckpointProvenance24 masterKey ck [] := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let ckVec : alloc.vec.Vec U8 := alloc.vec.Vec.from ckBytes.val (by
    have h := (Array.to_slice ckBytes).property; simpa [Array.val_to_slice] using h)
  let s0 : State := fun _ => ⟨sys, 0#u64, emptyVec⟩
  let s1 : State := fun k =>
    if k = ckptKey then ⟨p, 0#u64, ckVec⟩ else s0 k
  refine ⟨s0, s1, fun _ => hNe, fun _ hOwn => False.elim (hNe hOwn), ?_, ?_, ?_, ?_⟩
  · intro _ hShape
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [s1, ite_eq_right hNeV.symm]; exact hShape.1
    · simp only [s1, ite_eq_right hNeV.symm]; exact hShape.2.1
    · simp only [s1, ite_eq_right hNeV.symm]; exact hShape.2.2.1
    · simp only [s1, ite_eq_right hNeA.symm]; exact hShape.2.2.2
    · simp only [s1, ite_eq_right hNeV.symm]; exact le_rfl
  · simp [s1]
  · refine ⟨Array.to_slice ckBytes, ?_, hDec⟩
    simp [s1, ckVec, alloc.vec.Vec.from_val, Array.val_to_slice]
  · intro hProv
    obtain ⟨_, _, hMem, _⟩ := hProv
    exact List.not_mem_nil hMem

/-- Every checkpoint `ck ∈ cks` recorded in `AuthenticatedHistoryW24` was produced by an executed
`AS2C` checkpoint whose `exec.mAI.key = masterKey`, whose physical lanes satisfy
`CheckpointLanesRootMatch24` (derived from `AllPoolLanesAuthentic24`, ZERO premise), and whose
`exec.ck.global_root` matches `forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck`. -/
theorem authenticated_checkpoint_global_roots_match {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant sInit)
    (hHist : AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers)
    (hExtract : ∀ q ∈ logOf es, ∀ i, E.authorised sSample q i → ∃ w, E.extracted sSample i w) :
    ∀ ck ∈ cks, ∃ (sCur sNext : State)
      (exec : As2cExecution24 E.pool.pid E.pool.cb E.pool.cl sCur sNext),
      exec.mAI.key = masterKey ∧
      CheckpointLanesRootMatch24 sCur exec.lanesSlice ck ∧
      V2.Refine.OnlineProof.DigestM31Match exec.ck.global_root
        (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck) :=
  (authBridgeInv_of_authenticated sdk hValid hInv0 hHist hExtract).ckMatch

/-! ## 7. Real Width-24 `AS2I` Genesis Derivation (`inv0`, `vaultEq`, `NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24`) -/

private theorem parse_legacy_token_account_v1_full {data : Slice U8}
    {tok : vault.LegacyTokenAccountV1}
    (h : vault.parse_legacy_token_account_v1 data = .ok (.Ok tok)) :
    data.val.length = 165 ∧
    data.val[108]? = some 1#u8 ∧
    ∃ arr : Array U8 32#usize,
      data.val.take 32 = arr.val ∧
      solana_pubkey.Pubkey.new_from_array arr = .ok tok.mint := by
  have hMint := parse_legacy_token_account_v1_mint h
  unfold vault.parse_legacy_token_account_v1 at h
  by_cases hLen : (Slice.len data != vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) = true
  · rw [ite_eq_left hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hLen] at h
    have hLenEq : data.val.length = 165 := by
      have hB : (Slice.len data != vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) = false := by
        cases hc : (Slice.len data != vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) <;> simp_all
      have hEq := bne_eq_false_iff_eq.mp hB
      have h165 : vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES.val = 165 := by
        unfold vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES; rfl
      have hV := congrArg UScalar.val hEq
      simpa [Slice.len, h165] using hV
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r0, _, h⟩ := bind_ok_inv h; stepTry h _v0 _hv0
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    by_cases hSt : (i1 != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = true
    · rw [ite_eq_left hSt] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
    · have hi1Eq : i1 = 1#u8 := by
        have hB : (i1 != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = false := by
          cases hc : (i1 != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) <;> simp_all
        have hEq := bne_eq_false_iff_eq.mp hB
        simpa [vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED] using hEq
      have hByte108 : data.val[108]? = some 1#u8 := by
        unfold Slice.index_usize at hi1
        have hOff : vault.TOKEN_ACCOUNT_STATE_OFFSET.val = 108 := by
          unfold vault.TOKEN_ACCOUNT_STATE_OFFSET; rfl
        cases hGet : data.val[vault.TOKEN_ACCOUNT_STATE_OFFSET.val]? with
        | none =>
          have hNone : data[vault.TOKEN_ACCOUNT_STATE_OFFSET]? = none := hGet
          rw [hNone] at hi1; exact False.elim (fail_eq_ok_false hi1)
        | some v =>
          have hSome : data[vault.TOKEN_ACCOUNT_STATE_OFFSET]? = some v := hGet
          rw [hSome] at hi1
          have hv : v = i1 := Result.ok_injective hi1
          rw [← hOff, hGet, hv, hi1Eq]
      exact ⟨hLenEq, hByte108, hMint⟩

private theorem parse_legacy_mint_v1_full {data : Slice U8} {m : vault.LegacyMintV1}
    (h : vault.parse_legacy_mint_v1 data = .ok (.Ok m)) :
    data.val.length = 82 ∧
    data.val[45]? = some 1#u8 ∧
    data.val[44]? = some m.decimals := by
  have hDec := parse_legacy_mint_v1_decimals h
  unfold vault.parse_legacy_mint_v1 at h
  by_cases hLen : (Slice.len data != vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES) = true
  · rw [ite_eq_left hLen] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
  · rw [ite_eq_right hLen] at h
    have hLenEq : data.val.length = 82 := by
      have hB : (Slice.len data != vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES) = false := by
        cases hc : (Slice.len data != vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES) <;> simp_all
      have hEq := bne_eq_false_iff_eq.mp hB
      have h82 : vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES.val = 82 := by
        unfold vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES; rfl
      have hV := congrArg UScalar.val hEq
      simpa [Slice.len, h82] using hV
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r0, _, h⟩ := bind_ok_inv h; stepTry h _v0 _hv0
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r1, _, h⟩ := bind_ok_inv h; stepTry h _v1 _hv1
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    by_cases hInit : (i1 != 1#u8) = true
    · rw [ite_eq_left hInit] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h; exact False.elim (ok_err_ne_ok h)
    · have hi1Eq : i1 = 1#u8 := by
        have hB : (i1 != 1#u8) = false := by cases hc : (i1 != 1#u8) <;> simp_all
        exact bne_eq_false_iff_eq.mp hB
      have hByte45 : data.val[45]? = some 1#u8 := by
        unfold Slice.index_usize at hi1
        have hOff : vault.TOKEN_MINT_INITIALIZED_OFFSET.val = 45 := by
          unfold vault.TOKEN_MINT_INITIALIZED_OFFSET; rfl
        cases hGet : data.val[vault.TOKEN_MINT_INITIALIZED_OFFSET.val]? with
        | none =>
          have hNone : data[vault.TOKEN_MINT_INITIALIZED_OFFSET]? = none := hGet
          rw [hNone] at hi1; exact False.elim (fail_eq_ok_false hi1)
        | some v =>
          have hSome : data[vault.TOKEN_MINT_INITIALIZED_OFFSET]? = some v := hGet
          rw [hSome] at hi1
          have hv : v = i1 := Result.ok_injective hi1
          rw [← hOff, hGet, hv, hi1Eq]
      exact ⟨hLenEq, hByte45, hDec⟩

private theorem value_to_base_units_v1_decimals_le_18 {v : U32} {d : U8} {base : U64}
    (h : vault.value_to_base_units_v1 v d = .ok (.Ok base)) :
    d.val ≤ 18 := by
  unfold vault.value_to_base_units_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  stepTry h val hval
  rw [hval] at hr
  unfold vault.value_unit_from_decimals at hr
  split at hr
  all_goals first
    | decide
    | (obtain ⟨_, _, hr⟩ := bind_ok_inv hr; exact False.elim (ok_err_ne_ok hr))

private theorem pubkey_ne_default_false_eq {pkEq : PoolPubkeyEqRow} {a b : PK}
    (h : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b = .ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨eqB, hEqB, hNot⟩ := bind_ok_inv h
  have hEqT : eqB = true := by
    have := Result.ok_injective hNot; cases eqB <;> simp at this ⊢
  obtain ⟨r, hr, hIff⟩ := pkEq a b
  cases Result.ok_injective (hr.symm.trans hEqB)
  exact hIff.mp hEqT

private theorem pubkey_ne_shared_false_eq {pkEq : PoolPubkeyEqRow} {a b : PK}
    (h : core.cmp.impls.PartialEqShared.ne
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b = .ok false) :
    a = b := by
  unfold core.cmp.impls.PartialEqShared.ne at h
  exact pubkey_ne_default_false_eq (pkEq := pkEq) h

private theorem require_initialized_native_vault_copy_v1_owner
    {p pool : PK} {vaultAI : AI} {vaultCopy : Copy} {rent : solana_rent.Rent}
    (pkEq : PoolPubkeyEqRow)
    (h : processor.require_initialized_native_vault_copy_v1 p pool vaultAI vaultCopy rent = .ok (.Ok ())) :
    vaultCopy.copied_owner = p := by
  unfold processor.require_initialized_native_vault_copy_v1 at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨hb1F, _⟩ := if_bool_err_inv h
  rw [hb1F] at hb1
  exact pubkey_ne_default_false_eq (pkEq := pkEq) hb1

private theorem require_initialized_native_vault_owner
    {p pool : PK} {vaultAI : AI} {rent : solana_rent.Rent}
    (pkEq : PoolPubkeyEqRow)
    (h : processor.require_initialized_native_vault p pool vaultAI rent = .ok (.Ok ())) :
    vaultAI.owner = p := by
  unfold processor.require_initialized_native_vault at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨hb1F, _⟩ := if_bool_err_inv h
  rw [hb1F] at hb1
  exact pubkey_ne_default_false_eq (pkEq := pkEq) hb1

private theorem require_initialized_empty_vault_copy_v1_sound
    {p pool token mintKey : PK} {vaultAI : AI} {vaultCopy : Copy}
    (pkEq : PoolPubkeyEqRow)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : processor.require_initialized_empty_vault_copy_v1 p pool mintKey vaultAI vaultCopy = .ok (.Ok ())) :
    vaultCopy.copied_owner = token ∧
    LiveTokenState24 vaultCopy ∧
    ∃ arr : Array U8 32#usize,
      vaultCopy.copied_data.val.take 32 = arr.val ∧
      solana_pubkey.Pubkey.new_from_array arr = .ok mintKey := by
  unfold processor.require_initialized_empty_vault_copy_v1 at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
  have hp1Eq : p1 = token := Result.ok_injective (hp1.symm.trans hTokId)
  subst p1
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨hb1F, h⟩ := if_bool_err_inv h
  rw [hb1F] at hb1
  have hOwn : vaultCopy.copied_owner = token := pubkey_ne_default_false_eq (pkEq := pkEq) hb1
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  stepTry h val hval
  rw [hval] at hr
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  obtain ⟨hb2F, _⟩ := if_bool_err_inv h
  rw [hb2F] at hb2
  have hMintEq : val.mint = mintKey := pubkey_ne_default_false_eq (pkEq := pkEq) hb2
  obtain ⟨hLen, h108, hMint⟩ := parse_legacy_token_account_v1_full hr
  rw [hMintEq] at hMint
  exact ⟨hOwn, ⟨hLen, .inl h108⟩, by simpa [alloc.vec.Vec.deref] using hMint⟩

private theorem require_initialized_empty_vault_sound
    {p sys token pool mintKey : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {sPre : State} {vaultAI : AI}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountMatchesState24 cb cl sPre vaultAI)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : processor.require_initialized_empty_vault p pool mintKey vaultAI = .ok (.Ok ())) :
    (sPre vaultAI.key).copied_owner = token ∧
    LiveTokenState24 (sPre vaultAI.key) ∧
    ∃ arr : Array U8 32#usize,
      (sPre vaultAI.key).copied_data.val.take 32 = arr.val ∧
      solana_pubkey.Pubkey.new_from_array arr = .ok mintKey := by
  unfold processor.require_initialized_empty_vault at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
  have hp1Eq : p1 = token := Result.ok_injective (hp1.symm.trans hTokId)
  subst p1
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨hb1F, h⟩ := if_bool_err_inv h
  rw [hb1F] at hb1
  have hOwnAI : vaultAI.owner = token := pubkey_ne_default_false_eq (pkEq := sdk.pubkeyEq) hb1
  have hOwn : (sPre vaultAI.key).copied_owner = token := hMatch.1.symm.trans hOwnAI
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_ok_inv h
  obtain ⟨⟨rB, back⟩, hrB, h⟩ := bind_ok_inv h
  cases rB with
  | Err _ => exact False.elim (ok_err_ne_ok h)
  | Ok ref =>
    obtain ⟨s, hs, h⟩ := bind_ok_inv h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    stepTry h val hval
    rw [hval] at hr1
    obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
    obtain ⟨hb2F, _⟩ := if_bool_err_inv h
    rw [hb2F] at hb2
    have hMintEq : val.mint = mintKey := pubkey_ne_default_false_eq (pkEq := sdk.pubkeyEq) hb2
    obtain ⟨hLen, h108, hMint⟩ := parse_legacy_token_account_v1_full hr1
    have hSlVal : s.val = (sPre vaultAI.key).copied_data.val := by
      have h1 := (sdk.borrowCarried.2.1 ref s hs).trans (sdk.borrowCarried.1 vaultAI ref back hrB)
      rw [h1]; exact hMatch.2.2
    rw [hMintEq, hSlVal] at hMint
    rw [hSlVal] at hLen h108
    exact ⟨hOwn, ⟨by simpa [alloc.vec.Vec.deref] using hLen,
      .inl (by simpa [alloc.vec.Vec.deref] using h108)⟩, hMint⟩

private theorem require_token_program_account_sound
    {token : PK} {tokenAI : AI}
    (pkEq : PoolPubkeyEqRow)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : processor.require_token_program_account tokenAI = .ok (.Ok ())) :
    tokenAI.key = token ∧ tokenAI.is_writable = false := by
  unfold processor.require_token_program_account at h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
  have hp1Eq : p1 = token := Result.ok_injective (hp1.symm.trans hTokId)
  subst p1
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨hbF, h⟩ := if_bool_err_inv h
  rw [hbF] at hb
  have hKey : tokenAI.key = token := pubkey_ne_shared_false_eq (pkEq := pkEq) hb
  obtain ⟨_, h⟩ := if_bool_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hWrF, _⟩ := if_bool_err_inv h
  exact ⟨hKey, hWrF⟩

private theorem require_forest_mint_account_w24_sound
    {p sys token : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {sPre : State}
    {init : state.PoolInitializationV1} {mintAI : AI}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountMatchesState24 cb cl sPre mintAI)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : pair_forest_w24.require_forest_mint_account_w24 init mintAI = .ok (.Ok ())) :
    mintAI.is_writable = false ∧
    (sPre mintAI.key).copied_owner = token ∧
    (sPre mintAI.key).copied_data.val.length = 82 ∧
    (sPre mintAI.key).copied_data.val[45]? = some 1#u8 ∧
    ∃ dec : U8, dec.val ≤ 18 ∧ (sPre mintAI.key).copied_data.val[44]? = some dec := by
  unfold pair_forest_w24.require_forest_mint_account_w24 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
  have hp1Eq : p1 = token := Result.ok_injective (hp1.symm.trans hTokId)
  subst p1
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  obtain ⟨hb2F, h⟩ := if_bool_err_inv h
  rw [hb2F] at hb2
  have hOwnAI : mintAI.owner = token := pubkey_ne_default_false_eq (pkEq := sdk.pubkeyEq) hb2
  have hOwn : (sPre mintAI.key).copied_owner = token := hMatch.1.symm.trans hOwnAI
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hWrF, h⟩ := if_bool_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨⟨rB, back⟩, hrB, h⟩ := bind_ok_inv h
  cases rB with
  | Err _ => exact False.elim (ok_err_ne_ok h)
  | Ok ref =>
    obtain ⟨s, hs, h⟩ := bind_ok_inv h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    stepTry h val hval
    rw [hval] at hr1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
    stepTry h base hbase
    rw [hbase] at hr2
    have hLe18 : val.decimals.val ≤ 18 := value_to_base_units_v1_decimals_le_18 hr2
    obtain ⟨hLen, h45, h44⟩ := parse_legacy_mint_v1_full hr1
    have hSlVal : s.val = (sPre mintAI.key).copied_data.val := by
      have h1 := (sdk.borrowCarried.2.1 ref s hs).trans (sdk.borrowCarried.1 mintAI ref back hrB)
      rw [h1]; exact hMatch.2.2
    rw [hSlVal] at hLen h45 h44
    exact ⟨hWrF, hOwn, hLen, h45, val.decimals, hLe18, h44⟩

private theorem plan_native_vault_initialization_sound
    {p pool : PK} {vaultAI : AI} {rent : solana_rent.Rent}
    {prep : processor.VaultPreparationV1}
    (pkEq : PoolPubkeyEqRow)
    (h : processor.plan_native_vault_initialization p pool vaultAI rent = .ok (.Ok prep)) :
    vaultAI.executable = false ∧ vaultAI.is_writable = true ∧
    (prep = .InitializedEmpty → vaultAI.owner = p) := by
  unfold processor.plan_native_vault_initialization at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hExF, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hWrT, h⟩ := if_bool_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  refine ⟨hExF, hWrT, fun hPrep => ?_⟩
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b2, _, h⟩ := bind_ok_inv h
    cases b2 with
    | true =>
      simp only [↓reduceIte] at h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      cases hPrep
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      stepTry h u hu
      exact require_initialized_native_vault_owner pkEq (hu ▸ hr)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    stepTry h u hu
    exact require_initialized_native_vault_owner pkEq (hu ▸ hr)

private theorem plan_vault_initialization_sound
    {p sys token pool mintKey : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {sPre : State} {vaultAI : AI}
    {prep : processor.VaultPreparationV1}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountMatchesState24 cb cl sPre vaultAI)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : processor.plan_vault_initialization p pool mintKey vaultAI = .ok (.Ok prep)) :
    vaultAI.executable = false ∧ vaultAI.is_writable = true ∧
    (prep = .InitializedEmpty →
      (sPre vaultAI.key).copied_owner = token ∧
      LiveTokenState24 (sPre vaultAI.key) ∧
      ∃ arr : Array U8 32#usize,
        (sPre vaultAI.key).copied_data.val.take 32 = arr.val ∧
        solana_pubkey.Pubkey.new_from_array arr = .ok mintKey) := by
  unfold processor.plan_vault_initialization at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hExF, h⟩ := if_bool_err_inv h
  obtain ⟨_, h⟩ := if_bool_err_inv h
  obtain ⟨hWrT, h⟩ := if_bool_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  refine ⟨hExF, hWrT, fun hPrep => ?_⟩
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b2, _, h⟩ := bind_ok_inv h
    cases b2 with
    | true =>
      simp only [↓reduceIte] at h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      cases hPrep
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      stepTry h u hu
      exact require_initialized_empty_vault_sound sdk hMatch hTokId (hu ▸ hr)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    stepTry h u hu
    exact require_initialized_empty_vault_sound sdk hMatch hTokId (hu ▸ hr)

private theorem initialize_native_vault_account_create
    {p pool payerOwner : PK} {vaultAI payerAI sysAI : AI} {rent : solana_rent.Rent}
    (h : processor.initialize_native_vault_account rt () p pool vaultAI payerAI payerOwner
      sysAI .CreateAndInitialize rent = .ok (.Ok (), ())) :
    ∃ seeds retOwner vaultCopy,
      processor.create_or_allocate_pda_copy_owner_and_account_v1 rt () payerAI payerOwner
        vaultAI sysAI 0#usize p seeds = .ok (.Ok (retOwner, vaultCopy), ()) ∧
      processor.require_initialized_native_vault_copy_v1 p pool vaultAI vaultCopy rent = .ok (.Ok ()) := by
  unfold processor.initialize_native_vault_account at h
  have hNe : processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      .CreateAndInitialize .InitializedEmpty = .ok false := by
    unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      processor.VaultPreparationV1.read_discriminant
    dsimp only; congr 1; apply decide_eq_false; intro hEq
    have hv := congrArg IScalar.val hEq; simp at hv
  rw [hNe, bind_ok] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨seeds, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, _⟩, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  cases r with
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
    cases Result.ok_injective hcf
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
    obtain ⟨_, _, hr1⟩ := bind_ok_inv hr1
    cases Result.ok_injective hr1
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
    cases Result.ok_injective hcf
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    have hr1Ok : r1 = .Ok () := (Prod.mk.inj (Result.ok_injective h)).1
    subst hr1Ok
    exact ⟨seeds, val.1, val.2, hr, hr1⟩

private theorem initialize_vault_account_create
    {p token pool payerOwner : PK} {a : Slice AI}
    {masterAI mintAI vaultAI tokenAI payerAI sysAI : AI}
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hM : Slice.index_usize a 0#usize = .ok masterAI)
    (hMi : Slice.index_usize a 9#usize = .ok mintAI)
    (hVa : Slice.index_usize a 10#usize = .ok vaultAI)
    (hTo : Slice.index_usize a 11#usize = .ok tokenAI)
    (hPool : masterAI.key = pool)
    (h : processor.initialize_vault_account rt () p pool mintAI vaultAI tokenAI payerAI
      payerOwner sysAI .CreateAndInitialize = .ok (.Ok (), ())) :
    ∃ ix0 infos0 vaultCopy am c0 c1 c2,
      InitSplVaultCpiCall24 p token a ix0 infos0 ∧
      solana_instruction.account_meta.AccountMeta.new vaultAI.key false = .ok am ∧
      am ∈ ix0.accounts.val ∧
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone vaultAI = .ok c0 ∧
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone mintAI = .ok c1 ∧
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone tokenAI = .ok c2 ∧
      infos0 = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]) ∧
      account_write.invoke_copy_v1 ix0 infos0 0#usize = .ok (.Ok vaultCopy) ∧
      processor.require_initialized_empty_vault_copy_v1 p pool mintAI.key vaultAI vaultCopy = .ok (.Ok ()) := by
  unfold processor.initialize_vault_account at h
  have hNe : processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      .CreateAndInitialize .InitializedEmpty = .ok false := by
    unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      processor.VaultPreparationV1.read_discriminant
    dsimp only; congr 1; apply decide_eq_false; intro hEq
    have hv := congrArg IScalar.val hEq; simp at hv
  rw [hNe, bind_ok] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨pTok, hpTok, h⟩ := bind_ok_inv h
  have hpTokEq : pTok = token := Result.ok_injective (hpTok.symm.trans hTokId)
  subst pTok
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  cases r with
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
    cases Result.ok_injective hcf
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
    obtain ⟨_, _, hr1⟩ := bind_ok_inv hr1
    cases Result.ok_injective hr1
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
    cases Result.ok_injective hcf
    obtain ⟨⟨auth, authBump⟩, hAuth, h⟩ := bind_ok_inv h
    obtain ⟨data1, hd1, h⟩ := bind_ok_inv h
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    obtain ⟨data2, hd2, h⟩ := bind_ok_inv h
    obtain ⟨am, ham, h⟩ := bind_ok_inv h
    obtain ⟨am1, ham1, h⟩ := bind_ok_inv h
    obtain ⟨sAm, hsAm, h⟩ := bind_ok_inv h
    have hsAmEq : sAm = Array.to_slice (Array.make 2#usize [am, am1]) :=
      (Result.ok_injective hsAm).symm
    subst hsAmEq
    obtain ⟨c0, hc0, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have hs3Eq : s3 = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]) :=
      (Result.ok_injective hs3).symm
    subst hs3Eq
    obtain ⟨⟨r1, _⟩, hInvPair, h⟩ := bind_ok_inv h
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 at hInvPair
    obtain ⟨r1', hInv, hPairEq⟩ := bind_ok_inv hInvPair
    cases (Prod.mk.inj (Result.ok_injective hPairEq)).1
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
    cases r1 with
    | Err _ =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf1
      cases Result.ok_injective hcf1
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr2
      obtain ⟨_, _, hr2⟩ := bind_ok_inv hr2
      cases Result.ok_injective hr2
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok vaultCopy =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf1
      cases Result.ok_injective hcf1
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
      have hr2Ok : r2 = .Ok () := (Prod.mk.inj (Result.ok_injective h)).1
      subst hr2Ok
      let ix0 : solana_instruction.Instruction := {
        program_id := token,
        accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [am, am1])),
        data := data2
      }
      have hamMem : am ∈ ix0.accounts.val := List.mem_cons_self
      refine ⟨ix0, Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]), vaultCopy, am, c0, c1, c2,
        ⟨masterAI, mintAI, tokenAI, vaultAI, auth, authBump, data1, data2, s2, am, am1,
          c0, c1, c2, vaultCopy, hM, hMi, hVa, hTo, hPool ▸ hAuth, hd1, hs2, hd2,
          ham, ham1, rfl, hc0, hc1, hc2, rfl, hInv⟩,
        ham, hamMem, hc0, hc1, hc2, rfl, hInv, hr2⟩

private theorem create_initialize_accounts_24_vault
    {p : PK} {a : Slice AI} {plan : pair_forest_w24.InitPlan24} {assetMint : PK}
    {isNat : Bool} {vIdx pIdx sIdx : Usize} {rent : solana_rent.Rent}
    {created : pair_forest_w24.InitCreated24}
    (h : pair_forest_w24.create_initialize_accounts_24 rt p a plan assetMint isNat
      vIdx pIdx sIdx rent () = .ok (.Ok created, ())) :
    ∃ payerAI sysAI finalPayerOwner,
      Slice.index_usize a pIdx = .ok payerAI ∧
      Slice.index_usize a sIdx = .ok sysAI ∧
      if isNat then
        ∃ vaultAI, Slice.index_usize a vIdx = .ok vaultAI ∧
          processor.initialize_native_vault_account rt () p plan.expected_master
            vaultAI payerAI finalPayerOwner sysAI plan.vault_prep rent = .ok (.Ok (), ())
      else
        ∃ mintAI vaultAI tokenAI,
          Slice.index_usize a 9#usize = .ok mintAI ∧
          Slice.index_usize a vIdx = .ok vaultAI ∧
          Slice.index_usize a 11#usize = .ok tokenAI ∧
          processor.initialize_vault_account rt () p plan.expected_master
            mintAI vaultAI tokenAI payerAI finalPayerOwner sysAI plan.vault_prep = .ok (.Ok (), ()) := by
  unfold pair_forest_w24.create_initialize_accounts_24 at h
  obtain ⟨payerAI, hPayer, h⟩ := bind_ok_inv h
  obtain ⟨sysAI, hSys, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r0, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨cf0, hcf0, h⟩ := bind_ok_inv h
    cases r0 with
    | Err _ =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf0
      cases Result.ok_injective hcf0
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
      obtain ⟨_, _, hr1⟩ := bind_ok_inv hr1
      cases Result.ok_injective hr1
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf0
      cases Result.ok_injective hcf0
      obtain ⟨⟨r1, _⟩, _, h⟩ := bind_ok_inv h
      cases r1 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r2, _⟩, _, h⟩ := bind_ok_inv h
      cases r2 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r3, _⟩, _, h⟩ := bind_ok_inv h
      cases r3 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r4, _⟩, _, h⟩ := bind_ok_inv h
      cases r4 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r5, _⟩, _, h⟩ := bind_ok_inv h
      cases r5 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r6, _⟩, _, h⟩ := bind_ok_inv h
      cases r6 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r7, _⟩, _, h⟩ := bind_ok_inv h
      cases r7 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
      obtain ⟨⟨r8, _⟩, _, h⟩ := bind_ok_inv h
      cases r8 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok v7 => ?_
      obtain ⟨fpo, _, h⟩ := bind_ok_inv h
      cases isNat with
      | true =>
        simp only [↓reduceIte] at h ⊢
        obtain ⟨vaultAI, hVa, h⟩ := bind_ok_inv h
        obtain ⟨⟨r9, _⟩, hr9, h⟩ := bind_ok_inv h
        cases r9 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u => cases u; exact ⟨payerAI, sysAI, fpo, hPayer, hSys, vaultAI, hVa, hr9⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨mintAI, hMi, h⟩ := bind_ok_inv h
        obtain ⟨vaultAI, hVa, h⟩ := bind_ok_inv h
        obtain ⟨tokenAI, hTo, h⟩ := bind_ok_inv h
        obtain ⟨⟨r9, _⟩, hr9, h⟩ := bind_ok_inv h
        cases r9 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u => cases u; exact ⟨payerAI, sysAI, fpo, hPayer, hSys, mintAI, vaultAI, tokenAI, hMi, hVa, hTo, hr9⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r1, _⟩, _, h⟩ := bind_ok_inv h
    cases r1 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r2, _⟩, _, h⟩ := bind_ok_inv h
    cases r2 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r3, _⟩, _, h⟩ := bind_ok_inv h
    cases r3 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r4, _⟩, _, h⟩ := bind_ok_inv h
    cases r4 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r5, _⟩, _, h⟩ := bind_ok_inv h
    cases r5 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r6, _⟩, _, h⟩ := bind_ok_inv h
    cases r6 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r7, _⟩, _, h⟩ := bind_ok_inv h
    cases r7 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok _ => ?_
    obtain ⟨⟨r8, _⟩, _, h⟩ := bind_ok_inv h
    cases r8 with | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1 | Ok v7 => ?_
    obtain ⟨fpo, _, h⟩ := bind_ok_inv h
    cases isNat with
    | true =>
      simp only [↓reduceIte] at h ⊢
      obtain ⟨vaultAI, hVa, h⟩ := bind_ok_inv h
      obtain ⟨⟨r9, _⟩, hr9, h⟩ := bind_ok_inv h
      cases r9 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok u => cases u; exact ⟨payerAI, sysAI, fpo, hPayer, hSys, vaultAI, hVa, hr9⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨mintAI, hMi, h⟩ := bind_ok_inv h
      obtain ⟨vaultAI, hVa, h⟩ := bind_ok_inv h
      obtain ⟨tokenAI, hTo, h⟩ := bind_ok_inv h
      obtain ⟨⟨r9, _⟩, hr9, h⟩ := bind_ok_inv h
      cases r9 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok u => cases u; exact ⟨payerAI, sysAI, fpo, hPayer, hSys, mintAI, vaultAI, tokenAI, hMi, hVa, hTo, hr9⟩

private theorem plan_initialize_accounts_24_master_and_vault
    {p sys cb rb cl sPre a assetMint isNat vIdx rent plan}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hEntry : AccountsMatchState24 cb cl sPre a)
    (hPlan : pair_forest_w24.plan_initialize_accounts_24 p a assetMint isNat vIdx rent = .ok (.Ok plan)) :
    ∃ masterAI vaultAI,
      Slice.index_usize a 0#usize = .ok masterAI ∧
      masterAI.key = plan.expected_master ∧
      Slice.index_usize a vIdx = .ok vaultAI ∧
      if isNat then
        processor.plan_native_vault_initialization p plan.expected_master vaultAI rent =
          .ok (.Ok plan.vault_prep)
      else
        processor.plan_vault_initialization p plan.expected_master assetMint vaultAI =
          .ok (.Ok plan.vault_prep) := by
  unfold pair_forest_w24.plan_initialize_accounts_24 at hPlan
  obtain ⟨⟨expM, _⟩, _, hPlan⟩ := bind_ok_inv hPlan
  obtain ⟨masterAI, hm, hPlan⟩ := bind_ok_inv hPlan
  obtain ⟨r0, hr0, hPlan⟩ := bind_ok_inv hPlan
  stepTry hPlan _v0 _hv0
  have hMKey : masterAI.key = expM :=
    (plan_fresh_program_pda_extract sdk (indexed_match hEntry hm) (_hv0 ▸ hr0)).1
  cases isNat with
  | true =>
    simp only [↓reduceIte] at hPlan ⊢
    obtain ⟨vaultAI, hVa, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
    stepTry hPlan vPrep hvPrep
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r2, _, hPlan⟩ := bind_ok_inv hPlan
    cases r2 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r3, _, hPlan⟩ := bind_ok_inv hPlan
    cases r3 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r4, _, hPlan⟩ := bind_ok_inv hPlan
    cases r4 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r5, _, hPlan⟩ := bind_ok_inv hPlan
    cases r5 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r6, _, hPlan⟩ := bind_ok_inv hPlan
    cases r6 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r7, _, hPlan⟩ := bind_ok_inv hPlan
    cases r7 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r8, _, hPlan⟩ := bind_ok_inv hPlan
    cases r8 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r9, _, hPlan⟩ := bind_ok_inv hPlan
    cases r9 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
    exact ⟨masterAI, vaultAI, hm, hMKey, hVa, hvPrep ▸ hr1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan ⊢
    obtain ⟨vaultAI, hVa, hPlan⟩ := bind_ok_inv hPlan
    obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv hPlan
    stepTry hPlan vPrep hvPrep
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r2, _, hPlan⟩ := bind_ok_inv hPlan
    cases r2 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r3, _, hPlan⟩ := bind_ok_inv hPlan
    cases r3 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r4, _, hPlan⟩ := bind_ok_inv hPlan
    cases r4 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r5, _, hPlan⟩ := bind_ok_inv hPlan
    cases r5 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r6, _, hPlan⟩ := bind_ok_inv hPlan
    cases r6 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r7, _, hPlan⟩ := bind_ok_inv hPlan
    cases r7 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r8, _, hPlan⟩ := bind_ok_inv hPlan
    cases r8 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    obtain ⟨_, _, hPlan⟩ := bind_ok_inv hPlan; obtain ⟨r9, _, hPlan⟩ := bind_ok_inv hPlan
    cases r9 with | Err _ => exact False.elim (ok_err_ne_ok hPlan) | Ok _ => ?_
    cases core.result.Result.Ok.inj (Result.ok_injective hPlan)
    exact ⟨masterAI, vaultAI, hm, hMKey, hVa, hvPrep ▸ hr1⟩

private theorem finalize_initialize_w24_extract
    {p : PK} {a : Slice AI} {init : state.PoolInitializationV1} {assetMint : PK}
    {isNat : Bool} {vIdx pIdx sIdx : Usize} {rent : solana_rent.Rent}
    (h : pair_forest_w24.finalize_initialize_w24 rt p a init assetMint isNat
      vIdx pIdx sIdx rent () = .ok (.Ok (), ())) :
    ∃ plan created,
      pair_forest_w24.plan_initialize_accounts_24 p a assetMint isNat vIdx rent = .ok (.Ok plan) ∧
      pair_forest_w24.create_initialize_accounts_24 rt p a plan assetMint isNat
        vIdx pIdx sIdx rent () = .ok (.Ok created, ()) := by
  unfold pair_forest_w24.finalize_initialize_w24 at h
  obtain ⟨rPlan, hrPlan, h⟩ := bind_ok_inv h
  cases rPlan with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok plan =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨rEnc, _, h⟩ := bind_ok_inv h
    obtain ⟨cfE, hcfE, h⟩ := bind_ok_inv h
    cases rEnc with
    | Err _ =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcfE
      cases Result.ok_injective hcfE
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
      obtain ⟨_, _, hr1⟩ := bind_ok_inv hr1
      cases Result.ok_injective hr1
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcfE
      cases Result.ok_injective hcfE
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨rCr, _⟩, hrCr, h⟩ := bind_ok_inv h
      cases rCr with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok created => exact ⟨plan, created, hrPlan, hrCr⟩

private theorem require_exact_account_count_len {a : Slice AI} {expected : Usize}
    (h : pair_forest_w24.require_exact_account_count a expected = .ok (.Ok ())) :
    a.val.length = expected.val := by
  unfold pair_forest_w24.require_exact_account_count at h
  by_cases hNe : (Slice.len a != expected) = true
  · rw [ite_eq_left hNe] at h
    dsimp only at h
    split at h <;> exact False.elim (ok_err_ne_ok h)
  · have hB : (Slice.len a != expected) = false := by cases hc : (Slice.len a != expected) <;> simp_all
    have hEq := bne_eq_false_iff_eq.mp hB
    have hV := congrArg UScalar.val hEq
    simpa [Slice.len] using hV

/-- Genuinely un-derivable pre-genesis Solana deployment facts before `AS2I` executes:
1. `FreshPoolProgram24 p sPre`: newly deployed Pool program `p` owns no accounts on-chain yet.
2. For native SOL (`.native _`): no further pre-genesis deployment facts (`spec.valid = True`).
3. For legacy SPL (`.spl token sys' incinerator sv _`): static deployment key validity
   (`sys' = sys ∧ SplVaultSpecValid24 p token sys incinerator sv`), legacy SPL Token program
   identity (`vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token`), and pre-genesis authority PDA
   owner safety `SafeAuthorityOwner24 p token sys (sPre sv.authorityKey)` (the authority PDA
   is never passed as an account to `AS2I`). -/
def PreGenesisDeployment24 (p sys : PK) (spec : VaultCustodySpec p) (sPre : State) : Prop :=
  FreshPoolProgram24 p sPre ∧
  match spec with
  | .native _ => True
  | .spl token sys' incinerator sv _ =>
      sys' = sys ∧
      SplVaultSpecValid24 p token sys incinerator sv ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
      SafeAuthorityOwner24 p token sys (sPre sv.authorityKey)

/-- Real width-24 `AS2I` pool initialisation executed through the translated Pool entrypoint
`processor.process_instruction` on a freshly deployed Pool program (`PreGenesisDeployment24`).
Derives `spec.valid`, `v = spec.toVault`, `spec.invariant sInit`, `NoPoolCheckpointsAt24 p sInit`,
and `EmptyPoolLanesAt24 p masterKey sInit` as theorems rather than accepting them as premises. -/
structure As2iGenesis24 (p sys : PK) (spec : VaultCustodySpec p) (v : Vault)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sPre sInit : State) : Prop where
  pre : PreGenesisDeployment24 p sys spec sPre
  metaRow : PoolAccountMetaRow24
  exec : ∃ (a : Slice AI) (ix : Bytes) (funding : ℕ),
    processor.process_instruction p a ix = .ok (.Ok ()) ∧
    AccountsMatchState24 cb cl sPre a ∧
    classifyPoolMagic ix = .as2i ∧
    (∀ init native vaultAI,
      decode_pair_forest_initialize_w24_instruction ix = .ok (.Ok init) →
      is_native_init_24 init = .ok native →
      Slice.index_usize a (if native then 9#usize else 10#usize) = .ok vaultAI →
      v = ⟨vaultAI.key, native⟩ ∧
      match spec with
      | .native vaultKey => native = true ∧ vaultAI.key = vaultKey
      | .spl _ _ _ sv initial =>
          native = false ∧
          vaultAI.key = sv.vaultKey ∧
          (∀ mintAI, Slice.index_usize a 9#usize = .ok mintAI → mintAI.key = sv.mintKey) ∧
          (sPre sv.mintKey).copied_data.val[44]? = some sv.decimals ∧
          initial = sInit sv.vaultKey) ∧
    match spec with
    | .native vaultKey =>
        ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
          NativeInitLink24 p ⟨vaultKey, true⟩ sPre sInit a ix r (.init funding)
    | .spl token _ _ sv initial =>
        ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
          SplInitLink24 p token sys sv initial sPre sInit a ix r (.init funding)

private theorem from_residual_pair_ne_ok (β : Type) {E R : Type} (e : E) (b : β) (rt0 rt1 : R)
    (h : (do
      let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β (core.convert.FromSame E) (core.result.Result.Err e)
      Result.ok (r', rt0)) = Result.ok (core.result.Result.Ok b, rt1)) : False := by
  obtain ⟨r', hr', h⟩ := bind_ok_inv h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr'
  obtain ⟨_, _, hr'⟩ := bind_ok_inv hr'
  cases Result.ok_injective hr'
  cases (Prod.mk.inj (Result.ok_injective h)).1

local macro "stepTryPair" h:ident val:ident hOk:ident : tactic => `(tactic| (
  obtain ⟨cf__, hBr__, $h:ident⟩ := bind_ok_inv $h:ident
  rcases try_branch_cases hBr__ with ⟨$val:ident, $hOk:ident, hCf__⟩ | ⟨err__, _, hCf__⟩
  swap
  · rw [hCf__] at $h:ident
    dsimp only at $h:ident
    exact False.elim (from_residual_pair_ne_ok _ err__ _ _ _ $h:ident)
  rw [hCf__] at $h:ident
  dsimp only at $h:ident))

/-- Every `As2iGenesis24` is a valid `processAtPhysicalW24 ... (.init funding)` Pool root step. -/
theorem As2iGenesis24.toProcessAtPhysicalW24 {p sys cb cl sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    ∃ funding, processAtPhysicalW24 p sys spec cb cl sPre sInit (.init funding) := by
  obtain ⟨a, ix, funding, hTop, hEntry, hMagic, _, hLink⟩ := g.exec
  refine ⟨funding, ?_⟩
  cases spec with
  | native vaultKey =>
    refine ⟨a, ix, hTop, hEntry, ?_⟩
    rw [hMagic]; exact hLink
  | spl token sys' inc sv initial =>
    refine ⟨g.pre.2.1, a, ix, hTop, hEntry, ?_⟩
    rw [hMagic]; exact hLink

/-- Derive `spec.valid` from `As2iGenesis24` (`True` for native SOL; static key validity for SPL). -/
theorem as2i_genesis_derives_valid {p sys cb cl sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    spec.valid := by
  cases spec with
  | native _ => trivial
  | spl _ _ _ _ _ =>
    obtain ⟨hSys, hVal, _, _⟩ := g.pre.2
    subst hSys
    exact hVal

/-- Derive `v = spec.toVault` (`vaultEq`) directly from the executed `AS2I` initialisation. -/
theorem as2i_genesis_derives_vaultEq {p sys cb cl sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    v = spec.toVault := by
  obtain ⟨a, ix, _, hTop, _, hMagic, hVaultMatch, _⟩ := g.exec
  obtain ⟨_, length, dispatched⟩ :=
    V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ hTop
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  rw [hMagic] at route
  obtain ⟨r, ⟨⟩, _, hInit⟩ := route
  unfold pair_forest_w24.process_pair_forest_initialize_w24 at hInit
  obtain ⟨rDec, hrDec, hInit⟩ := bind_ok_inv hInit
  stepTryPair hInit init hrDecOk
  rw [hrDecOk] at hrDec
  obtain ⟨native, hNat, hInit⟩ := bind_ok_inv hInit
  cases native with
  | true =>
    simp only [↓reduceIte] at hInit
    obtain ⟨r1, hr1, hInit⟩ := bind_ok_inv hInit
    stepTryPair hInit _u1 hr1Ok
    rw [hr1Ok] at hr1
    have hLen12 : a.val.length = 12 := by
      have := require_exact_account_count_len hr1
      simpa [pair_forest_w24.W24_INIT_NATIVE_ACCOUNTS] using this
    have h9 : 9 < a.val.length := by omega
    obtain ⟨vaultAI, hVa⟩ : ∃ ai, Slice.index_usize a 9#usize = .ok ai := by
      refine ⟨a.val[9]'h9, ?_⟩
      have hSome : a[9#usize]? = some (a.val[9]'h9) := List.getElem?_eq_getElem h9
      unfold Slice.index_usize; rw [hSome]
    obtain ⟨hvEq, hSpec⟩ := hVaultMatch init true vaultAI hrDec hNat hVa
    cases spec with
    | native vaultKey =>
      obtain ⟨_, hKeyEq⟩ := hSpec
      rw [hvEq, hKeyEq]; rfl
    | spl _ _ _ _ _ => exact Bool.noConfusion hSpec.1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hInit
    obtain ⟨r1, hr1, hInit⟩ := bind_ok_inv hInit
    stepTryPair hInit _u1 hr1Ok
    rw [hr1Ok] at hr1
    have hLen14 : a.val.length = 14 := by
      have := require_exact_account_count_len hr1
      simpa [pair_forest_w24.W24_INIT_SPL_ACCOUNTS] using this
    have h10 : 10 < a.val.length := by omega
    obtain ⟨vaultAI, hVa⟩ : ∃ ai, Slice.index_usize a 10#usize = .ok ai := by
      refine ⟨a.val[10]'h10, ?_⟩
      have hSome : a[10#usize]? = some (a.val[10]'h10) := List.getElem?_eq_getElem h10
      unfold Slice.index_usize; rw [hSome]
    obtain ⟨hvEq, hSpec⟩ := hVaultMatch init false vaultAI hrDec hNat hVa
    cases spec with
    | native _ => exact Bool.noConfusion hSpec.1
    | spl _ _ _ sv _ =>
      obtain ⟨_, hKeyEq, _⟩ := hSpec
      rw [hvEq, hKeyEq]; rfl

/-- Derive `NoPoolCheckpointsAt24 p sInit` from a real `AS2I` genesis execution on a freshly
deployed Pool program (`FreshPoolProgram24 p sPre`). -/
theorem as2i_genesis_derives_noPoolCheckpoints {p sys cb cl sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    NoPoolCheckpointsAt24 p sInit := by
  obtain ⟨_, hStep⟩ := g.toProcessAtPhysicalW24
  have hPre : AllPoolCheckpointsAuthentic24 p p [] sPre :=
    fun k _ _ hOwn _ _ => False.elim (g.pre.1 k hOwn)
  have hPost : AllPoolCheckpointsAuthentic24 p p [] sInit :=
    allPoolCheckpointsAuthentic_preserved_init hPre hStep
  intro k sl ck hOwn hSl hDec
  obtain ⟨_, _, hMem, _⟩ := hPost k sl ck hOwn hSl hDec
  exact List.not_mem_nil hMem

/-- Derive `EmptyPoolLanesAt24 p masterKey sInit` from a real `AS2I` genesis execution on a
freshly deployed Pool program (`FreshPoolProgram24 p sPre`). -/
theorem as2i_genesis_derives_emptyPoolLanes {p sys cb rb cl masterKey sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    EmptyPoolLanesAt24 p masterKey sInit := by
  obtain ⟨_, hStep⟩ := g.toProcessAtPhysicalW24
  have hPre : EmptyPoolLanesAt24 p masterKey sPre :=
    emptyPoolLanesAt24_of_noPoolLanes (fun k _ _ hOwn _ _ => False.elim (g.pre.1 k hOwn))
  exact allPoolLanesAuthentic_preserved_init sdk hPre hStep

/-- **Derive `inv0 : spec.invariant sInit` directly from real width-24 `AS2I` execution**:
- For native SOL (`.native vaultKey`), unfolds `process_pair_forest_initialize_w24` ->
  `initialize_native_vault_account` -> `require_initialized_native_vault_copy_v1` with V1
  adopted `SignedCopyOwnerAndAccountReadbackRow24` (19 Dec 2026) and `write_preserves_owner`
  to prove `(sInit vaultKey).copied_owner = p`.
- For legacy SPL (`.spl token sys incinerator sv initial`), unfolds
  `process_pair_forest_initialize_w24` -> `require_unique_accounts`,
  `require_token_program_account`, `require_forest_mint_account_w24`, `plan_vault_initialization`,
  and `initialize_vault_account` with adopted `SPL-R1` (`SplR1_InvokeCopyOneReadback24`),
  `SPL-R2`, `UnseededWritableFrameRow24`, `PoolAccountMetaRow24`, `NonPoolSplMintDecimalsRow24`,
  and `write_preserves_spl_shape` / `write_preserves_mint_decimals_of_hi_gt82` to prove
  `SplVaultShape24 p token sys sv initial sInit ∧ SplMintDecimalsAt24 token sv initial sInit`. -/
theorem as2i_genesis_derives_inv0 {p sys cb rb cl sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    spec.invariant sInit := by
  obtain ⟨a, ix, _, hTop, hEntry, hMagic, hVaultMatch, hLink⟩ := g.exec
  obtain ⟨_, length, dispatched⟩ :=
    V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ hTop
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  rw [hMagic] at route
  obtain ⟨r, ⟨⟩, hr, hInit⟩ := route
  have hInitCopy := hInit
  obtain ⟨created, image, lanes, genesis, wrCall⟩ := initializeAt hInitCopy
  obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
    r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    _, _, _, _, _, _, _, _, _, _⟩ :=
    write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ wrCall
  unfold pair_forest_w24.process_pair_forest_initialize_w24 at hInit
  obtain ⟨rDec, hrDec, hInit⟩ := bind_ok_inv hInit
  stepTryPair hInit init hrDecOk
  rw [hrDecOk] at hrDec
  obtain ⟨native, hNat, hInit⟩ := bind_ok_inv hInit
  cases spec with
  | native vaultKey =>
    obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, _, _, hVaultRb, _, _,
      k0, w0, k1, w1, k2, w2, k3, w3, k4, w4, k5, w5, k6, w6, k7, w7, k8, w8⟩ :=
      hLink r hr created image lanes genesis wrCall
        m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
    cases native with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hInit
      obtain ⟨rc, hrc, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uc hrcOk
      rw [hrcOk] at hrc
      have hLen14 : a.val.length = 14 := by
        have := require_exact_account_count_len hrc
        simpa [pair_forest_w24.W24_INIT_SPL_ACCOUNTS] using this
      have h10 : 10 < a.val.length := by omega
      obtain ⟨vaultAI, hVa⟩ : ∃ ai, Slice.index_usize a 10#usize = .ok ai := by
        refine ⟨a.val[10]'h10, ?_⟩
        have hSome : a[10#usize]? = some (a.val[10]'h10) := List.getElem?_eq_getElem h10
        unfold Slice.index_usize; rw [hSome]
      exact Bool.noConfusion (hVaultMatch init false vaultAI hrDec hNat hVa).2.1
    | true =>
      simp only [↓reduceIte] at hInit
      obtain ⟨rc, hrc, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uc _hrcOk
      obtain ⟨ru, _, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uu _hruOk
      obtain ⟨payerAI, hPayer, hInit⟩ := bind_ok_inv hInit
      obtain ⟨sysAI, hSys, hInit⟩ := bind_ok_inv hInit
      obtain ⟨rp, _, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _up _hrpOk
      obtain ⟨natMint, _, hInit⟩ := bind_ok_inv hInit
      obtain ⟨plan, cr, hPlan, hCreate⟩ := finalize_initialize_w24_extract hInit
      obtain ⟨_, vaultAI, _, _, hVa, hPlanVault⟩ :=
        plan_initialize_accounts_24_master_and_vault sdk hEntry hPlan
      have hKeyEq : vaultAI.key = vaultKey :=
        (hVaultMatch init true vaultAI hrDec hNat hVa).2.2
      have hPlanSound := plan_native_vault_initialization_sound sdk.pubkeyEq hPlanVault
      have hNotInitEmpty : plan.vault_prep ≠ .InitializedEmpty := by
        intro hIE
        have hOwnAI := hPlanSound.2.2 hIE
        have hOwnPre : (sPre vaultAI.key).copied_owner = p :=
          (indexed_match hEntry hVa).1.symm.trans hOwnAI
        exact g.pre.1 vaultAI.key hOwnPre
      have hPrepCreate : plan.vault_prep = .CreateAndInitialize := by
        cases hpv : plan.vault_prep with
        | CreateAndInitialize => rfl
        | InitializedEmpty => exact False.elim (hNotInitEmpty hpv)
      obtain ⟨payerAI', sysAI', fpo, hPayer', hSys', vaultAI', hVa', hInitVault⟩ :=
        create_initialize_accounts_24_vault hCreate
      cases Result.ok_injective (hVa.symm.trans hVa')
      rw [hPrepCreate] at hInitVault
      obtain ⟨seeds, retOwner, vaultCopy, hCpi, hReqCopy⟩ :=
        initialize_native_vault_account_create hInitVault
      have hRb := hVaultRb vaultAI payerAI' sysAI' fpo seeds retOwner vaultCopy
        hVa hPayer' hSys' hCpi
      have hOwnCopy : vaultCopy.copied_owner = p :=
        require_initialized_native_vault_copy_v1_owner sdk.pubkeyEq hReqCopy
      have hOwnS0 : (s0 vaultKey).copied_owner = p := by
        rw [← hKeyEq, ← hRb.2]; exact hOwnCopy
      exact write_preserves_owner w8 k8
        (write_preserves_owner w7 k7
        (write_preserves_owner w6 k6
        (write_preserves_owner w5 k5
        (write_preserves_owner w4 k4
        (write_preserves_owner w3 k3
        (write_preserves_owner w2 k2
        (write_preserves_owner w1 k1
        (write_preserves_owner w0 k0 hOwnS0))))))))
  | spl token sys' inc sv initial =>
    obtain ⟨hSysEq, hValidSpl, hTokId, hAuthPre⟩ := g.pre.2
    subst sys'
    obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, mid0, _, _, _, hR2, hTokStep, _, _,
      k0, w0, k1, w1, k2, w2, k3, w3, k4, w4, k5, w5, k6, w6, k7, w7, k8, w8⟩ :=
      hLink r hr created image lanes genesis wrCall
        m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
    cases native with
    | true =>
      simp only [↓reduceIte] at hInit
      obtain ⟨rc, hrc, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uc hrcOk
      rw [hrcOk] at hrc
      have hLen12 : a.val.length = 12 := by
        have := require_exact_account_count_len hrc
        simpa [pair_forest_w24.W24_INIT_NATIVE_ACCOUNTS] using this
      have h9 : 9 < a.val.length := by omega
      obtain ⟨vaultAI, hVa⟩ : ∃ ai, Slice.index_usize a 9#usize = .ok ai := by
        refine ⟨a.val[9]'h9, ?_⟩
        have hSome : a[9#usize]? = some (a.val[9]'h9) := List.getElem?_eq_getElem h9
        unfold Slice.index_usize; rw [hSome]
      exact Bool.noConfusion (hVaultMatch init true vaultAI hrDec hNat hVa).2.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hInit
      obtain ⟨rc, hrc, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uc hrcOk
      rw [hrcOk] at hrc
      have hLen14 : a.val.length = 14 := by
        have := require_exact_account_count_len hrc
        simpa [pair_forest_w24.W24_INIT_SPL_ACCOUNTS] using this
      obtain ⟨ru, hru, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _uu hruOk
      rw [hruOk] at hru
      obtain ⟨payerAI, _, hInit⟩ := bind_ok_inv hInit
      obtain ⟨sysAI, _, hInit⟩ := bind_ok_inv hInit
      obtain ⟨rp, _, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _up _hrpOk
      obtain ⟨tokenAI, hTo, hInit⟩ := bind_ok_inv hInit
      obtain ⟨rtok, hrtok, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _utok hrtokOk
      rw [hrtokOk] at hrtok
      obtain ⟨mintAI, hMi, hInit⟩ := bind_ok_inv hInit
      obtain ⟨rmint, hrmint, hInit⟩ := bind_ok_inv hInit
      stepTryPair hInit _umint hrmintOk
      rw [hrmintOk] at hrmint
      obtain ⟨plan, cr, hPlan, hCreate⟩ := finalize_initialize_w24_extract hInit
      obtain ⟨masterAI, vaultAI, hM, hMKey, hVa, hPlanVault⟩ :=
        plan_initialize_accounts_24_master_and_vault sdk hEntry hPlan
      obtain ⟨_, hVaKeyEq, hMiKeyFn, hDec44Pre, hInitEq⟩ :=
        (hVaultMatch init false vaultAI hrDec hNat hVa).2
      have hMiKeyEq : mintAI.key = sv.mintKey := hMiKeyFn mintAI hMi
      have ⟨_, hTokWrF⟩ := require_token_program_account_sound sdk.pubkeyEq hTokId hrtok
      have ⟨hMintWrF, hMintOwnPre, hMintLenPre, hMint45Pre, _, _, _⟩ :=
        require_forest_mint_account_w24_sound sdk (indexed_match hEntry hMi) hTokId hrmint
      rw [hMiKeyEq] at hMintOwnPre hMintLenPre hMint45Pre
      have hPlanSound :=
        plan_vault_initialization_sound sdk (indexed_match hEntry hVa) hTokId hPlanVault
      -- Mint decimals at `mid0` via `SPL-R2`
      have ⟨hTokR2, hAuthR2⟩ := hR2 hValidSpl.1 hValidSpl.2.1
      have ⟨hMintOwnMid0, hMintDataMid0⟩ := hTokR2 sv.mintKey hMintOwnPre
      have hMintLenMid0 : (mid0 sv.mintKey).copied_data.val.length = 82 := by
        rw [hMintDataMid0]; exact hMintLenPre
      have hMint45Mid0 : (mid0 sv.mintKey).copied_data.val[45]? = some 1#u8 := by
        rw [hMintDataMid0]; exact hMint45Pre
      have hMint44Mid0 : (mid0 sv.mintKey).copied_data.val[44]? = some sv.decimals := by
        rw [hMintDataMid0]; exact hDec44Pre
      have hAuthMid0 : SafeAuthorityOwner24 p token sys (mid0 sv.authorityKey) :=
        hAuthR2 sv.authorityKey hAuthPre
      -- Mint decimals at `s0`
      have hMintS0 : (s0 sv.mintKey).copied_owner = token ∧
          (s0 sv.mintKey).copied_data.val.length = 82 ∧
          (s0 sv.mintKey).copied_data.val[45]? = some 1#u8 ∧
          (s0 sv.mintKey).copied_data.val[44]? = some sv.decimals := by
        rcases hTokStep with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, hMintRow⟩
        · exact ⟨hMintOwnMid0, hMintLenMid0, hMint45Mid0, hMint44Mid0⟩
        · exact hMintRow hMintOwnMid0 hMintLenMid0 hMint45Mid0 hMint44Mid0
      -- Vault state and authority safety at `s0` (both `InitializedEmpty` and `CreateAndInitialize`)
      have hVaultAndAuthS0 :
          (s0 sv.vaultKey).copied_owner = token ∧
          LiveTokenState24 (s0 sv.vaultKey) ∧
          (∃ arr : Array U8 32#usize,
            (s0 sv.vaultKey).copied_data.val.take 32 = arr.val ∧
            solana_pubkey.Pubkey.new_from_array arr = .ok sv.mintKey) ∧
          SafeAuthorityOwner24 p token sys (s0 sv.authorityKey) := by
        cases hpv : plan.vault_prep with
        | InitializedEmpty =>
          have ⟨hVOwnPre, hVLivePre, hVMintPre⟩ := hPlanSound.2.2 hpv
          rw [hVaKeyEq] at hVOwnPre hVLivePre hVMintPre
          rw [hMiKeyEq] at hVMintPre
          have ⟨hVOwnMid0, hVDataMid0⟩ := hTokR2 sv.vaultKey hVOwnPre
          have hVLiveMid0 : LiveTokenState24 (mid0 sv.vaultKey) := by
            unfold LiveTokenState24; rw [hVDataMid0]; exact hVLivePre
          have hVMintMid0 : ∃ arr : Array U8 32#usize,
              (mid0 sv.vaultKey).copied_data.val.take 32 = arr.val ∧
              solana_pubkey.Pubkey.new_from_array arr = .ok sv.mintKey := by
            rw [hVDataMid0]; exact hVMintPre
          rcases hTokStep with ⟨_, rfl⟩ | ⟨_, _, hPrepCr, _, _, _, _, _⟩
          · exact ⟨hVOwnMid0, hVLiveMid0, hVMintMid0, hAuthMid0⟩
          · have hEqCr := hPrepCr init false mintAI.key plan hrDec hNat ⟨mintAI, hMi, rfl⟩ hPlan
            rw [hpv] at hEqCr; cases hEqCr
        | CreateAndInitialize =>
          obtain ⟨_, _, fpo, _, _, mintAI', vaultAI', tokenAI', hMi', hVa', hTo', hInitVault⟩ :=
            create_initialize_accounts_24_vault hCreate
          cases Result.ok_injective (hMi.symm.trans hMi')
          cases Result.ok_injective (hVa.symm.trans hVa')
          cases Result.ok_injective (hTo.symm.trans hTo')
          rw [hpv] at hInitVault
          obtain ⟨ix0, infos0, vaultCopy, am, c0, c1, c2, hCall, ham, hamMem,
            hc0, hc1, hc2, hInfEq, hInv, hReqCopy⟩ :=
            initialize_vault_account_create hTokId hM hMi hVa hTo hMKey hInitVault
          rcases hTokStep with ⟨hPrepIE, _⟩ | ⟨ix0', infos0', _, hCall', hR1, _, hFrame, _⟩
          · have hEqIE := hPrepIE init false mintAI.key plan hrDec hNat ⟨mintAI, hMi, rfl⟩ hPlan
            rw [hpv] at hEqIE; cases hEqIE
          · obtain ⟨hIxEq, hInfEq'⟩ := initSplVaultCpiCall24_unique hCall' hCall
            subst ix0'; subst infos0'
            have hc0Eq : c0.1 = vaultAI := sdk.accountClone vaultAI c0.1 c0.2 hc0
            have hc1Eq : c1.1 = mintAI := sdk.accountClone mintAI c1.1 c1.2 hc1
            have hc2Eq : c2.1 = tokenAI := sdk.accountClone tokenAI c2.1 c2.2 hc2
            have hIdx0 : Slice.index_usize infos0 0#usize = .ok c0.1 := by
              rw [hInfEq]; rfl
            have hPairNe := require_unique_accounts_pairwise_ne_of_lt12 sdk hru
            have hDist : SliceDistinctKeys24 infos0 := by
              intro i1 i2 a1 a2 hi1 hi2 hne
              rw [hInfEq] at hi1 hi2
              have h1Lt : i1.val < 3 := by
                unfold Slice.index_usize at hi1
                cases hg : (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])).val[i1.val]? with
                | none =>
                  have hN : (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]))[i1]? = none := hg
                  rw [hN] at hi1; exact False.elim (fail_eq_ok_false hi1)
                | some _ =>
                  have hLt := List.getElem?_eq_some_iff.mp hg
                  simpa [Array.val_to_slice] using hLt.1
              have h2Lt : i2.val < 3 := by
                unfold Slice.index_usize at hi2
                cases hg : (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])).val[i2.val]? with
                | none =>
                  have hN : (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]))[i2]? = none := hg
                  rw [hN] at hi2; exact False.elim (fail_eq_ok_false hi2)
                | some _ =>
                  have hLt := List.getElem?_eq_some_iff.mp hg
                  simpa [Array.val_to_slice] using hLt.1
              have hValNe : i1.val ≠ i2.val := fun hv => hne (UScalar.val_eq_imp i1 i2 hv)
              have hAt3 : ∀ (k : Usize) (ax : AI), k.val < 3 →
                  Slice.index_usize (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])) k = .ok ax →
                  (k.val = 0 ∧ ax = vaultAI) ∨ (k.val = 1 ∧ ax = mintAI) ∨ (k.val = 2 ∧ ax = tokenAI) := by
                intro k ax hk3 hk
                interval_cases hkv : k.val
                · have : k = 0#usize := UScalar.val_eq_imp k 0#usize hkv; subst this
                  exact .inl ⟨rfl, (Result.ok_injective hk).symm.trans hc0Eq⟩
                · have : k = 1#usize := UScalar.val_eq_imp k 1#usize hkv; subst this
                  exact .inr (.inl ⟨rfl, (Result.ok_injective hk).symm.trans hc1Eq⟩)
                · have : k = 2#usize := UScalar.val_eq_imp k 2#usize hkv; subst this
                  exact .inr (.inr ⟨rfl, (Result.ok_injective hk).symm.trans hc2Eq⟩)
              rcases hAt3 i1 a1 h1Lt hi1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
              rcases hAt3 i2 a2 h2Lt hi2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩
              · omega
              · exact hPairNe 10#usize 9#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hVa hMi
              · exact hPairNe 10#usize 11#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hVa hTo
              · exact hPairNe 9#usize 10#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hMi hVa
              · omega
              · exact hPairNe 9#usize 11#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hMi hTo
              · exact hPairNe 11#usize 10#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hTo hVa
              · exact hPairNe 11#usize 9#usize _ _ (by decide) (by decide) (by rw [hLen14]; decide) (by rw [hLen14]; decide) (by decide) hTo hMi
              · omega
            have hMeta := g.metaRow vaultAI.key false am ham
            have hWr : InstructionAccountWritable24 ix0 c0.1 :=
              ⟨hc0Eq.symm ▸ hPlanSound.2.1, am, hamMem, hc0Eq.symm ▸ hMeta.1, hMeta.2.1⟩
            have hS0Vault : s0 vaultAI.key = vaultCopy := by
              have h := hR1 vaultCopy c0.1 hInv hIdx0 hDist hWr (hc0Eq.symm ▸ hPlanSound.1)
              simpa [hc0Eq] using h
            have ⟨hCopyOwn, hCopyLive, hCopyMint⟩ :=
              require_initialized_empty_vault_copy_v1_sound sdk.pubkeyEq hTokId hReqCopy
            rw [← hS0Vault, hVaKeyEq] at hCopyOwn hCopyLive hCopyMint
            rw [hMiKeyEq] at hCopyMint
            have hAuthS0 : SafeAuthorityOwner24 p token sys (s0 sv.authorityKey) := by
              by_cases hEqAV : sv.authorityKey = sv.vaultKey
              · rw [hEqAV]
                exact ⟨.inr (.inr hCopyOwn), fun _ => by have := hCopyLive.1; omega⟩
              · have hRo : ∀ ai ∈ infos0.val, ai.key = sv.authorityKey → ai.is_writable = false := by
                  intro ai hMem hKey
                  rw [hInfEq] at hMem
                  simp only [Array.val_to_slice, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hMem
                  rcases hMem with rfl | rfl | rfl
                  · rw [hc0Eq, hVaKeyEq] at hKey; exact False.elim (hEqAV hKey.symm)
                  · rw [hc1Eq]; exact hMintWrF
                  · rw [hc2Eq]; exact hTokWrF
                rw [hFrame sv.authorityKey hRo]
                exact hAuthMid0
            exact ⟨hCopyOwn, hCopyLive, hCopyMint, hAuthS0⟩
      -- Preserve vault state, authority safety, and mint decimals across `w0..w8`!
      have hVaultUnchanged : sInit sv.vaultKey = s0 sv.vaultKey := by
        rw [w8.2.2.2.2.2.2 sv.vaultKey k8, w7.2.2.2.2.2.2 sv.vaultKey k7,
            w6.2.2.2.2.2.2 sv.vaultKey k6, w5.2.2.2.2.2.2 sv.vaultKey k5,
            w4.2.2.2.2.2.2 sv.vaultKey k4, w3.2.2.2.2.2.2 sv.vaultKey k3,
            w2.2.2.2.2.2.2 sv.vaultKey k2, w1.2.2.2.2.2.2 sv.vaultKey k1,
            w0.2.2.2.2.2.2 sv.vaultKey k0]
      have hInitVaultEq : initial = s0 sv.vaultKey := hInitEq.trans hVaultUnchanged
      have hShapeS0 : SplVaultShape24 p token sys sv initial s0 :=
        ⟨hVaultAndAuthS0.1, by rw [hInitVaultEq], hVaultAndAuthS0.2.1, hVaultAndAuthS0.2.2.2⟩
      have hMintAtS0 : SplMintDecimalsAt24 token sv initial s0 :=
        ⟨by rw [hInitVaultEq]; exact hVaultAndAuthS0.2.2.1,
         hMintS0.1, hMintS0.2.1, hMintS0.2.2.1, hMintS0.2.2.2⟩
      have hS1 := (write_preserves_spl_shape w0 k0 hShapeS0).1
      have hS2 := (write_preserves_spl_shape w1 k1 hS1).1
      have hS3 := (write_preserves_spl_shape w2 k2 hS2).1
      have hS4 := (write_preserves_spl_shape w3 k3 hS3).1
      have hS5 := (write_preserves_spl_shape w4 k4 hS4).1
      have hS6 := (write_preserves_spl_shape w5 k5 hS5).1
      have hS7 := (write_preserves_spl_shape w6 k6 hS6).1
      have hS8 := (write_preserves_spl_shape w7 k7 hS7).1
      have hM1 := write_preserves_mint_decimals_of_hi_gt82 w0 (by decide) hMintAtS0
      have hM2 := write_preserves_mint_decimals_of_hi_gt82 w1 (by decide) hM1
      have hM3 := write_preserves_mint_decimals_of_hi_gt82 w2 (by decide) hM2
      have hM4 := write_preserves_mint_decimals_of_hi_gt82 w3 (by decide) hM3
      have hM5 := write_preserves_mint_decimals_of_hi_gt82 w4 (by decide) hM4
      have hM6 := write_preserves_mint_decimals_of_hi_gt82 w5 (by decide) hM5
      have hM7 := write_preserves_mint_decimals_of_hi_gt82 w6 (by decide) hM6
      have hM8 := write_preserves_mint_decimals_of_hi_gt82 w7 (by decide) hM7
      exact ⟨(write_preserves_spl_shape w8 k8 hS8).1,
        write_preserves_mint_decimals_of_hi_gt82 w8 (by decide) hM8⟩

/-- Combined genesis derivation from real width-24 `AS2I` execution: derives `spec.valid`,
`v = spec.toVault`, `spec.invariant sInit`, `NoPoolCheckpointsAt24 p sInit`, and
`EmptyPoolLanesAt24 p masterKey sInit` simultaneously. -/
theorem as2i_genesis_derives_all {p sys cb rb cl masterKey sPre sInit}
    {spec : VaultCustodySpec p} {v : Vault}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (g : As2iGenesis24 p sys spec v cb cl sPre sInit) :
    spec.valid ∧
    v = spec.toVault ∧
    spec.invariant sInit ∧
    NoPoolCheckpointsAt24 p sInit ∧
    EmptyPoolLanesAt24 p masterKey sInit :=
  ⟨as2i_genesis_derives_valid g,
   as2i_genesis_derives_vaultEq g,
   as2i_genesis_derives_inv0 sdk g,
   as2i_genesis_derives_noPoolCheckpoints g,
   as2i_genesis_derives_emptyPoolLanes sdk g⟩

/-- Post-genesis authenticated chronological history: identical to `AuthenticatedHistoryW24`
except that its `nil` constructor accepts NO `NoPoolCheckpointsAt24` and NO `EmptyPoolLanesAt24`
premises (both are derived from the preceding real `AS2I` genesis execution in
`AuthenticatedHistoryFromAs2iW24`). -/
inductive AuthenticatedHistoryPostW24 {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (spec : VaultCustodySpec E.pool.pid)
    (masterKey : PK) (sSample : Sample R h Q) (sInit : State) :
    State → (Fin 8 → List Digest24) → List (Fin 8 → List Digest24) →
    List Event → List LedgerEvent24 → (Nat → Option (Fin k)) → Prop where
  | nil :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sInit (fun _ => []) [] [] [] (fun _ => none)
  | init {sCur sNext lanes cks es events offers funding} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.init funding) →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext lanes cks (es ++ [.init funding]) events offers
  | deposit {sCur sNext lanes cks es events offers amt laneId owner val assetId salt} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.deposit amt) →
      As2dDepositLink24 spec E.pool.cb E.pool.cl masterKey sCur sNext amt laneId owner val assetId salt →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext
        (Function.update lanes laneId
          (lanes laneId ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment owner (val.val : M24) assetId salt)
            zeroDigest24 false]))
        cks
        (es ++ [.deposit amt])
        (events ++ [.deposit laneId owner val assetId salt])
        offers
  | checkpoint {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext .checkpoint →
      As2cCheckpointLink24 E.pool.pid E.pool.cb E.pool.cl masterKey sCur sNext →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext lanes (cks ++ [lanes])
        (es ++ [.checkpoint]) (events ++ [.checkpoint lanes]) offers
  | spend {sCur sNext lanes cks es events offers q i laneId} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      processAtPhysicalW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
        sCur sNext (.spend q) →
      Asq2SpendLink24 E.pool.pid E.pool.cb E.pool.cl sCur sNext q laneId →
      Asq2ExecutedCallAuth24 E sSample sCur sNext q i →
      (hVal : V2.Sound.IOP.Payment.validate (E.offer sSample i).pay =
        some (E.offer sSample i).pay.toStatement) →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext
        (match terminalPairLeaf24 modelPoseidon24Ops
            (publicPaymentOfValidated (E.offer sSample i).pay _ hVal) with
         | some lf => Function.update lanes laneId (lanes laneId ++ [lf])
         | none => lanes)
        cks
        (es ++ [.spend q])
        (events ++ [.terminal laneId (publicPaymentOfValidated (E.offer sSample i).pay _ hVal)])
        (fun idx => if idx = events.length then some i else offers idx)
  | nonPool {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      AtomPoolOwnerWriteRow24 E.pool.pid sCur sNext →
      NonPoolNoPoolOwnedForgeRow24 E.pool.pid sCur sNext →
      (match spec with
       | .native _ => True
       | .spl token system incinerator sv initial =>
           SplR4_NonPoolSplTokenCustody24 E.pool.pid token system incinerator sv initial sCur sNext ∧
           NonPoolSplMintDecimalsRow24 token sv sCur sNext) →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers
  | fees {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      PreprocessFeePayerOwnerRow24 E.pool.sys sCur sNext →
      (spec.toVault.native = true → (sCur spec.toVault.key).copied_owner ≠ E.pool.sys) →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers
  | rollback {sCur sNext lanes cks es events offers} :
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sCur lanes cks es events offers →
      FailedTransactionRollbackRow24 E.pool.sys sCur sNext →
      (spec.toVault.native = true → (sCur spec.toVault.key).copied_owner ≠ E.pool.sys) →
      AuthenticatedHistoryPostW24 E spec masterKey sSample sInit
        sNext lanes cks es events offers

/-- Lift `AuthenticatedHistoryPostW24` to `AuthenticatedHistoryW24` once `NoPoolCheckpointsAt24`
and `EmptyPoolLanesAt24` are derived from `As2iGenesis24`. -/
theorem AuthenticatedHistoryPostW24.toAuthenticatedHistoryW24 {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (hNoCk : NoPoolCheckpointsAt24 E.pool.pid sInit)
    (hEmpty : EmptyPoolLanesAt24 E.pool.pid masterKey sInit)
    (hPost : AuthenticatedHistoryPostW24 E spec masterKey sSample sInit sFinal lanes cks es events offers) :
    AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers := by
  induction hPost with
  | nil => exact .nil hNoCk hEmpty
  | init _ hStep ih => exact .init ih hStep
  | deposit _ hStep hDep ih => exact .deposit ih hStep hDep
  | checkpoint _ hStep hCk ih => exact .checkpoint ih hStep hCk
  | spend _ hStep hSp hAuth hVal ih => exact .spend ih hStep hSp hAuth hVal
  | nonPool _ hA hN hS ih => exact .nonPool ih hA hN hS
  | fees _ hF hNv ih => exact .fees ih hF hNv
  | rollback _ hR hNv ih => exact .rollback ih hR hNv

/-- Authenticated chronological history starting from a real width-24 `AS2I` pool initialisation
(`As2iGenesis24`) executed on a freshly deployed Pool program (`PreGenesisDeployment24`).
Eliminates `inv0`, `vaultEq`, `NoPoolCheckpointsAt24`, and `EmptyPoolLanesAt24` as premises. -/
structure AuthenticatedHistoryFromAs2iW24 {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (spec : VaultCustodySpec E.pool.pid)
    (masterKey : PK) (sSample : Sample R h Q) (sPre sInit sFinal : State)
    (lanes : Fin 8 → List Digest24) (cks : List (Fin 8 → List Digest24))
    (es : List Event) (events : List LedgerEvent24) (offers : Nat → Option (Fin k)) : Prop where
  genesis : As2iGenesis24 E.pool.pid E.pool.sys spec E.pool.vault E.pool.cb E.pool.cl sPre sInit
  post : AuthenticatedHistoryPostW24 E spec masterKey sSample sInit sFinal lanes cks es events offers

theorem AuthenticatedHistoryFromAs2iW24.toAuthenticatedHistoryW24 {R I V : Type} {h m Q k : ℕ}
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK} {sSample : Sample R h Q} {sPre sInit sFinal : State}
    {lanes : Fin 8 → List Digest24} {cks : List (Fin 8 → List Digest24)}
    {es : List Event} {events : List LedgerEvent24} {offers : Nat → Option (Fin k)}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hHist : AuthenticatedHistoryFromAs2iW24 E spec masterKey sSample sPre sInit sFinal
      lanes cks es events offers) :
    AuthenticatedHistoryW24 E spec masterKey sSample sInit sFinal lanes cks es events offers :=
  hHist.post.toAuthenticatedHistoryW24
    (as2i_genesis_derives_noPoolCheckpoints hHist.genesis)
    (as2i_genesis_derives_emptyPoolLanes sdk hHist.genesis)

#print axioms as2d_deposit_link_refines_model
#print axioms checkpointLanesRootMatch_of_allPoolLanesAuthentic
#print axioms as2c_checkpoint_link_global_root_matches
#print axioms asq2_execution_verify_return_data_refines_model
#print axioms authenticated_checkpoint_global_roots_match
#print axioms lane_decode_magic_take8
#print axioms lane_decode_size_and_magic
#print axioms lane_decode_zero_false
#print axioms decode_encode_lane_state_24_eq
#print axioms incrementalMerkleTree24_empty_inv
#print axioms allPoolLanesAuthentic_preserved_nonPool
#print axioms allPoolLanesAuthentic_preserved_fees
#print axioms allPoolLanesAuthentic_preserved_rollback
#print axioms authorised_of_asq2ExecutedCallAuth24
#print axioms epsPairLeaf24_nonneg
#print axioms epsPairLeaf24_le_epsP2Coll24Real
#print axioms epsPairLeaf24_le_simple
#print axioms epsP2Coll24Real_le_simple
#print axioms epsPairLeaf24_numerical
#print axioms epsP2Coll24Real_le_level
#print axioms inv_pow160_le_epsP2Coll24Real_2_96
#print axioms build_stmt_boxed_w24_payment
#print axioms decode_digest24_canonical_pool_eq_verifier
#print axioms pool_verifier_payment_decode_agree
#print axioms pool_verifier_request_payment_agree
#print axioms plan_custody_transfers_w24_payout_eq
#print axioms payout_and_nullifier_of_authorised
#print axioms serial_eq_of_authorised_nullifier_eq
#print axioms spendRelation_of_extracted
#print axioms native_poolSpendScaleMatch_of_processAtPhysicalW24
#print axioms spl_poolSpendScaleMatch_of_processAtPhysicalW24
#print axioms asq2_master_eq_of_checkpoint_provenance
#print axioms checkpoint_decode_magic_take8
#print axioms checkpoint_decode_size_and_magic
#print axioms checkpoint_decode_zero_false
#print axioms checkpoint_provenance_impossible_without_no_forge
#print axioms allPoolCheckpointsAuthentic_of_noPoolCheckpoints
#print axioms allPoolCheckpointsAuthentic_preserved_nonPool
#print axioms allPoolCheckpointsAuthentic_preserved_fees
#print axioms allPoolCheckpointsAuthentic_preserved_rollback
#print axioms allPoolCheckpointsAuthentic_preserved_nonCkWrite
#print axioms as2d_execution_of_processAtPhysicalW24
#print axioms as2c_execution_of_processAtPhysicalW24
#print axioms decode_and_validate_inputs_w24_ckpt_and_lane
#print axioms asq2_execution_of_processAtPhysicalW24
#print axioms authorised_anchor_matches_pool_checkpoint
#print axioms orderedLedgerBridge_of_authenticated
#print axioms ordered_utxo_and_vault_conservation
#print axioms ordered_utxo_and_vault_conservation_of_authenticated
#print axioms ordered_spl_utxo_and_vault_conservation
#print axioms ordered_native_utxo_and_vault_conservation
#print axioms seqPoseidon2Break24_mass_le
#print axioms As2iGenesis24.toProcessAtPhysicalW24
#print axioms as2i_genesis_derives_valid
#print axioms as2i_genesis_derives_vaultEq
#print axioms as2i_genesis_derives_noPoolCheckpoints
#print axioms as2i_genesis_derives_emptyPoolLanes
#print axioms as2i_genesis_derives_inv0
#print axioms as2i_genesis_derives_all
#print axioms AuthenticatedHistoryPostW24.toAuthenticatedHistoryW24
#print axioms AuthenticatedHistoryFromAs2iW24.toAuthenticatedHistoryW24

end V2.Funds11

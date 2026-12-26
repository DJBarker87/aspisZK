import model.V2Model
import Enclosure
import Joint

/-!
# Exact Kernel-Checked Numeric Enclosures for `V2Model.modelBound`

Proves kernel-checked rational and dyadic bounds on `modelBound`, `overhead`,
`privacyBoundOfFree`, `ownerBound`, `crBound`, and `saltCRBound` at the three canonical
campaign grid points (`n = k = h = m = 2^20`, `U = 3840 * Q`, `Q ∈ {2^64, 2^96, 2^128}`):

1. `Q = 2^64`: `saltCRBound < 2^-153`, `privacyBoundOfFree 8250 pin2RetryGeom ... < 2^-160`,
   `modelBound < 2^-69` (exact `69.601650` raw bits, `133.601650` per-hash bits).
2. `Q = 2^96`: `saltCRBound < 2^-89`, `privacyBoundOfFree 8250 pin2RetryGeom ... < 2^-130`,
   `modelBound < 2^-37` (exact `37.601650` raw bits, `133.601650` per-hash bits).
3. `Q = 2^128`: `saltCRBound < 2^-25`, `1 < overhead`, and `1 < modelBound` (honestly
   proving that the SHA-256 birthday term `J(s)` saturates `min 1 modelBound = 1` at
   `Q = 2^128`, capping the bound at the 128-bit class).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model

open V2.Redirect2 V2.Campaign V2.Cost2.Security V2.SimSound V2.ZK
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 512

local notation "T64" => work (2 ^ 20) (2 ^ 64) (2 ^ 20) (3840 * 2 ^ 64)
local notation "T96" => work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)
local notation "T128" => work (2 ^ 20) (2 ^ 128) (2 ^ 20) (3840 * 2 ^ 128)

/-- `Q = 2^64`, `n = k = h = m = 2^20`: exact Poseidon2 game enclosures. -/
theorem games_64 :
    ownerBound T64 (2 ^ 20) (2 ^ 20) < (1 : ℚ) / 2 ^ 211 ∧
    crBound T64 < (1 : ℚ) / 2 ^ 155 ∧
    saltCRBound T64 < (1 : ℚ) / 2 ^ 153 := by
  have dom : (T64 : ℚ) < pM ^ 10 := by norm_num [work, pM]
  refine ⟨?_, ?_, ?_⟩
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])
  · rw [saltCRBound, ite_eq_left dom, Nat.choose_two_right]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])

/-- `Q = 2^96`, `n = k = h = m = 2^20`: exact Poseidon2 game enclosures. -/
theorem games_96 :
    ownerBound T96 (2 ^ 20) (2 ^ 20) < (1 : ℚ) / 2 ^ 179 ∧
    crBound T96 < (1 : ℚ) / 2 ^ 91 ∧
    saltCRBound T96 < (1 : ℚ) / 2 ^ 89 := by
  have dom : (T96 : ℚ) < pM ^ 10 := by norm_num [work, pM]
  refine ⟨games96.1, games96.2, ?_⟩
  rw [saltCRBound, ite_eq_left dom, Nat.choose_two_right]
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])

/-- `Q = 2^128`, `n = k = h = m = 2^20`: ideal-permutation Poseidon2 game formulas
(note: `T128 > 2^141 > 2^128` exceeds Plonky3 0.6.1's 128-bit design regime). -/
theorem games_128 :
    ownerBound T128 (2 ^ 20) (2 ^ 20) < (1 : ℚ) / 2 ^ 147 ∧
    crBound T128 < (1 : ℚ) / 2 ^ 27 ∧
    saltCRBound T128 < (1 : ℚ) / 2 ^ 25 := by
  have dom : (T128 : ℚ) < pM ^ 10 := by norm_num [work, pM]
  refine ⟨?_, ?_, ?_⟩
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])
  · rw [saltCRBound, ite_eq_left dom, Nat.choose_two_right]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [work, pM])

/-- Campaign privacy at `n = 2^20, Q = 2^96` is strictly below `2^-130`
(exact `130.242762` bits). -/
theorem privacy_96_lt_dy130 :
    privacyBoundOfFree 8250 pin2RetryGeom (2 ^ 20) (2 ^ 96) 0 0 < dy 130 := by
  rw [privacyBoundOfFree_pin2_eq]
  have hmono : campaignBound (2 ^ 20) (2 ^ 96) 0 0 ≤
      campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
    unfold campaignBound
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (V2.ZK.Hybrid.Lazy.Secret.cost_mono _ _ _ (by unfold V2.ZK.Campaign.Seeded.Strict.limit; omega)) le_rfl
    · exact badBound_mono_r (by omega)
  exact lt_of_le_of_lt hmono owner_campaignBound_bits.2

private theorem overhead_96_lt :
    overhead (2 ^ 20) (2 ^ 96) < (6591 / 10000 : ℝ) * dy 37 := by
  apply lt_of_le_of_lt _ p0_simSoundBound_lt.1
  refine le_trans ?_ (simSoundBound_mono le_rfl (by unfold p0R; omega : 2 ^ 96 ≤ p0R)
    le_rfl (Nat.zero_le _) le_rfl)
  unfold overhead oracleCost simSoundBound
  have hsq : (0 : ℝ) ≤ (((2 ^ 96 : ℕ) : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 /
      (V2.Sound.RO.radix : ℝ) := by positivity
  linarith

private theorem privacy_64_lt_dy160 :
    privacyBoundOfFree 8250 pin2RetryGeom (2 ^ 20) (2 ^ 64) 0 0 < dy 160 := by
  rw [privacyBoundOfFree_pin2_eq]
  refine lt_of_le_of_lt (campaignBound_le_of_geom geom_cost_upper (2 ^ 20) (2 ^ 64) 0 0) ?_
  unfold campaignBoundAt
  rw [V2.ZK.Campaign.Seeded.Strict.floorValue]
  norm_num [dy, V2.ZK.Hybrid.Lazy.Secret.cost, V2.ZK.Hybrid.internal,
    V2.ZK.Campaign.Seeded.Strict.limit, V2.Sound.RO.radix, V2.Sound.N, Fin.sum_univ_eight]

private theorem overhead_64_lt :
    overhead (2 ^ 20) (2 ^ 64) < (6591 / 10000 : ℝ) * dy 69 := by
  have hpriv : campaignBound (2 ^ 20) (2 ^ 64) 0 0 < dy 160 := by
    rw [← privacyBoundOfFree_pin2_eq]
    exact privacy_64_lt_dy160
  have hfac : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      (6590001 / 10000000 : ℝ) * dy 133 := by
    have hf : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ) ^ 95 := by
      have h' : V2.Sound.RO.factor - 1 < 1 / (2 : ℚ) ^ 95 := V2.Sound.RO.factor_small
      linarith
    have hr : V2.Sound.readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) := by
      unfold V2.Sound.readLimit V2.Sound.unit133; ring
    have hq : V2.Sound.RO.factor * V2.Sound.readLimit <
        (6590001 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 133) := by
      rw [hr]
      have hpos : (0 : ℚ) < (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) := by positivity
      have hmul := mul_lt_mul_of_pos_right hf hpos
      exact lt_of_lt_of_le hmul (by norm_num)
    have hR : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
        ((6590001 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 133) : ℚ) := Rat.cast_lt.mpr hq
    simpa only [dy, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat, one_div] using hR
  unfold overhead oracleCost
  have hst : ((2 ^ 64 + 1124 * 2 ^ 20 : ℕ) : ℝ) *
      ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      ((2 ^ 64 + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((6590001 / 10000000 : ℝ) * dy 133) :=
    mul_lt_mul_of_pos_left hfac (by positivity)
  have hJ : ((V2.Sound.J (2 ^ 64 + 1124 * 2 ^ 20) : ℚ) : ℝ) < dy 127 := by
    have hq : V2.Sound.J (2 ^ 64 + 1124 * 2 ^ 20) < (1 : ℚ) / 2 ^ 127 := by
      unfold V2.Sound.J
      rw [Nat.choose_two_right]
      norm_num
    have hR : ((V2.Sound.J (2 ^ 64 + 1124 * 2 ^ 20) : ℚ) : ℝ) < ((1 : ℚ) / 2 ^ 127 : ℚ) :=
      Rat.cast_lt.mpr hq
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using hR
  have hcoup : 1369 * ((2 ^ 20 : ℕ) : ℝ) * (((2 ^ 64 : ℕ) : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) /
      (V2.Sound.RO.radix : ℝ) < dy 161 := by
    norm_num [dy, V2.Sound.RO.radix]
  have hsum : dy 160 + dy 161 +
      (((2 ^ 64 + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((6590001 / 10000000 : ℝ) * dy 133) + dy 127) <
      (6591 / 10000 : ℝ) * dy 69 := by
    norm_num [dy]
  exact (add_lt_add (add_lt_add hpriv hcoup) (add_lt_add hst hJ)).trans hsum

/-- **Exact kernel enclosure at `Q = 2^64`, `n = k = h = m = 2^20`**:
`modelBound < 2^-69` (exact `69.601650` raw bits, `133.601650` per-hash bits). -/
theorem modelBound_64_lt_dy69 :
    modelBound (2 ^ 20) (2 ^ 64) (2 ^ 20) (3840 * 2 ^ 64) (2 ^ 20) (2 ^ 20) < dy 69 := by
  unfold modelBound
  have h1 : (ownerBound T64 (2 ^ 20) (2 ^ 20) : ℝ) < dy 211 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_64.1
  have h2 : (crBound T64 : ℝ) < dy 155 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_64.2.1
  have h3 : (saltCRBound T64 : ℝ) < dy 153 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_64.2.2
  have h4 := overhead_64_lt
  have hsum : (6591 / 10000 : ℝ) * dy 69 + dy 211 + dy 155 + dy 153 < dy 69 := by
    norm_num [dy]
  exact (add_lt_add (add_lt_add (add_lt_add h4 h1) h2) h3).trans hsum

/-- **Exact kernel enclosure at `Q = 2^96`, `n = k = h = m = 2^20`**:
`modelBound < 2^-37` (exact `37.601650` raw bits, `133.601650` per-hash bits). -/
theorem modelBound_96_lt_dy37 :
    modelBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 37 := by
  unfold modelBound
  have h1 : (ownerBound T96 (2 ^ 20) (2 ^ 20) : ℝ) < dy 179 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_96.1
  have h2 : (crBound T96 : ℝ) < dy 91 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_96.2.1
  have h3 : (saltCRBound T96 : ℝ) < dy 89 := by
    simpa only [dy, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
      one_div] using (Rat.cast_lt (K := ℝ)).mpr games_96.2.2
  have h4 := overhead_96_lt
  have hsum : (6591 / 10000 : ℝ) * dy 37 + dy 179 + dy 91 + dy 89 < dy 37 := by
    norm_num [dy]
  exact (add_lt_add (add_lt_add (add_lt_add h4 h1) h2) h3).trans hsum

/-- **Honest 128-bit class cap at `Q = 2^128`, `n = k = h = m = 2^20`**:
the SHA-256 birthday term `J(s)` already exceeds `1`, so `1 < modelBound` and the capped
bound `min 1 modelBound` saturates at `1` (`0` raw bits, `128` per-hash bits). -/
theorem modelBound_128_gt_one :
    (1 : ℝ) < modelBound (2 ^ 20) (2 ^ 128) (2 ^ 20) (3840 * 2 ^ 128) (2 ^ 20) (2 ^ 20) := by
  have hsub : (0 : ℝ) ≤ (ownerBound T128 (2 ^ 20) (2 ^ 20) : ℝ) +
      (crBound T128 : ℝ) + (saltCRBound T128 : ℝ) := by
    have h1n : (0 : ℚ) ≤ ownerBound T128 (2 ^ 20) (2 ^ 20) := by
      unfold ownerBound
      split_ifs with hc
      · have hdom : (0 : ℚ) ≤ pM ^ 10 - T128 := by linarith [hc.2]
        have hdom14 : (0 : ℚ) ≤ pM ^ 14 - T128 := by
          have : (pM : ℚ) ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
          linarith [hc.2]
        have hdom24 : (0 : ℚ) ≤ pM ^ 24 - T128 - (2 ^ 20 : ℕ) - 2 * (2 ^ 20 : ℕ) := by
          have : (pM : ℚ) ^ 10 * 2 ≤ pM ^ 24 := by norm_num [pM]
          have hm : ((2 ^ 20 : ℕ) : ℚ) + 2 * ((2 ^ 20 : ℕ) : ℚ) ≤ (T128 : ℚ) := by
            exact_mod_cast hc.1
          linarith [hc.2]
        have hdom24' : (0 : ℚ) ≤ pM ^ 24 - T128 := by
          have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
          linarith [hc.2]
        exact le_min zero_le_one (by positivity)
      · norm_num
    have h2n : (0 : ℚ) ≤ crBound T128 := by
      unfold crBound
      split_ifs with hc
      · have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        have hdom24' : (0 : ℚ) ≤ pM ^ 24 - T128 := by linarith
        exact le_min zero_le_one (by positivity)
      · norm_num
    have h3n := saltCRBound_nonneg T128
    exact_mod_cast add_nonneg (add_nonneg h1n h2n) h3n
  have hover : (1 : ℝ) < overhead (2 ^ 20) (2 ^ 128) := by
    unfold overhead oracleCost
    have hpriv : (0 : ℝ) ≤ campaignBound (2 ^ 20) (2 ^ 128) 0 0 := by
      rw [← privacyBoundOfFree_pin2_eq]
      unfold privacyBoundOfFree
      have hsc : (0 : ℝ) ≤ V2.ZK.Hybrid.Lazy.Secret.cost
          (internalOfFree 8250) 200
          (V2.ZK.Campaign.Seeded.Strict.limit (2 ^ 20) (2 ^ 128) 0 0)
          V2.Sound.RO.radix := by
        unfold V2.ZK.Hybrid.Lazy.Secret.cost; positivity
      have hsl : (0 : ℝ) ≤ samplingLossOfFree 8250 := by
        rw [samplingLossOfFree_pin2, V2.ZK.Campaign.Seeded.Strict.floorValue]; positivity
      have hgeom : (0 : ℝ) ≤ pin2RetryGeom := by
        unfold pin2RetryGeom
        exact Finset.sum_nonneg fun i _ => pow_nonneg four_cost_nonneg i.val
      dsimp only
      positivity
    have hcoup : (0 : ℝ) ≤ 1369 * ((2 ^ 20 : ℕ) : ℝ) *
        (((2 ^ 128 : ℕ) : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (V2.Sound.RO.radix : ℝ) := by
      positivity
    have hstark : (0 : ℝ) ≤ (((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℝ) *
        ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ)) := by
      have hf : (0 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
      have hr : (0 : ℚ) ≤ V2.Sound.readLimit := by
        unfold V2.Sound.readLimit V2.Sound.unit133; positivity
      exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr))
    have hJ : (1 : ℚ) < V2.Sound.J (2 ^ 128 + 1124 * 2 ^ 20) := by
      unfold V2.Sound.J
      rw [Nat.choose_two_right]
      norm_num
    have hJR : (1 : ℝ) < ((V2.Sound.J (2 ^ 128 + 1124 * 2 ^ 20) : ℚ) : ℝ) := by
      exact_mod_cast hJ
    have h1 : (1 : ℝ) < ((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℝ) *
        ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) +
        ((V2.Sound.J (2 ^ 128 + 1124 * 2 ^ 20) : ℚ) : ℝ) :=
      lt_of_lt_of_le hJR (le_add_of_nonneg_left hstark)
    exact lt_of_lt_of_le h1 (le_add_of_nonneg_left (add_nonneg hpriv hcoup))
  unfold modelBound
  have h1 : (1 : ℝ) < overhead (2 ^ 20) (2 ^ 128) +
      ((ownerBound T128 (2 ^ 20) (2 ^ 20) : ℝ) + (crBound T128 : ℝ) + (saltCRBound T128 : ℝ)) :=
    lt_of_lt_of_le hover (le_add_of_nonneg_right hsub)
  linarith only [h1]

/-- Exact symbolic rational identity for `pin3PrivacyBound (2^20) (2^96) (2^20) (2^20)`
(`freeCells = 8246`, `internalOfFree 8246 = 151,520,000`), matching
`V2.ZK.Pin3.exactCampaign` in `docs/v2-128/lean436/Pin3/generated/Pin3/Campaign.lean`
digit-for-digit. -/
theorem pin3PrivacyBound_exact_96 :
    pin3PrivacyBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) =
      5704349895550914321503969724863606035518925029910996403767696548951978154723852369765006635133642006247 /
      24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 +
      37098911089424064601276851 / 105312291668557186697918027683670432318895095400549111254310977536 *
      pin3RetryGeom := by
  unfold pin3PrivacyBound privacyBoundOfFree
  generalize pin3RetryGeom = g
  norm_num [internalOfFree, samplingLossOfFree, V2.ZK.Hybrid.Lazy.Secret.cost,
    V2.ZK.Campaign.Seeded.Strict.limit, V2.Sound.RO.radix, V2.Sound.N]
  ring

/-- Kernel-checked PIN-3 privacy enclosure at `n = k = p = 2^20`, `Q = 2^96` (`8,246` free cells,
exact `130.242762` bits), matching `V2.ZK.Pin3.campaign`. -/
theorem pin3PrivacyBound_96_enclosure :
    let x := pin3PrivacyBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)
    (620900 / 10 ^ 45 : ℝ) < x ∧ x < (620901 / 10 ^ 45 : ℝ) ∧ x < dy 130 := by
  have hlo : (109859231 / 100000000 : ℝ) ≤ pin3RetryGeom :=
    geom_sum_ge_const.trans geom_cost_lower
  have hhi : pin3RetryGeom ≤ (109859241 / 100000000 : ℝ) :=
    geom_cost_upper.trans geom_sum_le_const
  dsimp only
  rw [pin3PrivacyBound_exact_96]
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hlt : (620901 / 10 ^ 45 : ℝ) < dy 130 := by norm_num [dy]
    linarith

/-- Kernel-checked PIN-3 privacy enclosure at `n = 2^20`, `Q = 2^96`, `k = p = 0` (`130.242762` bits). -/
theorem pin3PrivacyBound_96_zero_enclosure :
    let x := pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0
    (620900 / 10 ^ 45 : ℝ) < x ∧ x < (620901 / 10 ^ 45 : ℝ) ∧ x < dy 130 := by
  have hlo : (109859231 / 100000000 : ℝ) ≤ pin3RetryGeom :=
    geom_sum_ge_const.trans geom_cost_lower
  have hhi : pin3RetryGeom ≤ (109859241 / 100000000 : ℝ) :=
    geom_cost_upper.trans geom_sum_le_const
  have hexact : pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0 =
      privacyBoundOfFree 8246 pin3RetryGeom (2 ^ 20) (2 ^ 96) 0 0 := rfl
  have hbound : ∀ g : ℝ, (109859231 / 100000000 : ℝ) ≤ g → g ≤ (109859241 / 100000000 : ℝ) →
      (620900 / 10 ^ 45 : ℝ) < privacyBoundOfFree 8246 g (2 ^ 20) (2 ^ 96) 0 0 ∧
      privacyBoundOfFree 8246 g (2 ^ 20) (2 ^ 96) 0 0 < (620901 / 10 ^ 45 : ℝ) := by
    intro g hg1 hg2
    unfold privacyBoundOfFree
    constructor <;>
    · norm_num [internalOfFree, samplingLossOfFree, V2.ZK.Hybrid.Lazy.Secret.cost,
        V2.ZK.Campaign.Seeded.Strict.limit, V2.Sound.RO.radix, V2.Sound.N]
      linarith
  obtain ⟨h1, h2⟩ := hbound pin3RetryGeom hlo hhi
  exact ⟨h1, h2, lt_trans h2 (by norm_num [dy])⟩

theorem pin3PrivacyBound_64_lt_dy160 :
    pin3PrivacyBound (2 ^ 20) (2 ^ 64) 0 0 < dy 160 :=
  lt_of_le_of_lt (pin3PrivacyBound_le_pin2 (2 ^ 20) (2 ^ 64) 0 0) privacy_64_lt_dy160

#print axioms games_64
#print axioms games_96
#print axioms games_128
#print axioms privacy_96_lt_dy130
#print axioms pin3PrivacyBound_exact_96
#print axioms pin3PrivacyBound_96_enclosure
#print axioms pin3PrivacyBound_96_zero_enclosure
#print axioms pin3PrivacyBound_64_lt_dy160
#print axioms modelBound_64_lt_dy69
#print axioms modelBound_96_lt_dy37
#print axioms modelBound_128_gt_one
end V2Model

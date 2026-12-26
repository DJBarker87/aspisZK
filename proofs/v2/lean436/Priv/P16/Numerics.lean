import Priv.P16.SimSound
import Priv.P14.Owner

noncomputable section
namespace V2.SimSound
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ### Exact rational & dyadic numerics for V2 simulation soundness (`P16`)

Evaluates `simSoundBound n r q k p` at the V2 owner campaign budget
(`q = 2^96`, `n = k = p = 2^20`, `r ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20`) and at the
pure-oracle budget (`p = 0`, `r ≤ 2^96 + 1369 * 2^20`), establishing:

1. Simulation + coupling + programming-collision overhead:
   `campaignBound + 1369 * n * (r + 1124 * n) / 2^256 < (55 / 100) * 2^-128 < 2^-128`
   (specifically `< 2^-128.86`, with `campaignBound < 2^-130` and coupling/programming
   `< 2^-129.58`).
2. Pure-oracle collision + `J(r + 1124 * n)` overhead: `< 2^-62`.
3. Total raw failure probability at `q = 2^96, n = k = p = 2^20`:
   `simSoundBound < (6591 / 10000) * 2^-37 < 2^-37.60` (`^5 < 2^-188`).
4. Work-normalised security (`simSoundBound / 2^96`):
   `simSoundBound / 2^96 < (6591 / 10000) * 2^-133 < 2^-133.60` (`^5 < 2^-668`),
   exceeding 133.60 work-normalised bits (and 128 bits with > 5.60 bits of headroom).
-/

def ownerR : ℕ := 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20
def ownerQ : ℕ := ownerR + 1124 * 2 ^ 20

def p0R : ℕ := 2 ^ 96 + 1369 * 2 ^ 20
def p0Q : ℕ := p0R + 1124 * 2 ^ 20

private theorem factor_readLimit_lt :
    ((factor * readLimit : ℚ) : ℝ) < (1 + 1 / (2 : ℝ) ^ 95) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133)) := by
  have hfs : factor < 1 + 1 / (2 : ℚ) ^ 95 := by linarith only [factor_small]
  have hrl_pos : (0 : ℚ) < readLimit := by
    unfold readLimit unit133; positivity
  have hq : factor * readLimit < (1 + 1 / (2 : ℚ) ^ 95) * ((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) := by
    unfold readLimit unit133
    exact mul_lt_mul_of_pos_right hfs hrl_pos
  have hR : ((factor * readLimit : ℚ) : ℝ) <
      (((1 + 1 / (2 : ℚ) ^ 95) * ((659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa using hR

private theorem factor_readLimit_nonneg : (0 : ℝ) ≤ ((factor * readLimit : ℚ) : ℝ) := by
  have h1 : (0 : ℚ) ≤ factor := by
    unfold factor
    exact le_max_of_le_left (le_max_of_le_left (by norm_num))
  have h2 : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
  exact_mod_cast mul_nonneg h1 h2

private theorem J_le_formula (s : ℕ) :
    ((J s : ℚ) : ℝ) ≤ (3 * (s : ℝ) ^ 2 + 2 * (s : ℝ)) / (2 * (2 : ℝ) ^ 256) := by
  have hchoose : (s.choose 2 : ℚ) ≤ ((s : ℚ) ^ 2) / 2 := by
    rw [Nat.choose_two_right]
    have hmul : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
    have hq : ((s * (s - 1) / 2 : ℕ) : ℚ) ≤ ((s * (s - 1) : ℕ) : ℚ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
      exact_mod_cast Nat.div_mul_le_self (s * (s - 1)) 2
    have hq2 : ((s * (s - 1) : ℕ) : ℚ) / 2 ≤ ((s : ℚ) ^ 2) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [sq]
      exact_mod_cast hmul
    exact hq.trans hq2
  have hJ : J s ≤ (3 * (s : ℚ) ^ 2 + 2 * (s : ℚ)) / (2 * (2 : ℚ) ^ 256) := by
    unfold J
    have hnum : (s.choose 2 : ℚ) + (s : ℚ) * ((s : ℚ) + 1) ≤ (3 * (s : ℚ) ^ 2 + 2 * (s : ℚ)) / 2 := by
      linarith only [hchoose]
    calc ((s.choose 2 : ℚ) + (s : ℚ) * ((s : ℚ) + 1)) / (2 : ℚ) ^ 256
        ≤ ((3 * (s : ℚ) ^ 2 + 2 * (s : ℚ)) / 2) / (2 : ℚ) ^ 256 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (3 * (s : ℚ) ^ 2 + 2 * (s : ℚ)) / (2 * (2 : ℚ) ^ 256) := by ring
  have hR : ((J s : ℚ) : ℝ) ≤ (((3 * (s : ℚ) ^ 2 + 2 * (s : ℚ)) / (2 * (2 : ℚ) ^ 256) : ℚ) : ℝ) := by
    exact_mod_cast hJ
  simpa using hR

private theorem J_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : ((J s₁ : ℚ) : ℝ) ≤ ((J s₂ : ℚ) : ℝ) := by
  have hq : J s₁ ≤ J s₂ := by
    unfold J
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : (s₁.choose 2 : ℚ) ≤ (s₂.choose 2 : ℚ) := by
      exact_mod_cast Nat.choose_le_choose 2 h
    have hs : (s₁ : ℚ) ≤ (s₂ : ℚ) := by exact_mod_cast h
    have hm : (s₁ : ℚ) * ((s₁ : ℚ) + 1) ≤ (s₂ : ℚ) * ((s₂ : ℚ) + 1) :=
      mul_le_mul hs (by linarith) (by positivity) (by positivity)
    linarith
  exact_mod_cast hq

theorem simSoundBound_mono {n₁ n₂ r₁ r₂ q₁ q₂ k₁ k₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) (hk : k₁ ≤ k₂) (hp : p₁ ≤ p₂) :
    simSoundBound n₁ r₁ q₁ k₁ p₁ ≤ simSoundBound n₂ r₂ q₂ k₂ p₂ := by
  have hcb := campaignBound_mono hn hq hk hp
  have hnR : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn
  have hrR : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr
  have hQ_nat : r₁ + 1124 * n₁ ≤ r₂ + 1124 * n₂ := by omega
  have hQ_R : (r₁ : ℝ) + 1124 * (n₁ : ℝ) ≤ (r₂ : ℝ) + 1124 * (n₂ : ℝ) := by linarith
  have hQ_cast : ((r₁ + 1124 * n₁ : ℕ) : ℝ) ≤ ((r₂ + 1124 * n₂ : ℕ) : ℝ) := by exact_mod_cast hQ_nat
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  have ht2 : 1369 * (n₁ : ℝ) * ((r₁ : ℝ) + 1124 * (n₁ : ℝ)) / (radix : ℝ) ≤
      1369 * (n₂ : ℝ) * ((r₂ : ℝ) + 1124 * (n₂ : ℝ)) / (radix : ℝ) := by
    apply div_le_div_of_nonneg_right _ hrad
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hnR hQ_R (by positivity) (by positivity)) (by norm_num)
  have ht3 : ((r₁ : ℝ) + 1124 * (n₁ : ℝ)) ^ 2 / (radix : ℝ) ≤
      ((r₂ : ℝ) + 1124 * (n₂ : ℝ)) ^ 2 / (radix : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ_R 2) hrad
  have ht4 : ((r₁ + 1124 * n₁ : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) ≤
      ((r₂ + 1124 * n₂ : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_right hQ_cast factor_readLimit_nonneg
  have ht5 := J_mono hQ_nat
  unfold simSoundBound
  linarith

/-! ### Component bounds at the V2 owner campaign budget (`q = 2^96, n = k = p = 2^20`) -/

theorem owner_coupling_programming_lt :
    1369 * ((2 ^ 20 : ℕ) : ℝ) * ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) <
      (67 / 100 : ℝ) * dy 129 := by
  unfold ownerR dy radix
  norm_num

theorem owner_sim_overhead_lt :
    Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      1369 * ((2 ^ 20 : ℕ) : ℝ) * ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) <
      (55 / 100 : ℝ) * dy 128 := by
  have hcb := owner_campaignBound_enclosure.2
  have hcp := owner_coupling_programming_lt
  have hnum : (620901 / 10 ^ 45 : ℝ) + (67 / 100 : ℝ) * dy 129 < (55 / 100 : ℝ) * dy 128 := by
    unfold dy; norm_num
  linarith

theorem owner_collision_J_lt :
    ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 / (radix : ℝ) +
      ((J ownerQ : ℚ) : ℝ) < dy 62 := by
  have hJ := J_le_formula ownerQ
  have hnum : ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 / (radix : ℝ) +
      (3 * (ownerQ : ℝ) ^ 2 + 2 * (ownerQ : ℝ)) / (2 * (2 : ℝ) ^ 256) < dy 62 := by
    unfold ownerQ ownerR radix dy; norm_num
  linarith

theorem owner_per_query_lt :
    ((ownerQ : ℝ) * ((factor * readLimit : ℚ) : ℝ)) < (65901 / 100000 : ℝ) * dy 37 := by
  have hfr := factor_readLimit_lt
  have hQpos : (0 : ℝ) < (ownerQ : ℝ) := by unfold ownerQ ownerR; positivity
  have h1 := mul_lt_mul_of_pos_left hfr hQpos
  have hnum : (ownerQ : ℝ) * ((1 + 1 / (2 : ℝ) ^ 95) * ((659 / 1000 : ℝ) * (1 / (2 : ℝ) ^ 133))) <
      (65901 / 100000 : ℝ) * dy 37 := by
    unfold ownerQ ownerR dy; norm_num
  linarith

/-- Exact headline bound at the owner V2 campaign budget (`q = 2^96, n = k = p = 2^20, r = ownerR`):
raw failure probability `< (6591 / 10000) * 2^-37 < 2^-37.60`. -/
theorem owner_simSoundBound_lt :
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) < (6591 / 10000 : ℝ) * dy 37 := by
  unfold simSoundBound
  have h1 := owner_sim_overhead_lt
  have h2 := owner_collision_J_lt
  have h3 := owner_per_query_lt
  have hQeq : ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) = (ownerQ : ℝ) := rfl
  have hsum : (55 / 100 : ℝ) * dy 128 + dy 62 + (65901 / 100000 : ℝ) * dy 37 <
      (6591 / 10000 : ℝ) * dy 37 := by
    unfold dy; norm_num
  rw [show ownerR + 1124 * 2 ^ 20 = ownerQ from rfl]
  linarith

/-- Raw failure probability fractional bit bound: `simSoundBound^5 < 2^-188` (`> 37.60` bits raw
at `q = 2^96` queries). -/
theorem owner_simSoundBound_raw_bits :
    (simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20)) ^ 5 < dy 188 := by
  have hnn : 0 ≤ simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
    unfold simSoundBound
    have hcb : 0 ≤ Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
      le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 620900 / 10 ^ 45) owner_campaignBound_enclosure.1)
    have hfr := factor_readLimit_nonneg
    have hJ : 0 ≤ ((J (ownerR + 1124 * 2 ^ 20) : ℚ) : ℝ) := by
      unfold J; positivity
    have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
    have ht2 : 0 ≤ 1369 * ((2 ^ 20 : ℕ) : ℝ) * ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) := by
      positivity
    have ht3 : 0 ≤ ((ownerR : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) ^ 2 / (radix : ℝ) := by positivity
    have ht4 : 0 ≤ ((ownerR + 1124 * 2 ^ 20 : ℕ) : ℝ) * ((factor * readLimit : ℚ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hfr
    exact add_nonneg (add_nonneg (add_nonneg hcb ht2) ht3) (add_nonneg ht4 hJ)
  have hlt := pow_lt_pow_left₀ owner_simSoundBound_lt hnn (by decide : 5 ≠ 0)
  have hnum : ((6591 / 10000 : ℝ) * dy 37) ^ 5 < dy 188 := by
    unfold dy
    rw [mul_pow, inv_pow, ← pow_mul]
    have hpow : (2 : ℝ) ^ (37 * 5) * (2 : ℝ) ^ 3 = (2 : ℝ) ^ 188 := by rw [← pow_add]
    have hc : (6591 / 10000 : ℝ) ^ 5 < ((2 : ℝ) ^ 3)⁻¹ := by norm_num
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (37 * 5))⁻¹ := by positivity
    calc (6591 / 10000 : ℝ) ^ 5 * ((2 : ℝ) ^ (37 * 5))⁻¹
        < ((2 : ℝ) ^ 3)⁻¹ * ((2 : ℝ) ^ (37 * 5))⁻¹ := mul_lt_mul_of_pos_right hc hpos
      _ = ((2 : ℝ) ^ (37 * 5) * (2 : ℝ) ^ 3)⁻¹ := by rw [mul_inv, mul_comm]
      _ = ((2 : ℝ) ^ 188)⁻¹ := by rw [hpow]
  exact hlt.trans hnum

/-- Work-normalised security bound at `q = 2^96, n = k = p = 2^20`:
`simSoundBound / 2^96 < (6591 / 10000) * 2^-133 < 2^-133.60` (`^5 < 2^-668`, i.e.,
strictly more than 133.60 work-normalised bits of classical simulation soundness). -/
theorem owner_simSoundBound_work_normalised :
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) <
      (6591 / 10000 : ℝ) * dy 133 ∧
    (simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ)) ^ 5 < dy 668 ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) < dy 133 ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) < dy 128 := by
  have hlt := owner_simSoundBound_lt
  have h1 : simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ) <
      (6591 / 10000 : ℝ) * dy 133 := by
    have hdiv := div_lt_div_of_pos_right hlt (by positivity : (0 : ℝ) < (2 ^ 96 : ℝ))
    have heq : (6591 / 10000 : ℝ) * dy 37 / (2 ^ 96 : ℝ) = (6591 / 10000 : ℝ) * dy 133 := by
      unfold dy; rw [mul_div_assoc]; apply congrArg ((6591 / 10000 : ℝ) * ·)
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
    rwa [heq] at hdiv
  have h2 : (simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ)) ^ 5 < dy 668 := by
    rw [div_pow]
    have hraw := owner_simSoundBound_raw_bits
    have hdiv := div_lt_div_of_pos_right hraw (by positivity : (0 : ℝ) < ((2 ^ 96 : ℝ) ^ 5))
    have heq : dy 188 / (2 ^ 96 : ℝ) ^ 5 = dy 668 := by
      unfold dy; rw [← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rwa [heq] at hdiv
  have h133 : (6591 / 10000 : ℝ) * dy 133 < dy 133 := by
    have hpos : (0 : ℝ) < dy 133 := by unfold dy; positivity
    linarith
  have h128 : dy 133 < dy 128 := by
    unfold dy
    exact inv_strictAnti₀ (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide : 128 < 133))
  refine ⟨h1, h2, h1.trans h133, h1.trans (h133.trans h128)⟩

/-- Pure-oracle (`p = 0`) budget specialization (`q = 2^96, n = k = 2^20, p = 0, r = 2^96 + 1369 * 2^20`). -/
theorem p0_simSoundBound_lt :
    simSoundBound (2 ^ 20) p0R (2 ^ 96) (2 ^ 20) 0 < (6591 / 10000 : ℝ) * dy 37 ∧
    simSoundBound (2 ^ 20) p0R (2 ^ 96) (2 ^ 20) 0 / (2 ^ 96 : ℝ) < (6591 / 10000 : ℝ) * dy 133 := by
  have hmono : simSoundBound (2 ^ 20) p0R (2 ^ 96) (2 ^ 20) 0 ≤
      simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
    simSoundBound_mono le_rfl (by unfold p0R ownerR; omega) le_rfl le_rfl (Nat.zero_le _)
  have hlt := lt_of_le_of_lt hmono owner_simSoundBound_lt
  have hdiv := div_lt_div_of_pos_right hlt (by positivity : (0 : ℝ) < (2 ^ 96 : ℝ))
  have heq : (6591 / 10000 : ℝ) * dy 37 / (2 ^ 96 : ℝ) = (6591 / 10000 : ℝ) * dy 133 := by
    unfold dy; rw [mul_div_assoc]; apply congrArg ((6591 / 10000 : ℝ) * ·)
    rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
  rw [heq] at hdiv
  exact ⟨hlt, hdiv⟩

/-! ### Owner-budget specializations of `simSoundExtractable` and `simSoundUnforgeable` -/

theorem simSoundExtractable_owner {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (hn : n ≤ 2 ^ 20) (hr : r ≤ ownerR)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (freshForged family e D packing layout Pred r (projectView x)))) ≤
      yes ((simWorldLaw e n r).map
        (fun sw => decide (simExtracted family e D packing layout scan Pred t sw))) +
      (6591 / 10000 : ℝ) * dy 37 := by
  have h := simSoundExtractable e family w actOf t (2 ^ 96) (2 ^ 20) (2 ^ 20) hr hreal
    D packing layout hp C₀ bch scan Pred
  have hmono : simSoundBound n r (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤
      simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
    simSoundBound_mono hn hr le_rfl le_rfl le_rfl
  exact le_trans h (add_le_add le_rfl (le_trans hmono (le_of_lt owner_simSoundBound_lt)))

theorem simSoundUnforgeable_owner {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (hn : n ≤ 2 ^ 20) (hr : r ≤ ownerR)
    (hreal : RealWitnesses e family w actOf)
    (D : Geometry M F G) (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Bytes) (hp : Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (scan : Scan)
    (Pred : Payment.Public → Envelope → Prop)
    (hnoWit : ∀ p' env', Pred p' env' → ¬ ∃ y, Valid (Payment.relation p'.toStatement D) y) :
    yes ((Wire.real e family w (record t [] [])).map
        (fun x => decide (freshForged family e D packing layout Pred r (projectView x)))) ≤
      (6591 / 10000 : ℝ) * dy 37 := by
  have h := simSoundUnforgeable e family w actOf t (2 ^ 96) (2 ^ 20) (2 ^ 20) hr hreal
    D packing layout hp C₀ bch scan Pred hnoWit
  have hmono : simSoundBound n r (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤
      simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
    simSoundBound_mono hn hr le_rfl le_rfl le_rfl
  exact le_trans h (le_trans hmono (le_of_lt owner_simSoundBound_lt))

#print axioms simSoundBound_mono
#print axioms owner_coupling_programming_lt
#print axioms owner_sim_overhead_lt
#print axioms owner_collision_J_lt
#print axioms owner_per_query_lt
#print axioms owner_simSoundBound_lt
#print axioms owner_simSoundBound_raw_bits
#print axioms owner_simSoundBound_work_normalised
#print axioms p0_simSoundBound_lt
#print axioms simSoundExtractable_owner
#print axioms simSoundUnforgeable_owner
end V2.SimSound

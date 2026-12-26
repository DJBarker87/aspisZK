import Priv.P14.Measure

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

namespace Joint
open Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

/-! ### Exact rational bounds on `Trial.Four.cost` and `campaignBound` -/

theorem atom_mul_base5_ge_one : (1 : ℚ) ≤ Sound.atom * Sound.base ^ 5 := by
  have hb : (0 : ℚ) < Sound.base := lt_of_lt_of_le (by norm_num) Sound.base_lower
  have hu : (0 : ℚ) < 2 ^ 256 := by positivity
  have hceil : ((2 : ℚ) ^ 256 / Sound.base ^ 5) ≤
      (Nat.ceil ((2 : ℚ) ^ 256 / Sound.base ^ 5) : ℚ) := Nat.le_ceil _
  rw [Sound.atom, div_mul_eq_mul_div, le_div_iff₀ hu, one_mul]
  have hmul := mul_le_mul_of_nonneg_right hceil (pow_pos hb 5).le
  rwa [div_mul_cancel₀ _ (pow_pos hb 5).ne'] at hmul

theorem accepted_ge_atom : Sound.atom ≤ Sound.accepted := by
  have hb : (0 : ℚ) < Sound.base := lt_of_lt_of_le (by norm_num) Sound.base_lower
  have ha : Sound.atom ≤ 1 / 2 ^ 70 :=
    (le_div_iff₀ (by positivity)).mpr Sound.small_atom
  have hba : Sound.base * Sound.atom ≤ 1 / 2 ^ 39 := by
    apply (mul_le_mul_of_nonneg_left ha hb.le).trans
    unfold Sound.base
    norm_num
  have hden : 0 < 1 - Sound.base * Sound.atom := by linarith only [hba]
  have hle1 : 1 - Sound.base * Sound.atom ≤ 1 := by
    have hnn : 0 ≤ Sound.base * Sound.atom := mul_nonneg hb.le Sound.atom_nonneg
    linarith only [hnn]
  rw [Sound.accepted, le_div_iff₀ hden]
  exact mul_le_of_le_one_right Sound.atom_nonneg hle1

theorem four_cost_lower :
    (188190 : ℚ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1) ≤ Trial.Four.cost := by
  have hb : (0 : ℚ) < Sound.base := lt_of_lt_of_le (by norm_num) Sound.base_lower
  have h1 : (1 : ℚ) ≤ Sound.atom * Sound.base ^ 5 := atom_mul_base5_ge_one
  have h2 : (1 : ℚ) ≤ Sound.accepted * Sound.base ^ 5 :=
    h1.trans (mul_le_mul_of_nonneg_right accepted_ge_atom (pow_pos hb 5).le)
  have hdens : (1 : ℚ) ≤ Sound.RO.Rate.density := by
    unfold Sound.RO.Rate.density
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  have htr : (15870 : ℚ) / (2 ^ 31 - 1) ≤ Sound.RO.Rate.trace := by
    unfold Sound.RO.Rate.trace Sound.base
    exact (le_mul_of_one_le_right (by norm_num) hdens)
  have ha : (0 : ℚ) ≤ Sound.atom := Sound.atom_nonneg
  have hacc : (0 : ℚ) ≤ Sound.accepted := Sound.accepted_bound.1
  have hcirc : (0 : ℚ) ≤ Sound.RO.Rate.circle := by
    unfold Sound.RO.Rate.circle
    have hba : (0 : ℚ) ≤ Sound.base * Sound.atom := mul_nonneg hb.le ha
    positivity
  have hscan : (0 : ℚ) ≤ Sound.RO.Rate.scan := by
    unfold Sound.RO.Rate.scan; positivity
  unfold Trial.Four.cost
  linarith only [htr, ha, hacc, hcirc, hscan]

theorem four_cost_nonneg : (0 : ℝ) ≤ (Trial.Four.cost : ℝ) := by
  have hq : (0 : ℚ) ≤ Trial.Four.cost := le_trans (by norm_num) four_cost_lower
  exact_mod_cast hq

theorem geom_cost_upper :
    (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) ≤
      ∑ i : Fin 8, ((897443 / 10000000 : ℝ)) ^ i.val := by
  have hup : (Trial.Four.cost : ℝ) ≤ 897443 / 10000000 := by
    have hq : ((Trial.Four.cost : ℚ) : ℝ) ≤ ((897443 / 10000000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr Trial.Four.upper.le
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hq
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ four_cost_nonneg hup i.val

theorem geom_cost_lower :
    (∑ i : Fin 8, (((188190 : ℝ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1))) ^ i.val) ≤
      ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val := by
  have hlo : ((188190 : ℝ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1)) ≤ (Trial.Four.cost : ℝ) := by
    have hq : (((188190 : ℚ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1) : ℚ) : ℝ) ≤
        ((Trial.Four.cost : ℚ) : ℝ) := Rat.cast_le.mpr four_cost_lower
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hq
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (by norm_num) hlo i.val

/-- Explicit rational upper/lower template for `campaignBound` obtained by substituting a rational
bound `g` for `∑_{i=0}^7 (Trial.Four.cost)^i`. -/
def campaignBoundAt (g : ℝ) (n q k p : ℕ) : ℝ :=
  let r : ℕ := q + 1369 * k + 2 ^ 28 * p
  (n : ℝ) * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
  ((n * internal : ℝ) ^ 2) / (radix : ℝ) +
  126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  491 * g * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
  2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
  (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ) ^ 2) +
  (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) +
  (r : ℝ) ^ 2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2)

theorem campaignBound_le_of_geom {g : ℝ}
    (hg : (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) ≤ g) (n q k p : ℕ) :
    campaignBound n q k p ≤ campaignBoundAt g n q k p := by
  unfold campaignBound badBound campaignBoundAt
  dsimp only
  have h1 : 0 ≤ 491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by positivity
  have hmul : 491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) *
        ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) ≤
      491 * g * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by
    calc 491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) *
            ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)
        = (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) *
            (491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)) := by ring
      _ ≤ g * (491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)) :=
            mul_le_mul_of_nonneg_right hg h1
      _ = 491 * g * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by ring
  linarith only [hmul]

theorem campaignBound_ge_of_geom {g : ℝ}
    (hg : g ≤ ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) (n q k p : ℕ) :
    campaignBoundAt g n q k p ≤ campaignBound n q k p := by
  unfold campaignBound badBound campaignBoundAt
  dsimp only
  have h1 : 0 ≤ 491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by positivity
  have hmul : 491 * g * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) ≤
      491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) *
        ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by
    calc 491 * g * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)
        = g * (491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)) := by ring
      _ ≤ (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) *
            (491 * (n : ℝ) * ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ)) :=
            mul_le_mul_of_nonneg_right hg h1
      _ = 491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) *
            ((q + 1369 * k + 2 ^ 28 * p : ℕ) : ℝ) / (radix : ℝ) := by ring
  linarith only [hmul]

theorem geom_sum_le_const :
    (∑ i : Fin 8, ((897443 / 10000000 : ℝ)) ^ i.val) ≤ 109859241 / 100000000 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num

theorem geom_sum_ge_const :
    (109859231 / 100000000 : ℝ) ≤
      ∑ i : Fin 8, (((188190 : ℝ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1))) ^ i.val := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num

theorem campaignBound_mono {n₁ n₂ q₁ q₂ k₁ k₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hq : q₁ ≤ q₂) (hk : k₁ ≤ k₂) (hp : p₁ ≤ p₂) :
    campaignBound n₁ q₁ k₁ p₁ ≤ campaignBound n₂ q₂ k₂ p₂ := by
  have hr : q₁ + 1369 * k₁ + 2 ^ 28 * p₁ ≤ q₂ + 1369 * k₂ + 2 ^ 28 * p₂ := by omega
  have hlim : Strict.limit n₁ q₁ k₁ p₁ ≤ Strict.limit n₂ q₂ k₂ p₂ := by
    unfold Strict.limit; omega
  have hcost_mono : Secret.cost internal 200 (Strict.limit n₁ q₁ k₁ p₁) radix ≤
      Secret.cost internal 200 (Strict.limit n₂ q₂ k₂ p₂) radix :=
    Secret.cost_mono _ _ _ hlim
  have hloss_nn : 0 ≤ Strict.loss := by rw [Strict.floorValue]; positivity
  have hC_nn : 0 ≤ Secret.cost internal 200 (Strict.limit n₁ q₁ k₁ p₁) radix := by
    unfold Secret.cost; positivity
  have hgeom_nn : 0 ≤ ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val :=
    Finset.sum_nonneg fun i _ => pow_nonneg four_cost_nonneg i.val
  have hleft : (n₁ : ℝ) * (Secret.cost internal 200 (Strict.limit n₁ q₁ k₁ p₁) radix + Strict.loss) ≤
      (n₂ : ℝ) * (Secret.cost internal 200 (Strict.limit n₂ q₂ k₂ p₂) radix + Strict.loss) :=
    mul_le_mul (Nat.cast_le.mpr hn) (add_le_add hcost_mono le_rfl)
      (add_nonneg hC_nn hloss_nn) (Nat.cast_nonneg _)
  have hnR : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  have hrR : ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ≤
      ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) := Nat.cast_le.mpr hr
  have hniR : ((n₁ * internal : ℕ) : ℝ) ≤ ((n₂ * internal : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ hn)
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  have hrad2 : (0 : ℝ) ≤ (radix : ℝ) ^ 2 := sq_nonneg _
  have hnr : (n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ≤
      (n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) :=
    mul_le_mul hnR hrR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr2 : ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 ≤
      ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 2
  have hnr2 : (n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 ≤
      (n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 :=
    mul_le_mul hnR hr2 (sq_nonneg _) (Nat.cast_nonneg _)
  have ht1 : ((n₁ * internal : ℝ) ^ 2) / (radix : ℝ) ≤ ((n₂ * internal : ℝ) ^ 2) / (radix : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hnR (Nat.cast_nonneg _)) 2) hrad
  have ht2 : 126 * (n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) / (radix : ℝ) ≤
      126 * (n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) / (radix : ℝ) := by
    rw [mul_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr (by norm_num)) hrad
  have ht3 : 491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n₁ : ℝ) *
        ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) / (radix : ℝ) ≤
      491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n₂ : ℝ) *
        ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) / (radix : ℝ) := by
    rw [mul_assoc (491 * _), mul_assoc (491 * _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnr (mul_nonneg (by norm_num) hgeom_nn)) hrad
  have ht4 : (n₁ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) ≤
      (n₂ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by
    have hcoeff : (0 : ℝ) ≤ 24 * ((N / 2 : ℕ) : ℝ) := by positivity
    calc (n₁ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2)
        = (24 * ((N / 2 : ℕ) : ℝ)) * ((n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2) / ((radix : ℝ) ^ 2) := by ring
      _ ≤ (24 * ((N / 2 : ℕ) : ℝ)) * ((n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2) / ((radix : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr2 hcoeff) hrad2
      _ = (n₂ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by ring
  have ht5 : 2 * (n₁ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) ≤
      2 * (n₂ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by
    calc 2 * (n₁ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2)
        = 2 * ((n₁ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2)) := by ring
      _ ≤ 2 * ((n₂ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left ht4 (by norm_num)
      _ = 2 * (n₂ : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by ring
  have ht6 : (n₁ : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) / ((radix : ℝ) ^ 2) ≤
      (n₂ : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by
    have hcoeff : (0 : ℝ) ≤ 24 * ((N - 1 : ℕ) : ℝ) := by positivity
    calc (n₁ : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) / ((radix : ℝ) ^ 2)
        = (24 * ((N - 1 : ℕ) : ℝ)) * ((n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ)) / ((radix : ℝ) ^ 2) := by ring
      _ ≤ (24 * ((N - 1 : ℕ) : ℝ)) * ((n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ)) / ((radix : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hcoeff) hrad2
      _ = (n₂ : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by ring
  have ht7 : (n₁ : ℝ) * 24 * (N : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) * ((n₁ * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) ≤
      (n₂ : ℝ) * 24 * (N : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) * ((n₂ * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by
    have hcoeff : (0 : ℝ) ≤ 24 * (N : ℝ) := by positivity
    have hprod : ((n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ)) * ((n₁ * internal : ℕ) : ℝ) ≤
        ((n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ)) * ((n₂ * internal : ℕ) : ℝ) :=
      mul_le_mul hnr hniR (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc (n₁ : ℝ) * 24 * (N : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) * ((n₁ * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2)
        = (24 * (N : ℝ)) * (((n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ)) * ((n₁ * internal : ℕ) : ℝ)) / ((radix : ℝ) ^ 2) := by ring
      _ ≤ (24 * (N : ℝ)) * (((n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ)) * ((n₂ * internal : ℕ) : ℝ)) / ((radix : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hcoeff) hrad2
      _ = (n₂ : ℝ) * 24 * (N : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) * ((n₂ * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by ring
  have ht8 : ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 * (n₁ : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2) ≤
      ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 * (n₂ : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2) := by
    have hcoeff : (0 : ℝ) ≤ 24 * (N : ℝ) := by positivity
    calc ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2 * (n₁ : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2)
        = (24 * (N : ℝ)) * ((n₁ : ℝ) * ((q₁ + 1369 * k₁ + 2 ^ 28 * p₁ : ℕ) : ℝ) ^ 2) / ((radix : ℝ) ^ 2) := by ring
      _ ≤ (24 * (N : ℝ)) * ((n₂ : ℝ) * ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2) / ((radix : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr2 hcoeff) hrad2
      _ = ((q₂ + 1369 * k₂ + 2 ^ 28 * p₂ : ℕ) : ℝ) ^ 2 * (n₂ : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2) := by ring
  unfold campaignBound badBound
  linarith only [hleft, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

/-! ### Owner campaign numerics at `n = k = p = 2^20`, `q = 2^96` and largest `n` -/

theorem owner_campaignBound_enclosure :
    (620900 / 10 ^ 45 : ℝ) < campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < (620901 / 10 ^ 45 : ℝ) := by
  have hlo := campaignBound_ge_of_geom (geom_sum_ge_const.trans geom_cost_lower) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)
  have hhi := campaignBound_le_of_geom (geom_cost_upper.trans geom_sum_le_const) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)
  constructor
  · refine lt_of_lt_of_le ?_ hlo
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N]
  · refine lt_of_le_of_lt hhi ?_
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N]

theorem owner_campaignBound_bits :
    dy 131 < campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 130 := by
  obtain ⟨hlo, hhi⟩ := owner_campaignBound_enclosure
  constructor
  · exact lt_trans (by norm_num [dy]) hlo
  · exact lt_trans hhi (by norm_num [dy])

theorem owner_campaignBound_le_128 :
    campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128 :=
  owner_campaignBound_bits.2.le.trans (by norm_num [dy])

theorem owner_boundary_fixed :
    campaignBound 4962934 (2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 128 ∧
    dy 128 < campaignBound 4962935 (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
  constructor
  · refine lt_of_le_of_lt (campaignBound_le_of_geom (geom_cost_upper.trans geom_sum_le_const) _ _ _ _) ?_
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N, dy]
  · refine lt_of_lt_of_le ?_ (campaignBound_ge_of_geom (geom_sum_ge_const.trans geom_cost_lower) _ _ _ _)
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N, dy]

theorem owner_largest_fixed (n : ℕ) :
    campaignBound n (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128 ↔ n ≤ 4962934 := by
  constructor
  · intro h
    by_contra hne
    have hge : 4962935 ≤ n := by omega
    exact owner_boundary_fixed.2.not_ge
      ((campaignBound_mono hge le_rfl le_rfl le_rfl).trans h)
  · intro h
    exact (campaignBound_mono h le_rfl le_rfl le_rfl).trans owner_boundary_fixed.1.le

theorem owner_boundary_diag :
    campaignBound 4962934 (2 ^ 96) 4962934 4962934 < dy 128 ∧
    dy 128 < campaignBound 4962935 (2 ^ 96) 4962935 4962935 := by
  constructor
  · refine lt_of_le_of_lt (campaignBound_le_of_geom (geom_cost_upper.trans geom_sum_le_const) _ _ _ _) ?_
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N, dy]
  · refine lt_of_lt_of_le ?_ (campaignBound_ge_of_geom (geom_sum_ge_const.trans geom_cost_lower) _ _ _ _)
    unfold campaignBoundAt
    rw [Strict.floorValue]
    norm_num [Secret.cost, internal, Strict.limit, radix, N, dy]

theorem owner_largest_diag (n : ℕ) :
    campaignBound n (2 ^ 96) n n ≤ dy 128 ↔ n ≤ 4962934 := by
  constructor
  · intro h
    by_contra hne
    have hge : 4962935 ≤ n := by omega
    exact owner_boundary_diag.2.not_ge
      ((campaignBound_mono hge le_rfl hge hge).trans h)
  · intro h
    exact (campaignBound_mono h le_rfl h h).trans owner_boundary_diag.1.le

/-! ### Owner campaign privacy theorems and leaking-arithmetic probe rejection -/

/-- Owner campaign privacy at `n = k = p = 2^20`, `q = 2^96`: statistical distance
between the real adaptive campaign `Wire.real` and the witness-independent lazy simulator
`Wire.interact` is strictly below `2^-130` (130.24 bits) for real masked payment witnesses. -/
theorem ownerPrivacy130 {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 130) :=
  (campaignPrivacy e family w actOf t (2 ^ 96) (2 ^ 20) (2 ^ 20) queries hreal).mono
    owner_campaignBound_bits.2.le

/-- Owner 128-bit campaign privacy at `n = k = p = 2^20`, `q = 2^96`. -/
theorem ownerPrivacy {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128) :=
  (campaignPrivacy e family w actOf t (2 ^ 96) (2 ^ 20) (2 ^ 20) queries hreal).mono
    owner_campaignBound_le_128

/-- 128-bit campaign privacy holds up to `n = 4,962,934` payments (with `k = p = 2^20`, `q = 2^96`
or diagonal `k = p = n`, `q = 2^96`). -/
theorem ownerPrivacyMaxN {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (hn : n ≤ 4962934)
    (queries : r ≤ 2 ^ 96 + 1369 * n + 2 ^ 28 * n)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128) :=
  (campaignPrivacy e family w actOf t (2 ^ 96) n n queries hreal).mono
    ((owner_largest_diag n).mpr hn)

/-- Any witness family whose payment `i` uses the P12 leaking arithmetic `leakArith secret`
provably fails the `RealWitnesses` hypothesis of `campaignPrivacy` and `ownerPrivacy`. -/
theorem realWitnesses_rejects_leak {I : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (i : I) (secret : Bool)
    (hleak : (w i).2.2.2 = leakArith secret) :
    ¬ RealWitnesses e family w actOf := by
  intro hreal
  have hm := (hreal i).1
  rw [hleak] at hm
  exact leakProbe_fails e (statement (family i)) (coeffWitness (w i).2.1.1) (actOf i) secret hm

/-- Even with honest columns, a witness family whose payment `i` leaks a secret bit through
`bodyLeakArith` provably fails `RealWitnesses`. -/
theorem realWitnesses_rejects_bodyLeak {I : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (i : I) (secret : Bool)
    (hleak : (w i).2.2.2 = bodyLeakArith e (statement (family i)) (w i).2.1.1 (actOf i) secret) :
    ¬ RealWitnesses e family w actOf := by
  intro hreal
  have hm := (hreal i).1
  rw [hleak] at hm
  exact bodyLeakProbe_fails_any e (statement (family i)) (coeffWitness (w i).2.1.1) (w i).2.1.1 (actOf i) secret hm

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire

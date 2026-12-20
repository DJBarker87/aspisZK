import Priv.P12.Publication
import Priv.P10.Secret

noncomputable section
namespace V2.ZK.Pin3
open Sound Sound.RO Hybrid Hybrid.Lazy Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

-- The generator inserts the field cardinality and remainder lemmas from P8,
-- the loss and limit from P11 and the campaign definitions and bounds from P14.
theorem fieldSize : orderF = (2^31-1)^5 := by
  rw [orderF,← Nat.card_eq_fintype_card,V2.Sound.card_f,V2.Sound.p]

theorem remainder : radix % orderF = 381116250383543610507298442165971595567872 := by
  rw [fieldSize,radix]
  norm_num

namespace Strict
def loss := samplingCost
def limit (n q k p : ℕ) := q + 1369*k + 2^28*(p+n)

theorem floorValue :
    loss = 8 * (3/(2:ℝ)^256 + 29591/2^496) +
      24576 * (381116250383543610507298442165971595567872/2^256)^2 := by
  unfold loss samplingCost tail rejected
  rw [remainder]
  unfold radix
  push_cast
  ring

end Strict

def badBound (n r : ℕ) : ℝ :=
  ((n * internal : ℝ) ^ 2) / (radix : ℝ) +
  126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ)^2) +
  (r : ℝ)^2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ)^2)

def campaignBound (n q k p : ℕ) : ℝ :=
  (n : ℝ) * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
  badBound n (q + 1369 * k + 2^28 * p)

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



def reads (free : ℕ) := 8*(9*2^21 - 3 + 2*21345 + 2*free + 2*3072 + 245 + 64)

def lossAt (free : ℕ) : ℝ :=
  8 * (3 / (radix : ℝ) + ((21345+free : ℕ) : ℝ) / 2^496) +
    8*3072*rejected radix orderF^2

def badAt (free : ℕ) (n r : ℕ) : ℝ :=
  ((n * (reads free) : ℝ) ^ 2) / (radix : ℝ) +
  126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * (reads free) : ℕ) : ℝ) / ((radix : ℝ)^2) +
  (r : ℝ)^2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ)^2)

def privacyBoundOfFree (free : ℕ) (n q k p : ℕ) : ℝ :=
  (n : ℝ) * (Secret.cost (reads free) 200 (Strict.limit n q k p) radix + lossAt free) +
  badAt free n (q + 1369 * k + 2^28 * p)

theorem count :
    Fintype.card Concrete.Free = 8246 ∧ internal = reads 8246 ∧ reads 8246 = 151520000 :=
  ⟨Concrete.sizeFree, rfl, by decide⟩

theorem substituted (n q k p : ℕ) :
    privacyBoundOfFree (Fintype.card Concrete.Free) n q k p = campaignBound n q k p := by
  rw [Concrete.sizeFree]
  rfl

/-- Exact rational expression, keeping the eight-term geometric sum symbolic. -/
theorem exactCampaign :
    privacyBoundOfFree 8246 (2^20) (2^96) (2^20) (2^20) =
      5704349895550914321503969724863606035518925029910996403767696548951978154723852369765006635133642006247 /
      24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 +
      37098911089424064601276851 / 105312291668557186697918027683670432318895095400549111254310977536 *
      ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val := by
  change campaignBound (2^20) (2^96) (2^20) (2^20) = _
  unfold campaignBound badBound
  rw [Strict.floorValue]
  generalize (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) = g
  norm_num [Secret.cost, internal, Strict.limit, radix, N]
  ring

theorem campaign :
    let x := privacyBoundOfFree 8246 (2^20) (2^96) (2^20) (2^20)
    620900 / 10^45 < x ∧ x < 620901 / 10^45 ∧ x < dy 130 :=
  ⟨owner_campaignBound_enclosure.1, owner_campaignBound_enclosure.2, owner_campaignBound_bits.2⟩

#print axioms count
#print axioms substituted
#print axioms exactCampaign
#print axioms campaign
end V2.ZK.Pin3

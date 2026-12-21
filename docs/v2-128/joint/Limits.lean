import joint.Campaign

noncomputable section
namespace V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

set_option exponentiation.threshold 768
local notation "N" => (2^20 : ℕ)
local notation "Q" => (2^96 : ℕ)
local notation "K" => (2^40 : ℕ)
local notation "U" => D1Route.Concrete.auxiliary

/-- Linear attack-work bound `price level` at `n = h = m = 2^20`, `Q = 2^96`, `k = 2^40`,
`u = D1Route.Concrete.auxiliary`, keeping design level `M = level` a parameter. -/
def price (level : ℕ) := ceiling (workDesign level) N N Q K Q U N

/-- Linear bound scaled to the ten-limb Mersenne-31 sponge ceiling `p^5`. -/
def priceP5 := ceiling ⟨workCurveP5, workCurveP5, workCurveP5⟩ N N Q K Q U N

/-- Exact ideal-permutation bound using `crBound` (nullifiers) and `saltCRBound`
(derived salts and commitment openings). -/
def idealPrice := ceiling idealCosts N N Q K Q U N

/-- Superseded quadratic bound retained only for comparison with `JOINT.md`. -/
def quadPrice (level : ℕ) := ceiling (design level) N N Q K Q U N

theorem ideal_le_linear155 :
    (crBound (Q+U+4) : ℝ) ≤ workCurve 155 (Q+U+4) ∧
    (saltCRBound (Q+U+6) : ℝ) ≤ workCurve 155 (Q+U+6) := by
  have hc : (crBound (Q+U+4) : ℚ) ≤ ((Q+U+4 : ℕ) : ℚ) / 2^155 := by
    rw [crBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
        Nat.choose_two_right]
    exact (min_le_right _ _).trans (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
  have hs : (saltCRBound (Q+U+6) : ℚ) ≤ ((Q+U+6 : ℕ) : ℚ) / 2^155 := by
    rw [saltCRBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
        Nat.choose_two_right]
    exact (min_le_right _ _).trans (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
  constructor
  · refine le_min ?_ ?_
    · have h1 : crBound (Q+U+4) ≤ 1 := by
        rw [crBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])]
        exact min_le_left _ _
      exact_mod_cast h1
    · have hR : ((crBound (Q+U+4) : ℚ) : ℝ) ≤ ((((Q+U+4 : ℕ) : ℚ) / 2^155 : ℚ) : ℝ) :=
        by exact_mod_cast hc
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hR
  · refine le_min ?_ ?_
    · have h1 : saltCRBound (Q+U+6) ≤ 1 := by
        rw [saltCRBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])]
        exact min_le_left _ _
      exact_mod_cast h1
    · have hR : ((saltCRBound (Q+U+6) : ℚ) : ℝ) ≤ ((((Q+U+6 : ℕ) : ℚ) / 2^155 : ℚ) : ℝ) :=
        by exact_mod_cast hs
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hR

theorem idealPrice_le_price155 : idealPrice ≤ price 155 := by
  unfold idealPrice price ceiling
  refine add_le_add le_rfl (min_le_min_left 1 (add_le_add le_rfl ?_))
  unfold searches idealCosts workDesign
  dsimp only
  linarith only [ideal_le_linear155.1, ideal_le_linear155.2]

theorem saltCRBound_vs_birthday155 :
    birthday 155 (Q+U+6) < (saltCRBound (Q+U+6) : ℝ) ∧
    (saltCRBound (Q+U+6) : ℝ) < (450000003 : ℝ)/10^8 * birthday 155 (Q+U+6) := by
  have hb : birthday 155 (Q+U+6) = (((Q+U+6 : ℕ) : ℝ) / 2^155)^2 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  rw [hb]
  constructor
  · have hq : (((Q+U+6 : ℕ) : ℚ) / 2^155)^2 < saltCRBound (Q+U+6) := by
      rw [saltCRBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
          Nat.choose_two_right]
      exact lt_min (by norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
        (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
    have hR : (((((Q+U+6 : ℕ) : ℚ) / 2^155)^2 : ℚ) : ℝ) < ((saltCRBound (Q+U+6) : ℚ) : ℝ) :=
      by exact_mod_cast hq
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hR
  · have hq : saltCRBound (Q+U+6) < (450000003 : ℚ)/10^8 * (((Q+U+6 : ℕ) : ℚ) / 2^155)^2 := by
      rw [saltCRBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
          Nat.choose_two_right]
      exact (min_le_right _ _).trans_lt
        (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
    have hR : ((saltCRBound (Q+U+6) : ℚ) : ℝ) < (((450000003 : ℚ)/10^8 * (((Q+U+6 : ℕ) : ℚ) / 2^155)^2 : ℚ) : ℝ) :=
      by exact_mod_cast hq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hR

theorem crBound_vs_birthday155 :
    birthday 155 (Q+U+4) < (crBound (Q+U+4) : ℝ) ∧
    (crBound (Q+U+4) : ℝ) < (100000001 : ℝ)/10^8 * birthday 155 (Q+U+4) := by
  have hb : birthday 155 (Q+U+4) = (((Q+U+4 : ℕ) : ℝ) / 2^155)^2 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  rw [hb]
  constructor
  · have hq : (((Q+U+4 : ℕ) : ℚ) / 2^155)^2 < crBound (Q+U+4) := by
      rw [crBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
          Nat.choose_two_right]
      exact lt_min (by norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
        (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
    have hR : (((((Q+U+4 : ℕ) : ℚ) / 2^155)^2 : ℚ) : ℝ) < ((crBound (Q+U+4) : ℚ) : ℝ) :=
      by exact_mod_cast hq
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hR
  · have hq : crBound (Q+U+4) < (100000001 : ℚ)/10^8 * (((Q+U+4 : ℕ) : ℚ) / 2^155)^2 := by
      rw [crBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
          Nat.choose_two_right]
      exact (min_le_right _ _).trans_lt
        (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
    have hR : ((crBound (Q+U+4) : ℚ) : ℝ) < (((100000001 : ℚ)/10^8 * (((Q+U+4 : ℕ) : ℚ) / 2^155)^2 : ℚ) : ℝ) :=
      by exact_mod_cast hq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hR

theorem workCurve155_vs_p5 :
    workCurve 155 (Q+U+6) < workCurveP5 (Q+U+6) ∧
    workCurveP5 (Q+U+6) < (100000001 : ℝ)/10^8 * workCurve 155 (Q+U+6) := by
  have h155 : workCurve 155 (Q+U+6) = ((Q+U+6 : ℕ) : ℝ) / 2^155 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hp5 : workCurveP5 (Q+U+6) = ((Q+U+6 : ℕ) : ℝ) / (V2.Sound.p : ℝ)^5 := by
    apply min_eq_right
    norm_num [V2.Sound.p, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  rw [h155, hp5]
  constructor <;> norm_num [V2.Sound.p, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]

theorem prices :
    (1 : ℝ)/2^30 < price 128 ∧
    price 128 < (627574220 : ℝ)/10^9/2^29 ∧
    price 155 < (659001300 : ℝ)/10^9/2^37 ∧
    idealPrice < (659000014 : ℝ)/10^9/2^37 := by
  have h128_4 : workCurve 128 (Q+U+4) = ((Q+U+4 : ℕ) : ℝ) / 2^128 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h128_6 : workCurve 128 (Q+U+6) = ((Q+U+6 : ℕ) : ℝ) / 2^128 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h155_4 : workCurve 155 (Q+U+4) = ((Q+U+4 : ℕ) : ℝ) / 2^155 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h155_6 : workCurve 155 (Q+U+6) = ((Q+U+6 : ℕ) : ℝ) / 2^155 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hsum128_lo : (1 : ℝ)/2^30 < searches (workDesign 128) (Q+U) := by
    unfold searches workDesign; dsimp only; rw [h128_4, h128_6]
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hsum128_hi : searches (workDesign 128) (Q+U) < (1164153219 : ℝ)/10^18 := by
    unfold searches workDesign; dsimp only; rw [h128_4, h128_6]
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hsum155_hi : searches (workDesign 155) (Q+U) < (8673617380 : ℝ)/10^27 := by
    unfold searches workDesign; dsimp only; rw [h155_4, h155_6]
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hlt1 : error N Q + keyCost (N+5*N) N K (Q+U) 6 + searches (workDesign 128) (Q+U) < 1 :=
    (add_lt_add (add_lt_add Figures.recovery96 D1Route.Concrete.key96.2) hsum128_hi).trans (by norm_num)
  have hD : (0 : ℝ) ≤ D N Q := (sampling_nn N).trans (sampling_le N Q)
  have hK : (0 : ℝ) ≤ keyCost (N+5*N) N K (Q+U) 6 :=
    le_trans (by positivity) D1Route.Concrete.key96.1.le
  have hA : (0 : ℝ) ≤ error N Q := by
    unfold error overhead; dsimp only
    have halg : (0 : ℝ) ≤ Work.algebra (Q + 1124*N) := by
      unfold Work.algebra
      have hq : (0 : ℚ) ≤ V2.Sound.RO.factor * V2.Sound.readLimit := by
        unfold V2.Sound.RO.factor V2.Sound.readLimit V2.Sound.unit133; positivity
      exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hq)
    have hc : (0 : ℝ) ≤ Work.coupling N (Q + 1124*N) := by unfold Work.coupling; positivity
    have hb : (0 : ℝ) ≤ Work.birthday (Q + 1124*N) := by unfold Work.birthday; positivity
    have hm : (0 : ℝ) ≤ Work.marked (Q + 1124*N) := by unfold Work.marked; positivity
    linarith [hD, halg, hc, hb, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold price ceiling
    rw [min_eq_right hlt1.le]
    exact hsum128_lo.trans_le (le_add_of_nonneg_of_le hD (le_add_of_nonneg_of_le (add_nonneg hA hK) le_rfl))
  · unfold price ceiling
    refine lt_of_le_of_lt (add_le_add le_rfl (min_le_right _ _)) ?_
    exact (add_lt_add enclosure.2.2 (add_lt_add (add_lt_add Figures.recovery96 D1Route.Concrete.key96.2) hsum128_hi)).trans (by norm_num)
  · unfold price ceiling
    refine lt_of_le_of_lt (add_le_add le_rfl (min_le_right _ _)) ?_
    exact (add_lt_add enclosure.2.2 (add_lt_add (add_lt_add Figures.recovery96 D1Route.Concrete.key96.2) hsum155_hi)).trans (by norm_num)
  · unfold idealPrice ceiling
    refine lt_of_le_of_lt (add_le_add le_rfl (min_le_right _ _)) ?_
    unfold searches idealCosts; dsimp only
    have hsum : 2 * (crBound (Q+U+4) : ℝ) + (saltCRBound (Q+U+6) : ℝ) + 2 * (saltCRBound (Q+U+6) : ℝ) <
        2 * ((1 : ℝ)/2^117) + (1 : ℝ)/2^115 + 2 * ((1 : ℝ)/2^115) := by
      linarith only [D1Route.Concrete.curves96.1, D1Route.Concrete.curves96.2]
    exact (add_lt_add enclosure.2.2 (add_lt_add (add_lt_add Figures.recovery96 D1Route.Concrete.key96.2) hsum)).trans (by norm_num)

variable {I V : Type} {r : ℕ} (g : Game d1 I V N N r K)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (batch : Batch g v2Geometry) (p : Pool g) (unused : SpendEntryB3)
    (report : Sample N N r → Claim) (law : PMF (Keys N))
local notation "A" => Retry.experiment g menu normalised
local notation "R" => recovery g batch
local notation "E" => recovered g menu batch unused
local notation "μ" => Live.simTapeJoint law N r

/-- State the acceptance-to-slot direction separately from Pool.accepted. -/
def settles := ∀ z, (R).ok z.1 z.2 → ∀ i, let v := view g R z
  g.accept v.1 ((plan g z.1).submit v i) → Sum.inr i ∈ p.slots z.1 v

/-- Linear attack-work curve capped at 1 above `2^128` calls. -/
def cappedWork (level t : ℕ) := if t < 2^128 then workCurve level t else 1

/-- Superseded quadratic curve capped at 1 above `2^128` calls. -/
def capped (level t : ℕ) := if t < 2^128 then birthday level t else 1

/-- A campaign with up to Q external reads. Each of the five fixed-permutation
searches is bounded by the linear attack-work curve `workCurve level t = min(1, t / 2^level)`
for `t < 2^128`, keeping design level `M = level` a parameter. The auxiliary allowance
bounds each reduction separately. The caller's meter is common to all submissions. -/
theorem joint96 {S O : Type} [Fintype S] (level : ℕ)
    (allSlots : settles g batch p)
    (reg : ∀ z, (R).ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
      backed d1 z.1 (ledger g R E p z) b)
    (complete : Complete g R (poolHistory g R E p reg))
    (a : Meter g A law Q) (b : Replay g A R Q)
    (route : D1Route.Model μ (answers g R) S O N (Q+U))
    (nfRun : Runs (Sample N N r) NullifierPair K)
    (saltRun : Runs (Sample N N r) (Tag × Tag) K)
    (openRun : Runs (Sample N N r) (Opening × Opening) K)
    (nfSecure : CR nfRun NullifierHashCR_24 4 (cappedWork level))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (cappedWork level))
    (openSecure : CR openRun Opening.collide 6 (cappedWork level))
    (serial : Costed nfRun μ (collision ∘ inputs g R) Q U)
    (claim : Costed nfRun μ (fun z => some (report z).pair) Q U)
    (salts : Costed saltRun μ (reduceSaltB3 ∘ ledger g R E p) Q U)
    (opening : Costed openRun μ (findOpening g R (poolHistory g R E p reg) E) Q U)
    (spent : Costed openRun μ (Settlement.scan g R (poolHistory g R E p reg)) Q U) :
    (∀ z, (R).ok z.1 z.2 → ∀ i, let v := view g R z
      g.accept v.1 ((plan g z.1).submit v i) →
      (E).extractB3 z i ∈ (ledger g R E p z).spends) ∧
    result g menu R (poolHistory g R E p reg) E report law (price level) Q := by
  constructor
  · intro z ok i v acc
    exact List.mem_map_of_mem (f := entry g R E z) (allSlots z ok i acc)
  have entries : BoundEntries g R E := (entriesOfAir g R unused (recoverAll g batch menu)).choose_spec.1
  have risk : Searches g R (poolHistory g R E p reg) E report law (workDesign level) Q U N := by
    have h4 : cappedWork level (Q+U+4) = workCurve level (Q+U+4) := ite_eq_left (by decide)
    have h6 : cappedWork level (Q+U+6) = workCurve level (Q+U+6) := ite_eq_left (by decide)
    refine ⟨D1Route.estimate _ _ route,(budget nfSecure serial).trans_eq h4,
      (budget saltSecure salts).trans_eq h6,(budget openSecure opening).trans_eq h6,?_,
      (budget openSecure spent).trans_eq h6⟩
    exact (yes_pure_decide_le _ _ _ (fun z hit => ⟨_,rfl,hit⟩)).trans
      ((budget nfSecure claim).trans_eq h4)
  obtain ⟨snd,privacy,both⟩ := joint g menu normalised R (poolHistory g R E p reg) E
    report law complete entries a b risk le_rfl
  exact ⟨snd,privacy,fun test => (both test).trans
    (add_le_add (monotone le_rfl (reads g A law a)) le_rfl)⟩

/-- Ideal-permutation companion to `joint96` using `crBound` and `saltCRBound`
directly without the `4.5×` gap incurred by `birthday 155`. -/
theorem joint96_ideal {S O : Type} [Fintype S]
    (allSlots : settles g batch p)
    (reg : ∀ z, (R).ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
      backed d1 z.1 (ledger g R E p z) b)
    (complete : Complete g R (poolHistory g R E p reg))
    (a : Meter g A law Q) (b : Replay g A R Q)
    (route : D1Route.Model μ (answers g R) S O N (Q+U))
    (nfRun : Runs (Sample N N r) NullifierPair K)
    (saltRun : Runs (Sample N N r) (Tag × Tag) K)
    (openRun : Runs (Sample N N r) (Opening × Opening) K)
    (nfSecure : CR nfRun NullifierHashCR_24 4 (fun v => (crBound v : ℝ)))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (fun v => (saltCRBound v : ℝ)))
    (openSecure : CR openRun Opening.collide 6 (fun v => (saltCRBound v : ℝ)))
    (serial : Costed nfRun μ (collision ∘ inputs g R) Q U)
    (claim : Costed nfRun μ (fun z => some (report z).pair) Q U)
    (salts : Costed saltRun μ (reduceSaltB3 ∘ ledger g R E p) Q U)
    (opening : Costed openRun μ (findOpening g R (poolHistory g R E p reg) E) Q U)
    (spent : Costed openRun μ (Settlement.scan g R (poolHistory g R E p reg)) Q U) :
    (∀ z, (R).ok z.1 z.2 → ∀ i, let v := view g R z
      g.accept v.1 ((plan g z.1).submit v i) →
      (E).extractB3 z i ∈ (ledger g R E p z).spends) ∧
    result g menu R (poolHistory g R E p reg) E report law idealPrice Q := by
  constructor
  · intro z ok i v acc
    exact List.mem_map_of_mem (f := entry g R E z) (allSlots z ok i acc)
  have entries : BoundEntries g R E := (entriesOfAir g R unused (recoverAll g batch menu)).choose_spec.1
  have risk : Searches g R (poolHistory g R E p reg) E report law idealCosts Q U N := by
    refine ⟨D1Route.estimate _ _ route, budget nfSecure serial, budget saltSecure salts,
      budget openSecure opening, ?_, budget openSecure spent⟩
    exact (yes_pure_decide_le _ _ _ (fun z hit => ⟨_,rfl,hit⟩)).trans (budget nfSecure claim)
  obtain ⟨snd,privacy,both⟩ := joint g menu normalised R (poolHistory g R E p reg) E
    report law complete entries a b risk le_rfl
  exact ⟨snd,privacy,fun test => (both test).trans
    (add_le_add (monotone le_rfl (reads g A law a)) le_rfl)⟩

#print axioms ideal_le_linear155
#print axioms idealPrice_le_price155
#print axioms saltCRBound_vs_birthday155
#print axioms crBound_vs_birthday155
#print axioms workCurve155_vs_p5
#print axioms prices
#print axioms joint96
#print axioms joint96_ideal
end V2Model.B3.Together
